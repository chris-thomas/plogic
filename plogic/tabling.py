"""Tabling (`:- table p/2`) in Prolog mode, by linear tabling with SCC completion.

A tabled predicate's clauses are stored as `'$tbl p'/N`, and `p/N` becomes a wrapper that calls
`'$tbl_call'/2` (library.pl). For each variant of a call there is a table of answers:

- A call whose table is complete returns its answers.
- A call whose variant is being evaluated (an ancestor) consumes the answers found so far and
  records that the evaluation in progress depends on that ancestor.
- Otherwise the call evaluates its table: it runs the clauses and adds each new answer as it is
  found. Consumers read the live answer list, so they see answers added later in the same round,
  and left recursion reaches its fixpoint in about two rounds. A table that depends on no older evaluation is a leader. It repeats rounds until a round
  adds no answer to any table, then completes itself and every table evaluated under it. A table
  that depends on an older evaluation runs one round per round of that evaluation.

Tables last for one query, so `assertz/1` and `retract/1` never leave stale answers. Answers come
back in the order they were found; SWI-Prolog returns them in an order of its own.
"""
from .terms import Atom, String, Var, Struct, deref, list_items, copy_term
from .store import is_ground
from .errors import PlogicError
from .builtins import det, nondet
from .writer import fmt

__all__ = ['variant_key', 'table_keys', 'tabled_name', 'wrapper_clause', 'abandon']


def tabled_name(name): return '$tbl ' + name


def variant_key(t):
    "A hashable key equal for two terms exactly when they are variants (equal up to renaming variables)."
    out, seen, stack = [], {}, [t]
    while stack:
        x = deref(stack.pop())
        tx = type(x)
        if tx is Var: out.append(('v', seen.setdefault(id(x), len(seen))))
        elif tx is Atom: out.append(('a', x.name))
        elif tx is Struct:
            out.append(('s', x.name, len(x.args)))
            stack.extend(reversed(x.args))
        elif tx is float: out.append(('f', repr(x)))  # keeps -0.0 apart from 0.0
        elif tx is String: out.append(('t', str(x)))
        else: out.append(('i', x))
    return tuple(out)


def table_keys(spec, line=0):
    "The predicate keys in a `table` directive: `p/2`, `(p/2, q/1)` or `[p/2, q/1]`."
    spec = deref(spec)
    items = list_items(spec)[0] if type(spec) is Struct and spec.name == '.' else []
    if not items:
        stack = [spec]
        while stack:
            s = deref(stack.pop())
            if type(s) is Struct and s.name == ',' and len(s.args) == 2: stack.extend((s.args[1], s.args[0]))
            else: items.append(s)
    keys = []
    for s in items:
        s = deref(s)
        if type(s) is Struct and s.name == '/' and len(s.args) == 2 and type(deref(s.args[0])) is Atom and type(deref(s.args[1])) is int:
            keys.append((deref(s.args[0]).name, deref(s.args[1])))
        elif type(s) in (Atom, Struct):
            raise PlogicError('unsupported_construct', f'line {line}: `table {fmt(s)}`: plogic supports only plain tabling, '
                              'given as name/arity (`:- table path/2.`), not answer subsumption or table modes', line=line)
        else:
            raise PlogicError('type_error', f'table: expected name/arity, found `{fmt(s)}`', expected='predicate_indicator',
                              culprit=fmt(s), line=line)
    return keys


def wrapper_clause(key):
    "The clause that makes `key` tabled: `p(A, B) :- '$tbl_call'(p(A, B), '$tbl p'(A, B))`."
    name, n = key
    vs = tuple(Var() for _ in range(n))
    head = Struct(name, vs) if n else Atom(name)
    orig = Struct(tabled_name(name), vs) if n else Atom(tabled_name(name))
    return Struct(':-', (head, Struct('$tbl_call', (head, orig))))


class _Table:
    __slots__ = ('id', 'answers', 'keys', 'complete', 'active', 'idx', 'low', 'round', 'height', 'dep')

    def __init__(self, id):
        self.id, self.answers, self.keys = id, [], set()
        self.complete = self.active = False
        self.idx = self.low = self.round = self.height = 0
        self.dep = None  # (ancestor table, its round number) after a round that depended on an older evaluation


class _Space:
    "The tables of one query."
    def __init__(self):
        self.tables, self.by_id, self.stack, self.incomplete = {}, [], [], []
        self.counter = self.added = self.rounds = 0


def _space(m):
    sp = getattr(m, 'tables', None)
    if sp is None: sp = m.tables = _Space()
    return sp


def abandon(m, height):
    "An exception unwound the choicepoint stack to `height`: drop the evaluations it cut short and their incomplete tables."
    sp = getattr(m, 'tables', None)
    if sp is None or not sp.stack or sp.stack[-1].height <= height: return
    low = None
    while sp.stack and sp.stack[-1].height > height:
        t = sp.stack.pop()
        t.active = False
        low = t.idx
    drop = {id(t) for t in sp.incomplete if t.idx >= low}
    sp.incomplete = [t for t in sp.incomplete if id(t) not in drop]
    for k, t in list(sp.tables.items()):
        if id(t) in drop: del sp.tables[k]


A_COMPLETE, A_ACTIVE, A_EVAL = Atom('complete'), Atom('active'), Atom('eval')


@det('$tbl_variant', 3)
def _variant(m, a):
    "`'$tbl_variant'(Goal, Id, Status)`: the table for Goal's variant; Status is complete, active (consume) or eval."
    sp = _space(m)
    k = variant_key(a[0])
    t = sp.tables.get(k)
    if t is None:
        t = sp.tables[k] = _Table(len(sp.by_id))
        sp.by_id.append(t)
    if t.complete: st = A_COMPLETE
    elif t.active: st = A_ACTIVE
    elif t.dep is not None and t.dep[0].active and t.dep[0].round == t.dep[1]: st = A_ACTIVE  # already run in this round
    else: st = A_EVAL
    return m.unify(a[1], t.id) and m.unify(a[2], st)


@nondet('$tbl_answer', 2)
def _answer(m, a, state):
    """`'$tbl_answer'(Id, Goal)`: unify Goal with each answer in turn, including answers added while it runs.

    Consuming an incomplete table makes the current evaluation depend on it.
    """
    sp = _space(m)
    if state is None:
        t = sp.by_id[deref(a[0])]
        if not t.complete and sp.stack:
            top = sp.stack[-1]
            dep = t.idx if t.active else t.low
            if dep < top.low: top.low = dep
        state = (t, 0)
    t, i = state
    answers = t.answers
    while i < len(answers):
        x, g = answers[i]
        i += 1
        mark = len(m.trail)
        if m.unify(a[1], x if g else copy_term(x)): return True, (t, i)
        m.trail.undo(mark)
    return False, None


@det('$tbl_push', 1)
def _push(m, a):
    "`'$tbl_push'(Id)`: start evaluating the table."
    sp = _space(m)
    t = sp.by_id[deref(a[0])]
    sp.counter += 1
    t.idx = t.low = sp.counter
    t.active, t.round, t.dep, t.height = True, 0, None, len(m.cps)
    if t not in sp.incomplete: sp.incomplete.append(t)
    sp.stack.append(t)
    return True


@det('$tbl_round', 2)
def _round(m, a):
    "`'$tbl_round'(Id, N)`: start a round; N counts the answers added to any table so far."
    sp = _space(m)
    sp.rounds += 1
    sp.by_id[deref(a[0])].round = sp.rounds  # unique across tables and re-evaluations, so a stale `dep` never matches
    return m.unify(a[1], sp.added)


@det('$tbl_add', 2)
def _add(m, a):
    "`'$tbl_add'(Id, Answer)`: add a copy of Answer unless it is a variant of one already in the table."
    sp = _space(m)
    t = sp.by_id[deref(a[0])]
    k = variant_key(a[1])
    if k not in t.keys:
        t.keys.add(k)
        x = copy_term(a[1])
        t.answers.append((x, is_ground(x)))
        sp.added += 1
    return True


@det('$tbl_pop', 3)
def _pop(m, a):
    "`'$tbl_pop'(Id, N0, Again)`: end a round. Again is true when a leader must run another round."
    sp = _space(m)
    t = sp.stack[-1]
    assert t.id == deref(a[0]), 'tabling: evaluations out of order'
    again = False
    if t.low < t.idx:  # depends on an older evaluation, which runs this one again in its next round
        sp.stack.pop()
        t.active = False
        anc = next(x for x in reversed(sp.stack) if x.idx == t.low)
        t.dep = (anc, anc.round)
        if t.low < sp.stack[-1].low: sp.stack[-1].low = t.low
    elif sp.added != deref(a[1]):
        again = True
    else:  # a leader at its fixpoint: it and everything evaluated under it are complete
        sp.stack.pop()
        t.active = False
        for x in sp.incomplete:
            if x.idx >= t.idx: x.complete = True
        sp.incomplete = [x for x in sp.incomplete if not x.complete]
    return m.unify(a[2], Atom('true' if again else 'false'))


@det('abolish_all_tables', 0)
def _abolish_all_tables(m, a):
    "Tables last for one query, so between queries there is nothing to abolish; within a query this drops the complete tables."
    sp = getattr(m, 'tables', None)
    if sp is not None:
        for k, t in list(sp.tables.items()):
            if t.complete: del sp.tables[k]
    return True
