"""Datalog mode: consult-time checks, stratification and semi-naive bottom-up evaluation.

Every derived fact keeps its first derivation, for `explain()`, `follows()` and traces.

>>> from .reader import read_program
>>> d = Datalog(); d.add(read_program('e(a,b). e(b,c).\\nr(X,Y) :- e(X,Y).\\nr(X,Y) :- r(X,Z), e(Z,Y).'))
>>> sorted(fmt_fact(k, row) for k, row in d.facts(('r', 2)))
['r(a,b)', 'r(a,c)', 'r(b,c)']
"""
import re
from .terms import Atom, String, Var, Struct, deref
from .reader import read_term
from .writer import fmt
from .tabling import table_keys
from .errors import PlogicError, LimitExceeded

__all__ = ['Datalog', 'fmt_fact']

COMPARISONS = {'=', '\\=', '==', '\\==', '<', '>', '=<', '>='}
CONTROL_NAMES = {',': 'conjunction', ';': 'disjunction (`;`)', '->': 'if-then-else (`->`)', '*->': 'soft-cut (`*->`)',
                 '!': 'cut (`!`)', 'is': 'arithmetic (`is/2`)', 'findall': '`findall/3`', 'call': '`call/N`',
                 '=:=': 'arithmetic comparison (`=:=`)', '=\\=': 'arithmetic comparison (`=\\=`)'}

_NOLISTS = 'there are no lists'
_NOAGG = 'there are no lists or aggregates; derive the facts you need with rules'
_NOCTL = 'write the inner goal as an ordinary body literal'
_NOARITH = 'there is no arithmetic, only comparisons (`<`, `=<`, `>`, `>=`) of bound integers'
_NOSIDE = 'rules cannot have side effects'
_TYPETEST = 'there are no type tests; every argument is an atom or an integer'
_STDORDER = 'to keep each pair only once, use `\\=`, or `<` when the values are integers'
# Prolog predicates models reach for in Datalog: name -> (arities, hint). Reported when the call
# would be rejected anyway (a compound argument, or no facts or rules for it).
PROLOG_HABITS = {
    **{k: ((2,), _STDORDER) for k in ('@<', '@>', '@=<', '@>=')}, 'compare': ((3,), _STDORDER),
    **{k: ((3, 4), _NOAGG) for k in ('setof', 'bagof', 'aggregate_all', 'aggregate')},
    'forall': ((2,), 'for "every X has Y", define a helper for a counterexample and negate it: '
                     '`missing(X) :- x(X), \\+ y(X).`'),
    **{k: ((1, 2, 3), _NOLISTS) for k in ('length', 'member', 'memberchk', 'append', 'nth0', 'nth1', 'last',
                                          'msort', 'sort', 'predsort', 'reverse', 'sum_list', 'sumlist',
                                          'max_list', 'min_list', 'list_to_set', 'exclude', 'include', 'maplist')},
    **{k: ((1,), _NOCTL) for k in ('once', 'ignore')},
    **{k: ((2, 3), _NOARITH) for k in ('between', 'succ', 'plus')},
    **{k: ((0, 1, 2), _NOSIDE) for k in ('write', 'writeln', 'print', 'format', 'nl', 'assert', 'asserta',
                                         'assertz', 'retract')},
    **{k: ((1,), _TYPETEST) for k in ('var', 'nonvar', 'atom', 'number', 'integer', 'atomic', 'compound',
                                      'ground', 'is_list')},
}


def habit_hint(name, n):
    "The hint for a Prolog predicate that Datalog mode lacks, or None."
    h = PROLOG_HABITS.get(name)
    return h[1] if h and n in h[0] else None


def fmt_fact(key, row):
    return fmt(Struct(key[0], row)) if row else fmt(Atom(key[0]))


def _short(text): return re.sub(r'\s+', ' ', text).strip()


def _fmt(t): return fmt(t, varnames=True)


class Relation:
    "A set of tuples with lazily built hash indexes on bound positions."
    __slots__ = ('rows', 'set', 'idx')
    def __init__(self): self.rows, self.set, self.idx = [], set(), {}

    def add(self, row):
        if row in self.set: return False
        self.set.add(row); self.rows.append(row)
        for pos, ix in self.idx.items(): ix.setdefault(tuple(row[i] for i in pos), []).append(row)
        return True

    def lookup(self, pos, vals):
        if not pos: return self.rows
        ix = self.idx.get(pos)
        if ix is None:
            ix = self.idx[pos] = {}
            for r in self.rows: ix.setdefault(tuple(r[i] for i in pos), []).append(r)
        return ix.get(vals, ())


class Rule:
    __slots__ = ('index', 'head', 'key', 'body', 'nvars', 'line', 'text', 'deps')


def _const_ok(x): return type(x) is Atom and x.name != '[]' or type(x) is int


class _Compiler:
    "Checks one clause and compiles it to slot-based literals."
    def __init__(self, line, text):
        self.line, self.text, self.slots = line, _short(text), {}

    def fail(self, cat, msg): raise PlogicError(cat, f'line {self.line}: `{self.text}` {msg}', line=self.line)

    def unsupported(self, what, hint=None):
        self.fail('unsupported_construct', f'uses {what}, which Datalog mode does not support' + (f'; {hint}' if hint else ''))

    def arg(self, t, anon_ok=False):
        t = deref(t)
        if type(t) is Var:
            if t.name == '_' and anon_ok: return ('_',)
            if t not in self.slots: self.slots[t] = len(self.slots)
            return ('v', self.slots[t])
        if _const_ok(t): return ('c', t)
        if type(t) is float: self.unsupported(f'the float `{_fmt(t)}` (only atoms and integers are allowed)')
        if type(t) is String: self.unsupported(f'the string `{_fmt(t)}` (only atoms and integers are allowed)')
        if type(t) is Atom or type(t) is Struct and t.name == '.' and len(t.args) == 2: self.unsupported(f'the list `{_fmt(t)}`')
        if type(t) is Struct and t.name in ('+', '-', '*', '/', '//', 'mod', '^', '**') and len(t.args) in (1, 2):
            self.unsupported(f'the arithmetic expression `{_fmt(t)}`')
        self.unsupported(f'the compound term `{_fmt(t)}` (only atoms, integers and variables are allowed as arguments)')

    def atom(self, t, anon_ok=False):
        t = deref(t)
        if type(t) is Atom: return (t.name, 0), ()
        return (t.name, len(t.args)), tuple(self.arg(a, anon_ok) for a in t.args)

    def literal(self, g):
        g = deref(g)
        if type(g) is Var: self.unsupported('a variable as a goal')
        if type(g) not in (Atom, Struct): self.unsupported(f'`{_fmt(g)}` as a goal')
        name, n = g.name, (len(g.args) if type(g) is Struct else 0)
        if name in (';', '*->') and n == 2 and type(deref(g.args[0])) is Struct and deref(g.args[0]).name in ('->', '*->') \
                and len(deref(g.args[0]).args) == 2:
            self.unsupported(f'{CONTROL_NAMES[deref(g.args[0]).name]} with an else branch',
                             'write one rule per case, with the condition (or its negation with `\\+`) in each body')
        if name == '->' and n == 2:
            self.unsupported(CONTROL_NAMES[name], 'put the condition in the rule body as an ordinary literal')
        if name == ';' and n == 2: self.unsupported(CONTROL_NAMES[name], 'write one rule per alternative')
        if name in CONTROL_NAMES and not (name == ',' and n != 2): self.unsupported(CONTROL_NAMES[name])
        if name in ('not', '\\+') and n == 1 and type(deref(g.args[0])) is Struct and deref(g.args[0]).name == ',':
            self.unsupported(f'`{name}` applied to the conjunction `{_fmt(g.args[0])}`',
                             'define a helper predicate for the conjunction and negate that: '
                             '`both(X) :- a(X), b(X).` then `\\+ both(X)`')
        if name == 'not' and n == 1 and type(deref(g.args[0])) in (Atom, Struct):
            self.unsupported(f'`not/1` in `{_fmt(g)}`', f'write negation as `\\+ {_fmt(g.args[0])}`')
        hint = habit_hint(name, n)
        if hint and any(type(deref(a)) not in (Var, Atom, int) for a in (g.args if type(g) is Struct else ())):
            self.unsupported(f'the Prolog predicate `{name}/{n}`', hint)
        if name == '\\+' and n == 1:
            inner = deref(g.args[0])
            if type(inner) not in (Atom, Struct) or inner.name in COMPARISONS or inner.name in CONTROL_NAMES or inner.name == '\\+':
                self.unsupported(f'`\\+` applied to `{_fmt(inner)}` (negate a single predicate call)')
            key, args = self.atom(inner, anon_ok=True)
            return ('neg', key, args)
        if name in COMPARISONS and n == 2: return ('cmp', name, self.arg(g.args[0]), self.arg(g.args[1]))
        if name in ('true', 'fail', 'false') and n == 0: self.unsupported(f'`{name}`')
        key, args = self.atom(g)
        return ('pos', key, args)


def _vars(args): return {a[1] for a in args if a[0] == 'v'}


def compile_rule(term, line, text, index):
    "Check a clause for Datalog mode and compile it. Returns `(key, row)` for a fact or a `Rule`."
    c = _Compiler(line, text)
    head, body = term, None
    if type(term) is Struct and term.name == ':-' and len(term.args) == 2: head, body = term.args
    head = deref(head)
    if type(head) is Struct and head.name in (':-', '?-') and len(head.args) == 1:
        c.unsupported('a directive (`:- ...`)')
    if type(head) not in (Atom, Struct): c.fail('type_error', 'has a head that is not a predicate')
    if head.name in COMPARISONS or head.name in CONTROL_NAMES or head.name == '\\+':
        c.fail('permission_error', f'redefines the built-in {head.name}')
    key, hargs = c.atom(head)
    if body is None:
        if any(a[0] != 'c' for a in hargs):
            names = [v.name for v, i in c.slots.items()]
            c.fail('unsafe_rule', f"is a fact with variable{'s' if len(names) > 1 else ''} {', '.join(names)}; facts must be ground")
        return key, tuple(a[1] for a in hargs)
    goals, stack = [], [body]
    while stack:
        g = deref(stack.pop())
        if type(g) is Struct and g.name == ',' and len(g.args) == 2: stack.extend((g.args[1], g.args[0]))
        else: goals.append(c.literal(g))
    names = {i: v.name for v, i in c.slots.items()}
    bound = set()
    for l in goals:
        if l[0] == 'pos': bound |= _vars(l[2])
    changed = True
    while changed:  # `X = a` and `X = Y` with one side bound bind the other side
        changed = False
        for l in goals:
            if l[0] == 'cmp' and l[1] == '=':
                sides = [l[2], l[3]]
                if any(s[0] == 'c' or s[1] in bound for s in sides):
                    for s in sides:
                        if s[0] == 'v' and s[1] not in bound: bound.add(s[1]); changed = True
    def unsafe(vs, where):
        bad = sorted(names[i] for i in vs - bound)
        if bad:
            c.fail('unsafe_rule', f"is unsafe: variable{'s' if len(bad) > 1 else ''} {', '.join(bad)} {where} "
                   f"must also appear in a positive body literal")
    unsafe(_vars(hargs), 'in the head')
    for l in goals:
        if l[0] == 'neg': unsafe(_vars(l[2]), f'in `\\+ {l[1][0]}/{l[1][1]}`')
        if l[0] == 'cmp' and l[1] != '=': unsafe(_vars((l[2], l[3])), f'in the comparison `{l[1]}`')
    r = Rule()
    r.index, r.head, r.key, r.nvars, r.line, r.text = index, hargs, key, len(c.slots), line, c.text
    r.body = _schedule(goals)
    r.deps = [(l[1], l[0] == 'neg') for l in goals if l[0] in ('pos', 'neg')]
    return r


def _schedule(goals):
    "Order literals: each filter (comparison, negation) runs as soon as its variables are bound."
    out, bound, rest = [], set(), list(goals)
    def ready(l):
        if l[0] == 'cmp':
            if l[1] == '=': return any(s[0] == 'c' or s[1] in bound for s in (l[2], l[3]))
            return _vars((l[2], l[3])) <= bound
        return l[0] == 'neg' and _vars(l[2]) <= bound
    while rest:
        f = next((l for l in rest if l[0] != 'pos' and ready(l)), None)
        if f is None: f = next((l for l in rest if l[0] == 'pos'), rest[0])
        rest.remove(f)
        out.append(f)
        if f[0] == 'pos': bound |= _vars(f[2])
        elif f[0] == 'cmp' and f[1] == '=': bound |= _vars((f[2], f[3]))
    return tuple(out)


def _cmp(op, a, b):
    if op in ('<', '>', '=<', '>='):
        for x in (a, b):
            if type(x) is not int: raise PlogicError('type_error', f'expected a number, found `{fmt(x)}` in `{op}`', expected='evaluable', culprit=fmt(x))
        return a < b if op == '<' else a > b if op == '>' else a <= b if op == '=<' else a >= b
    same = a is b if type(a) is Atom or type(b) is Atom else (type(a) is type(b) and a == b)
    return same if op in ('=', '==') else not same


def _sccs(nodes, edges):
    "Iterative Tarjan. Returns strongly connected components, dependencies first."
    index, low, onstack, stack, out, counter = {}, {}, set(), [], [], [0]
    for root in nodes:
        if root in index: continue
        work = [(root, iter(edges.get(root, ())))]
        index[root] = low[root] = counter[0]; counter[0] += 1
        stack.append(root); onstack.add(root)
        while work:
            v, it = work[-1]
            w = next(it, None)
            if w is not None:
                if w not in index:
                    index[w] = low[w] = counter[0]; counter[0] += 1
                    stack.append(w); onstack.add(w)
                    work.append((w, iter(edges.get(w, ()))))
                elif w in onstack: low[v] = min(low[v], index[w])
                continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop(); onstack.discard(w); comp.append(w)
                    if w == v: break
                out.append(comp)
    return out


class Datalog:
    "A Datalog program: facts, rules, the computed model and each fact's first derivation."
    def __init__(self):
        self.edb = {}       # key -> {row: (line, text)}
        self.rules, self.strata = [], []
        self.dirty = True   # the model needs recomputing
        self.model, self.prov, self.log = {}, {}, []

    # ---------- loading and checks ----------

    def add(self, clauses):
        edb = {k: dict(v) for k, v in self.edb.items()}
        rules = list(self.rules)
        for c in clauses:
            t = deref(c.term)
            if type(t) is Struct and t.name == ':-' and len(t.args) == 1 and type(deref(t.args[0])) is Struct \
               and deref(t.args[0]).name == 'table':
                table_keys(deref(t.args[0]).args[0], c.line)  # every Datalog predicate is evaluated to completion already
                continue
            r = compile_rule(c.term, c.line, c.text, len(rules))
            if isinstance(r, Rule): rules.append(r)
            else: edb.setdefault(r[0], {}).setdefault(r[1], (c.line, _short(c.text)))
        self._stratify(edb, rules)
        self.edb, self.rules, self.dirty = edb, rules, True

    def _stratify(self, edb, rules):
        keys = list(edb) + [r.key for r in rules]
        edges, neg = {}, []
        for r in rules:
            for k, is_neg in r.deps:
                edges.setdefault(r.key, []).append(k)
                if is_neg: neg.append((r, k))
        comps = _sccs(list(dict.fromkeys(keys + [k for r in rules for k, _ in r.deps])), edges)
        where = {k: i for i, comp in enumerate(comps) for k in comp}
        for r, k in neg:
            if where[r.key] == where[k]:
                cyc = ', '.join(f'{a}/{b}' for a, b in sorted(comps[where[k]]))
                raise PlogicError('unstratified_negation',
                                  f'line {r.line}: `{r.text}` negates {k[0]}/{k[1]}, which depends on {r.key[0]}/{r.key[1]} '
                                  f'(recursion through negation among {cyc})', line=r.line, predicate=f'{k[0]}/{k[1]}')
        self.strata = comps

    # ---------- evaluation ----------

    def compute(self, budget):
        "Compute the model (semi-naive, stratum by stratum). `budget` is a one-item list of remaining steps."
        defined = set(self.edb) | {r.key for r in self.rules}
        for r in self.rules:
            for k, _ in r.deps:
                if k not in defined and habit_hint(*k):
                    raise PlogicError('unsupported_construct', f'line {r.line}: `{r.text}` uses the Prolog predicate '
                                      f'`{k[0]}/{k[1]}`, which Datalog mode does not support; {habit_hint(*k)}',
                                      line=r.line, predicate=f'{k[0]}/{k[1]}')
                if k not in defined:
                    raise PlogicError('existence_error', f'line {r.line}: `{r.text}` uses {k[0]}/{k[1]}, which has no facts or rules',
                                      line=r.line, predicate=f'{k[0]}/{k[1]}')
        model, prov, log = {}, {}, []
        for k, rows in self.edb.items():
            rel = model.setdefault(k, Relation())
            for row, info in rows.items():
                rel.add(row); prov[(k, row)] = ('given',) + info
        for comp in self.strata:
            cset = set(comp)
            rules = [r for r in self.rules if r.key in cset]
            if not rules: continue
            for k in comp: model.setdefault(k, Relation())
            delta = self._round(rules, model, None, cset, prov, log, budget)
            while delta:
                rec = [r for r in rules if any(k in cset and not n for k, n in r.deps)]
                delta = self._round(rec, model, delta, cset, prov, log, budget)
        self.model, self.prov, self.log, self.dirty = model, prov, log, False

    def _round(self, rules, model, delta, cset, prov, log, budget):
        new = {}
        for r in rules:
            if delta is None: sources = [None]
            else: sources = [i for i, l in enumerate(r.body) if l[0] == 'pos' and l[1] in cset and l[1] in delta]
            for d in sources:
                for env, prem, negs in self.join(r.body, model, delta, d, [None] * r.nvars, budget):
                    row = tuple(a[1] if a[0] == 'c' else env[a[1]] for a in r.head)
                    if row in model[r.key].set or row in new.get(r.key, {}): continue
                    new.setdefault(r.key, {})[row] = None
                    prov[(r.key, row)] = ('rule', r.index, prem, negs)
                    log.append((r.key, row))
        out = {}
        for k, rows in new.items():
            rel = out[k] = Relation()
            for row in rows:
                model[k].add(row); rel.add(row)
        return out

    def join(self, body, model, delta, d, env, budget, lookup_neg=None):
        "Yield `(env, premises, negated)` for each way to satisfy `body`. Iterative over literals."
        n = len(body)
        prem, negs = [None] * n, []
        iters = [None] * n
        bound_here = [()] * n
        i = 0
        def enter(i):
            l = body[i]
            kind = l[0]
            if kind == 'pos':
                rel = (delta if i == d else model).get(l[1])
                if rel is None: return iter(())
                pos = tuple(j for j, a in enumerate(l[2]) if a[0] == 'c' or env[a[1]] is not None)
                vals = tuple(l[2][j][1] if l[2][j][0] == 'c' else env[l[2][j][1]] for j in pos)
                return iter(rel.lookup(pos, vals))
            return iter((None,))
        iters[0] = enter(0) if n else None
        if n == 0:
            yield env, [], []
            return
        while i >= 0:
            for v in bound_here[i]: env[v] = None
            bound_here[i] = ()
            l = body[i]
            ok = False
            for row in iters[i]:
                budget[0] -= 1
                if budget[0] < 0: raise LimitExceeded('step_limit', 'step limit exceeded while evaluating the Datalog program')
                ok, newly = self.match(l, row, env, model if lookup_neg is None else lookup_neg)
                if ok:
                    bound_here[i] = newly
                    prem[i] = (l[1], row) if l[0] == 'pos' else None
                    break
            if not ok:
                i -= 1
                continue
            if i == n - 1:
                yield env, [p for p in prem if p is not None], [p for p in self._negs(body, env)]
                continue
            i += 1
            iters[i] = enter(i)

    def _negs(self, body, env):
        for l in body:
            if l[0] == 'neg' and all(a[0] != '_' for a in l[2]):
                yield (l[1], tuple(a[1] if a[0] == 'c' else env[a[1]] for a in l[2]))

    def match(self, l, row, env, model):
        "Check literal `l` (with `row` for a positive literal); return `(ok, newly bound slots)`."
        kind = l[0]
        if kind == 'pos':
            newly = []
            for a, x in zip(l[2], row):
                if a[0] == 'c': continue  # already selected by the index
                cur = env[a[1]]
                if cur is None: env[a[1]] = x; newly.append(a[1])
                elif not (cur is x or (type(cur) is int and type(x) is int and cur == x)):
                    for v in newly: env[v] = None
                    return False, ()
            return True, tuple(newly)
        if kind == 'neg':
            rel = model.get(l[1])
            if rel is None: return True, ()
            pos = tuple(j for j, a in enumerate(l[2]) if a[0] != '_')
            vals = tuple(l[2][j][1] if l[2][j][0] == 'c' else env[l[2][j][1]] for j in pos)
            return not rel.lookup(pos, vals), ()
        _, op, a, b = l
        va = a[1] if a[0] == 'c' else env[a[1]]
        vb = b[1] if b[0] == 'c' else env[b[1]]
        if op == '=' and (va is None or vb is None):
            slot, val = (a[1], vb) if va is None else (b[1], va)
            env[slot] = val
            return True, (slot,)
        return _cmp(op, va, vb), ()

    def facts(self, key):
        if self.dirty: self.compute([10**12])
        rel = self.model.get(key)
        return [(key, r) for r in rel.rows] if rel else []

    # ---------- queries ----------

    def query(self, goal, names, max_steps, out, trace=False, max_trace_events=10_000):
        budget = [max_steps]
        try:
            if self.dirty: self.compute(budget)
            c = _Compiler(0, _fmt(goal))
            c.fail = lambda cat, msg: (_ for _ in ()).throw(PlogicError(cat, f'query `{c.text}` {msg}'))
            goals, stack = [], [goal]
            while stack:
                g = deref(stack.pop())
                if type(g) is Struct and g.name == ',' and len(g.args) == 2: stack.extend((g.args[1], g.args[0]))
                else: goals.append(c.literal(g))
            for l in goals:
                if l[0] in ('pos', 'neg') and l[1] not in self.model and l[1] not in self.edb and habit_hint(*l[1]):
                    raise PlogicError('unsupported_construct', f'query `{c.text}` uses the Prolog predicate `{l[1][0]}/{l[1][1]}`, '
                                      f'which Datalog mode does not support; {habit_hint(*l[1])}', predicate=f'{l[1][0]}/{l[1][1]}')
                if l[0] in ('pos', 'neg') and l[1] not in self.model and l[1] not in self.edb:
                    raise PlogicError('existence_error', f'unknown predicate {l[1][0]}/{l[1][1]}', predicate=f'{l[1][0]}/{l[1][1]}')
            body = _schedule(goals)
            bound = set()
            for l in body:
                if l[0] == 'pos': bound |= _vars(l[2])
                elif l[0] == 'cmp' and l[1] == '=' and any(s[0] == 'c' or s[1] in bound for s in (l[2], l[3])): bound |= _vars((l[2], l[3]))
                elif l[0] == 'cmp' and l[1] == '=' or not (_vars(l[2]) if l[0] == 'neg' else _vars((l[2], l[3]))) <= bound:
                    raise PlogicError('unsafe_rule', f'query `{c.text}`: a variable in a negation or comparison is not bound by a positive literal')
            slot_of = {v: c.slots[v] for v in names.values() if v in c.slots}
            seen, sols = set(), []
            for env, _, _ in self.join(body, self.model, None, None, [None] * len(c.slots), budget):
                vals = tuple((k, env[slot_of[v]]) for k, v in names.items() if v in slot_of)
                if vals in seen: continue
                seen.add(vals)
                sols.append(vals)
            sols.sort(key=lambda s: [fmt(v) for _, v in s])
        finally:
            out['steps'] = max_steps - budget[0]
            if trace: out['trace'] = self.derivation_log(max_trace_events)
        for s in sols: yield dict(s)

    # ---------- provenance ----------

    def derivation_log(self, cap):
        out = []
        for k, row in self.log:
            if len(out) >= cap: out.append({'truncated': True}); break
            _, ri, prem, _ = self.prov[(k, row)]
            r = self.rules[ri]
            out.append({'fact': fmt_fact(k, row), 'rule': ri, 'line': r.line, 'premises': [fmt_fact(*p) for p in prem]})
        return out

    def _ground(self, text):
        t = deref(read_term(text))
        if type(t) not in (Atom, Struct): raise ValueError(f'not a fact: {text!r}')
        c = _Compiler(0, text)
        key, args = c.atom(t)
        if any(a[0] != 'c' for a in args): raise ValueError(f'fact must be ground: {text!r}')
        return key, tuple(a[1] for a in args)

    def explain(self, fact):
        "Proof tree of `fact` as nested dicts, or None if it does not hold."
        if self.dirty: self.compute([10**12])
        root = self._ground(fact)
        if root not in self.prov: return None
        nodes = {}
        stack = [(root, False)]
        while stack:  # post-order, so no recursion on long derivation chains
            f, done = stack.pop()
            if f in nodes: continue
            p = self.prov[f]
            if p[0] == 'given':
                nodes[f] = {'fact': fmt_fact(*f), 'given': True, 'line': p[1], 'clause': p[2]}
                continue
            if not done:
                stack.append((f, True))
                stack.extend((q, False) for q in p[2] if q not in nodes)
                continue
            r = self.rules[p[1]]
            nodes[f] = {'fact': fmt_fact(*f), 'rule': r.index, 'line': r.line, 'clause': r.text,
                        'premises': [nodes[q] for q in p[2]], 'absent': [fmt_fact(*q) for q in p[3]]}
        return nodes[root]

    def follows(self, fact, from_facts=()):
        """True if one rule application derives `fact` from `from_facts` plus the program's facts.

        The premises in `from_facts` are taken as given (check each one with its own
        `follows` call); negated literals are checked against the program's model.
        """
        if self.dirty: self.compute([10**12])
        key, row = self._ground(fact)
        db = {}
        for k, rows in self.edb.items():
            rel = db.setdefault(k, Relation())
            for r in rows: rel.add(r)
        for f in from_facts:
            k, r = self._ground(f)
            db.setdefault(k, Relation()).add(r)
        for rule in self.rules:
            if rule.key != key: continue
            env = [None] * rule.nvars
            ok = True
            for a, x in zip(rule.head, row):
                if a[0] == 'c':
                    if not _cmp('==', a[1], x): ok = False
                elif env[a[1]] is None: env[a[1]] = x
                elif not _cmp('==', env[a[1]], x): ok = False
            if not ok: continue
            for _ in self.join(rule.body, db, None, None, env, [10**9], lookup_neg=self.model): return True
        return False
