"""The dynamic database: `assertz/1`, `asserta/1`, `assert/1`, `retract/1`, `retractall/1`,
`clause/2` and `abolish/1`.

Predicates created by `assert*`, `retractall` or a `:- dynamic` directive are dynamic. Consulted
predicates are static: changing them is a `permission_error`, as in ISO and SWI-Prolog. Running
calls see the clauses as they were when called (the logical update view).
"""
from .terms import Atom, Var, Struct, TRUE, deref, list_items
from .errors import PlogicError
from .writer import fmt
from .builtins import DET, NONDET, det, nondet, type_error, inst_error
from .solver import Pred, StoredClause, compile_clause, unify_head, clause_body, instantiate, CONTROL

__all__ = ['split_clause', 'declare_dynamic']


def _pi(key): return Struct('/', (Atom(key[0]), key[1]))


def _perm(action, type_, key, why):
    return PlogicError('permission_error', f'cannot {action} {key[0]}/{key[1]}: {why}',
                       Struct('permission_error', (Atom(action), Atom(type_), _pi(key))))


def _callable(t, what):
    t = deref(t)
    if type(t) is Var: raise inst_error(f'{what} is an unbound variable')
    if type(t) not in (Atom, Struct): raise type_error('callable', t)
    return t


def split_clause(t):
    "Head and body of a clause term (`H :- B` or a fact)."
    t = deref(t)
    if type(t) is Struct and t.name == ':-' and len(t.args) == 2: return _callable(t.args[0], 'the clause head'), deref(t.args[1])
    return _callable(t, 'the clause'), TRUE


def _key(h): return (h.name, len(h.args)) if type(h) is Struct else (h.name, 0)


def _builtin(eng, key): return key in CONTROL or key in DET or key in NONDET or key in eng.pyfns


def _modifiable(eng, key, create):
    "The dynamic `Pred` for `key` (created if `create`), or None if it doesn't exist."
    if _builtin(eng, key): raise _perm('modify', 'static_procedure', key, 'it is a built-in predicate')
    if key in eng.library and key not in eng.db: raise _perm('modify', 'static_procedure', key, 'it is a library predicate')
    p = eng.db.get(key)
    if p is not None and not p.dynamic:
        raise _perm('modify', 'static_procedure', key, 'it was consulted, so it is static (declare it with `:- dynamic '
                    f'{key[0]}/{key[1]}.` to change it at run time)')
    if p is None and create: p = eng.db[key] = Pred(dynamic=True)
    return p


def declare_dynamic(eng, spec, line=0):
    "Handle `dynamic(Spec)`: `f/1`, `(f/1, g/2)` or `[f/1, g/2]`."
    spec = deref(spec)
    items = list_items(spec)[0] if type(spec) is Struct and spec.name == '.' else []
    if not items:
        stack = [spec]
        while stack:
            s = deref(stack.pop())
            if type(s) is Struct and s.name == ',' and len(s.args) == 2: stack.extend((s.args[1], s.args[0]))
            else: items.append(s)
    for s in items:
        s = deref(s)
        if not (type(s) is Struct and s.name == '/' and len(s.args) == 2 and type(deref(s.args[0])) is Atom and type(deref(s.args[1])) is int):
            raise PlogicError('type_error', f'dynamic: expected name/arity, found `{fmt(s)}`', expected='predicate_indicator',
                              culprit=fmt(s), line=line)
        key = (deref(s.args[0]).name, deref(s.args[1]))
        if _builtin(eng, key) or key in eng.library: raise _perm('modify', 'static_procedure', key, 'it is a built-in or library predicate')
        p = eng.db.get(key)
        if p is not None and not p.dynamic and p.clauses:
            raise _perm('modify', 'static_procedure', key, 'an earlier consult defined it as static; declare it dynamic '
                        'in the same program text as its clauses')
        if p is None or not p.dynamic: eng.db[key] = Pred(dynamic=True)


def _assert(front):
    def fn(m, a):
        eng = m.eng
        head, body = split_clause(a[0])
        if type(body) in (int, float): raise type_error('callable', body)
        key = _key(head)
        p = _modifiable(eng, key, True)
        c = compile_clause(Struct(':-', (head, body)) if body is not TRUE else head, 0, fmt(a[0]) + '.')
        if front: eng.db[key] = Pred([c] + p.clauses, True)
        else: p.add(c)
        return True
    return fn


DET[('assertz', 1)] = DET[('assert', 1)] = _assert(False)
DET[('asserta', 1)] = _assert(True)


def _match(m, clauses, n, i, head, body):
    "First clause at or after `i` (of the first `n`) matching `head :- body`; returns its index or None."
    trail = m.trail
    while i < n:
        c = clauses[i]
        mark = len(trail)
        vs = [None] * c.nvars
        if type(c.head) is not Atom and not all(unify_head(pa, ta, vs, trail) for pa, ta in zip(c.head.args, head.args)):
            trail.undo(mark); i += 1; continue
        if m.unify(body, clause_body(c, vs)): return i
        trail.undo(mark); i += 1
    return None


@nondet('retract', 1)
def _retract(m, a, state):
    eng = m.eng
    if state is None:
        head, body = split_clause(a[0])
        p = _modifiable(eng, _key(head), False)
        if p is None: return False, None  # ISO: retract on an unknown predicate fails
        state = (_key(head), p.clauses, len(p.clauses), 0)
    key, clauses, n, i = state
    head, body = split_clause(a[0])
    i = _match(m, clauses, n, i, head, body)
    if i is None: return False, None
    cur = eng.db.get(key)
    if cur is not None and any(x is clauses[i] for x in cur.clauses): eng.db[key] = cur.without(clauses[i])
    return True, ((key, clauses, n, i + 1) if i + 1 < n else None)


@det('retractall', 1)
def _retractall(m, a):
    eng = m.eng
    head = _callable(a[0], 'the head')
    key = _key(head)
    p = _modifiable(eng, key, True)
    keep, trail = [], m.trail
    for c in p.clauses:
        mark = len(trail)
        vs = [None] * c.nvars
        hit = type(c.head) is Atom or all(unify_head(pa, ta, vs, trail) for pa, ta in zip(c.head.args, head.args))
        trail.undo(mark)
        if not hit: keep.append(c)
    if len(keep) != len(p.clauses): eng.db[key] = Pred(keep, True)
    return True


@nondet('clause', 2)
def _clause(m, a, state):
    eng = m.eng
    if state is None:
        head = _callable(a[0], 'the head')
        body = deref(a[1])
        if type(body) in (int, float): raise type_error('callable', body)
        key = _key(head)
        if _builtin(eng, key): raise _perm('access', 'private_procedure', key, 'it is a built-in predicate')
        p = eng.db.get(key) or eng.library.get(key)
        if p is None: return False, None
        state = (p.clauses, len(p.clauses), 0)
    clauses, n, i = state
    i = _match(m, clauses, n, i, deref(a[0]), a[1])
    if i is None: return False, None
    return True, ((clauses, n, i + 1) if i + 1 < n else None)


@det('abolish', 1)
def _abolish(m, a):
    s = deref(a[0])
    if type(s) is Var: raise inst_error('abolish/1: the predicate indicator is unbound')
    if not (type(s) is Struct and s.name == '/' and len(s.args) == 2): raise type_error('predicate_indicator', s)
    name, n = deref(s.args[0]), deref(s.args[1])
    if type(name) is Var or type(n) is Var: raise inst_error('abolish/1: the predicate indicator is not fully instantiated')
    if type(name) is not Atom: raise type_error('atom', name)
    if type(n) is not int: raise type_error('integer', n)
    key = (name.name, n)
    if _modifiable(m.eng, key, False) is not None: del m.eng.db[key]
    return True
