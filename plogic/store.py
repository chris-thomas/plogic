"""Bindings, trail, unification and the standard order of terms.

>>> X = Var(); t = Trail()
>>> unify(Struct('f', (X, 1)), Struct('f', (Atom('a'), 1)), t), deref(X)
(True, Atom('a'))
>>> t.undo(0); X.ref is None
True
"""
import math
from functools import cmp_to_key
from .terms import Atom, String, Var, Struct, deref

__all__ = ['Trail', 'unify', 'compare', 'sort_key', 'is_ground', 'term_vars']


class Trail:
    "Bound variables, in binding order, so backtracking can unbind them."
    __slots__ = ('vars',)
    def __init__(self): self.vars = []
    def __len__(self): return len(self.vars)

    def bind(self, v, value):
        v.ref = value
        self.vars.append(v)

    def undo(self, n):
        vs = self.vars
        while len(vs) > n: vs.pop().ref = None


def unify(a, b, trail):
    "Unify `a` and `b` (no occurs check), recording bindings on `trail`."
    stack = [(a, b)]
    while stack:
        a, b = stack.pop()
        a = deref(a); b = deref(b)
        if a is b: continue
        ta, tb = type(a), type(b)
        if ta is Var:
            # bind the younger variable to the older one
            if tb is Var and b.id > a.id: trail.bind(b, a)
            else: trail.bind(a, b)
        elif tb is Var: trail.bind(b, a)
        elif ta is Struct:
            if tb is not Struct or a.name != b.name or len(a.args) != len(b.args): return False
            stack.extend(zip(a.args, b.args))
        elif ta is not tb or (a != b and not (ta is float and a != a and b != b)): return False  # NaN = NaN, as SWI
        elif ta is float and a == 0 and math.copysign(1.0, a) != math.copysign(1.0, b): return False  # -0.0 \= 0.0
    return True


def _rank(t):
    tt = type(t)
    if tt is Var: return 0
    if tt is int or tt is float: return 1
    if tt is String: return 3  # strings sort before atoms, as in SWI-Prolog
    if tt is Atom: return 4
    return 5


def _cname(name, n):
    "A compound's name for ordering: a list cell is `'[|]'`, as in SWI-Prolog 7."
    return '[|]' if name == '.' and n == 2 else name


def compare(a, b):
    "Standard order: Var < Number < String < Atom < Compound, as SWI-Prolog orders them. Returns -1, 0 or 1."
    stack = [(a, b)]
    while stack:
        a, b = stack.pop()
        a = deref(a); b = deref(b)
        if a is b: continue
        ra, rb = _rank(a), _rank(b)
        if ra != rb: return -1 if ra < rb else 1
        if ra == 0: return -1 if a.id < b.id else 1
        if ra == 1:
            an, bn = a != a, b != b  # NaN equals NaN and sorts before every other number, as in SWI-Prolog
            if an or bn:
                if an and bn: continue
                return -1 if an else 1
            if a != b: return -1 if a < b else 1
            if type(a) is not type(b): return -1 if type(a) is float else 1
            if type(a) is float and a == 0:  # -0.0 @< 0.0, as in SWI-Prolog
                sa, sb = math.copysign(1.0, a), math.copysign(1.0, b)
                if sa != sb: return -1 if sa < sb else 1
            continue
        if ra == 3:
            if a != b: return -1 if a < b else 1
            continue
        if ra == 4: return -1 if a.name < b.name else 1
        la, lb = len(a.args), len(b.args)
        if la != lb: return -1 if la < lb else 1
        if a.name != b.name:
            na, nb = _cname(a.name, la), _cname(b.name, lb)
            return -1 if na < nb else 1
        stack.extend(zip(reversed(a.args), reversed(b.args)))
    return 0


sort_key = cmp_to_key(compare)


def term_vars(t):
    "Unbound variables of `t`, depth-first left to right, without duplicates."
    seen, out, stack = set(), [], [t]
    while stack:
        x = deref(stack.pop())
        if type(x) is Var:
            if x not in seen:
                seen.add(x)
                out.append(x)
        elif type(x) is Struct: stack.extend(reversed(x.args))
    return out


def is_ground(t):
    stack = [t]
    while stack:
        x = deref(stack.pop())
        if type(x) is Var: return False
        if type(x) is Struct: stack.extend(x.args)
    return True
