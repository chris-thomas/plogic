"""Builtin predicates (other than control constructs, which live in the solver).

A deterministic builtin is `fn(m, args) -> bool`, where `m` is the running
`Machine` (it offers `m.unify`). A nondeterministic builtin is
`fn(m, args, state) -> (ok, next_state)`: `state` is `None` on the first call,
and a `next_state` other than `None` leaves a choicepoint that calls `fn` again.
"""
import math
from .terms import Atom, Var, Struct, NIL, mklist, list_items, deref, indicator
from .store import compare, sort_key, is_ground
from .errors import PlogicError
from .writer import fmt_float

__all__ = ['DET', 'NONDET', 'eval_arith', 'text_of', 'parse_number']

DET, NONDET = {}, {}


def det(name, arity):
    def deco(fn): DET[(name, arity)] = fn; return fn
    return deco


def nondet(name, arity):
    def deco(fn): NONDET[(name, arity)] = fn; return fn
    return deco


def inst_error(msg='argument is not sufficiently instantiated'):
    return PlogicError('instantiation_error', msg)


def type_error(kind, culprit):
    from .writer import fmt
    c = fmt(culprit) if not isinstance(culprit, str) else culprit
    formal = None if isinstance(culprit, str) else Struct('type_error', (Atom(kind), culprit))
    return PlogicError('type_error', f'expected {kind}, found `{c}`', formal, expected=kind, culprit=c)


def eval_error(what): return PlogicError('evaluation_error', f'arithmetic: {what}', culprit=what)


# ---------- Arithmetic ----------

def _int(x, name):
    if type(x) is not int: raise type_error('integer', x)
    return x


def _tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def _div(a, b):
    if b == 0: raise eval_error('zero_divisor')
    if type(a) is int and type(b) is int:
        if a % b == 0: return a // b
    try: return a / b
    except OverflowError: raise eval_error('float_overflow')


def _intdiv(a, b):
    _int(a, '//'); _int(b, '//')
    if b == 0: raise eval_error('zero_divisor')
    return _tdiv(a, b)


def _mod(a, b):
    _int(a, 'mod'); _int(b, 'mod')
    if b == 0: raise eval_error('zero_divisor')
    return a % b


def _rem(a, b):
    _int(a, 'rem'); _int(b, 'rem')
    if b == 0: raise eval_error('zero_divisor')
    return a - b * _tdiv(a, b)


def _pow_caret(a, b):
    if type(a) is int and type(b) is int:
        if b >= 0: return a ** b
        if a == 1: return 1
        if a == -1: return 1 if b % 2 == 0 else -1
        if a == 0: raise eval_error('zero_divisor')
        raise type_error('float', a)  # SWI: int ^ negative int needs a float
    return _fpow(a, b)


def _fpow(a, b):
    try: r = float(a) ** float(b)
    except ZeroDivisionError: raise eval_error('zero_divisor')
    except OverflowError: raise eval_error('float_overflow')
    if isinstance(r, complex): raise eval_error('undefined')
    return r


def _starstar(a, b):
    if type(a) is int and type(b) is int and b >= 0: return a ** b
    return _fpow(a, b)


def _msb(a):
    _int(a, 'msb')
    if a <= 0: raise type_error('positive integer', a)
    return a.bit_length() - 1


def _round(x):
    if type(x) is int: return x
    if math.isinf(x) or math.isnan(x): raise eval_error('undefined')
    return int(math.floor(x + 0.5)) if x >= 0 else -int(math.floor(-x + 0.5))


def _trunc(x):
    if type(x) is int: return x
    if math.isinf(x) or math.isnan(x): raise eval_error('undefined')
    return int(x)


def _sign(x):
    if type(x) is int: return (x > 0) - (x < 0)
    return math.copysign(1.0, x) if x != 0 else 0.0


def _gcd(a, b): return math.gcd(_int(a, 'gcd'), _int(b, 'gcd'))


def _float(x):
    try: return float(x)
    except OverflowError: raise eval_error('float_overflow')


FUNCS = {
    ('+', 2): lambda a, b: a + b, ('-', 2): lambda a, b: a - b, ('*', 2): lambda a, b: a * b,
    ('/', 2): _div, ('//', 2): _intdiv, ('mod', 2): _mod, ('rem', 2): _rem,
    ('^', 2): _pow_caret, ('**', 2): _starstar,
    ('-', 1): lambda a: -a, ('+', 1): lambda a: a, ('abs', 1): abs, ('sign', 1): _sign,
    ('min', 2): lambda a, b: b if b < a else a, ('max', 2): lambda a, b: b if b > a else a,
    ('gcd', 2): _gcd, ('msb', 1): _msb, ('truncate', 1): _trunc, ('integer', 1): _round,
    ('float', 1): _float,
}


def eval_arith(t):
    "Evaluate an arithmetic expression, iteratively (deep left-nested sums are fine)."
    vals, stack = [], [t]
    while stack:
        x = stack.pop()
        if type(x) is tuple:
            key, fn = x
            n = key[1]
            args = vals[len(vals) - n:]
            del vals[len(vals) - n:]
            vals.append(fn(*args))
            continue
        x = deref(x)
        tx = type(x)
        if tx is int or tx is float: vals.append(x)
        elif tx is Var: raise inst_error('arithmetic expression is not sufficiently instantiated')
        elif tx is Struct:
            key = (x.name, len(x.args))
            fn = FUNCS.get(key)
            if fn is None: raise type_error('evaluable', f'{x.name}/{len(x.args)}')
            stack.append((key, fn))
            stack.extend(reversed(x.args))
        elif tx is Atom:
            if x.name == '[]' : raise type_error('evaluable', '[]/0')
            raise type_error('evaluable', f'{x.name}/0')
        else: raise type_error('evaluable', x)
    return vals[0]


@det('is', 2)
def _is(m, a): return m.unify(a[0], eval_arith(a[1]))


def _cmp(op):
    def f(m, a): return op(eval_arith(a[0]), eval_arith(a[1]))
    return f


for _n, _op in [('=:=', lambda x, y: x == y), ('=\\=', lambda x, y: x != y), ('<', lambda x, y: x < y),
                ('>', lambda x, y: x > y), ('=<', lambda x, y: x <= y), ('>=', lambda x, y: x >= y)]:
    DET[(_n, 2)] = _cmp(_op)


# ---------- Unification and comparison ----------

@det('=', 2)
def _unify(m, a): return m.unify(a[0], a[1])


@det('\\=', 2)
def _not_unify(m, a):
    mark = len(m.trail)
    ok = m.unify(a[0], a[1])
    m.trail.undo(mark)
    return not ok


for _n, _op in [('==', lambda c: c == 0), ('\\==', lambda c: c != 0), ('@<', lambda c: c < 0),
                ('@>', lambda c: c > 0), ('@=<', lambda c: c <= 0), ('@>=', lambda c: c >= 0)]:
    DET[(_n, 2)] = (lambda op: lambda m, a: op(compare(a[0], a[1])))(_op)


@det('compare', 3)
def _compare(m, a):
    o = deref(a[0])
    if type(o) is not Var and not (type(o) is Atom and o.name in ('<', '=', '>')):
        raise type_error('atom', o) if type(o) is not Atom else PlogicError('domain_error', f'expected order (<, = or >), found `{o.name}`',
                                                                            Struct('domain_error', (Atom('order'), o)))
    c = compare(a[1], a[2])
    return m.unify(o, Atom('<' if c < 0 else '>' if c > 0 else '='))


# ---------- Type checks ----------

def _proper_list(t):
    items, tail = list_items(t)
    return tail is NIL

_TYPES = {
    'var': lambda t: type(t) is Var, 'nonvar': lambda t: type(t) is not Var,
    'atom': lambda t: type(t) is Atom, 'number': lambda t: type(t) in (int, float),
    'integer': lambda t: type(t) is int, 'float': lambda t: type(t) is float,
    'atomic': lambda t: type(t) in (Atom, int, float), 'compound': lambda t: type(t) is Struct,
    'is_list': _proper_list, 'ground': is_ground,
}
for _n, _f in _TYPES.items():
    DET[(_n, 1)] = (lambda f: lambda m, a: f(deref(a[0])))(_f)


# ---------- Atoms and text ----------

def text_of(t, what='atomic'):
    t = deref(t)
    if type(t) is Atom: return t.name
    if type(t) is int: return str(t)
    if type(t) is float: return fmt_float(t)
    if type(t) is Var: raise inst_error()
    raise type_error(what, t)


def parse_number(s):
    "The number that text `s` denotes (optional sign, Prolog syntax), or `None`."
    from .reader import tokenize
    s = s.strip()
    neg = s.startswith('-')
    if neg or s.startswith('+'): s = s[1:]
    try: toks = tokenize(s)
    except PlogicError: return None
    if len(toks) != 2 or toks[0].kind != 'num' or toks[0].layout: return None
    return -toks[0].val if neg else toks[0].val


def _text_list(t, kind):
    "Text from a list of chars (kind='chars') or codes; None if partial."
    items, tail = list_items(t)
    if type(tail) is Var: return None
    if tail is not NIL: raise type_error('list', t)
    out = []
    for x in items:
        x = deref(x)
        if type(x) is Var: return None
        if kind == 'chars':
            if type(x) is not Atom or len(x.name) != 1: raise type_error('character', x)
            out.append(x.name)
        else:
            if type(x) is not int: raise type_error('integer', x)
            try: out.append(chr(x))
            except (ValueError, OverflowError): raise PlogicError('representation_error', f'invalid character code {x}', Struct('representation_error', (Atom('character_code'),)))
    return ''.join(out)


def _atom_to_list(kind):
    def f(m, a):
        t = deref(a[0])
        if type(t) is not Var:
            s = text_of(t)
            return m.unify(a[1], mklist([Atom(c) for c in s] if kind == 'chars' else [ord(c) for c in s]))
        s = _text_list(a[1], kind)
        if s is None: raise inst_error()
        return m.unify(t, Atom(s))
    return f


DET[('atom_chars', 2)] = _atom_to_list('chars')
DET[('atom_codes', 2)] = _atom_to_list('codes')


@det('atom_length', 2)
def _atom_length(m, a):
    n = deref(a[1])
    if type(n) not in (Var, int): raise type_error('integer', n)
    return m.unify(n, len(text_of(a[0])))


@det('atom_number', 2)
def _atom_number(m, a):
    t = deref(a[0])
    if type(t) is Var:
        n = deref(a[1])
        if type(n) is Var: raise inst_error()
        if type(n) not in (int, float): raise type_error('number', n)
        return m.unify(t, Atom(text_of(n)))
    if type(t) is not Atom: raise type_error('atom', t)
    v = parse_number(t.name)
    return v is not None and m.unify(a[1], v)


@det('number_codes', 2)
def _number_codes(m, a):
    t = deref(a[0])
    if type(t) is not Var:
        if type(t) not in (int, float): raise type_error('number', t)
        return m.unify(a[1], mklist([ord(c) for c in text_of(t)]))
    s = _text_list(a[1], 'codes')
    if s is None: raise inst_error()
    v = parse_number(s)
    if v is None: raise PlogicError('syntax_error', f'illegal number `{s}`', Struct('syntax_error', (Atom('illegal_number'),)))
    return m.unify(t, v)


@det('char_code', 2)
def _char_code(m, a):
    c = deref(a[0])
    if type(c) is Atom:
        if len(c.name) != 1: raise type_error('character', c)
        return m.unify(a[1], ord(c.name))
    if type(c) is not Var: raise type_error('character', c)
    n = deref(a[1])
    if type(n) is Var: raise inst_error()
    if type(n) is not int: raise type_error('integer', n)
    return m.unify(c, Atom(chr(n)))


@det('atom_concat', 3)
def _atom_concat(m, a):
    x, y, z = deref(a[0]), deref(a[1]), deref(a[2])
    if type(x) is not Var and type(y) is not Var: return m.unify(z, Atom(text_of(x) + text_of(y)))
    if type(z) is Var:
        raise inst_error('atom_concat/3: give the first two arguments, or the third and one other')
    s = text_of(z)
    if type(x) is not Var:
        p = text_of(x)
        return s.startswith(p) and m.unify(y, Atom(s[len(p):]))
    if type(y) is not Var:
        q = text_of(y)
        return s.endswith(q) and m.unify(x, Atom(s[:len(s) - len(q)]))
    raise inst_error('atom_concat/3 with only the third argument bound (nondeterministic mode) is not supported yet')


# ---------- Numbers, ranges, lists ----------

def _int_or_var(t):
    t = deref(t)
    if type(t) not in (Var, int): raise type_error('integer', t)
    return t


@nondet('between', 3)
def _between(m, a, state):
    if state is None:
        lo, hi, x = deref(a[0]), deref(a[1]), deref(a[2])
        if type(lo) is Var or type(hi) is Var: raise inst_error()
        if type(lo) is not int: raise type_error('integer', lo)
        if type(hi) is Atom and hi.name in ('inf', 'infinite'): hi = math.inf
        elif type(hi) is not int: raise type_error('integer', hi)
        if type(x) is not Var:
            if type(x) is not int: raise type_error('integer', x)
            return lo <= x <= hi, None
        if lo > hi: return False, None
        state = (lo, hi)
    i, hi = state
    m.unify(a[2], i)
    return True, ((i + 1, hi) if i < hi else None)


@det('succ', 2)
def _succ(m, a):
    x, y = _int_or_var(a[0]), _int_or_var(a[1])
    if type(x) is int:
        if x < 0: raise type_error('not_less_than_zero', x)
        return m.unify(y, x + 1)
    if type(y) is Var: raise inst_error()
    if y < 0: raise type_error('not_less_than_zero', y)
    return y > 0 and m.unify(x, y - 1)


@nondet('length', 2)
def _length(m, a, state):
    if state is None:
        items, tail = list_items(a[0])
        n = _int_or_var(a[1])
        if tail is NIL: return m.unify(n, len(items)), None
        if type(tail) is not Var: return False, None
        if type(n) is int:
            if n < len(items): return False, None
            return m.unify(tail, mklist([Var() for _ in range(n - len(items))])), None
        state = (tail, len(items), 0)
    tail, base, extra = state
    ok = m.unify(tail, mklist([Var() for _ in range(extra)])) and m.unify(a[1], base + extra)
    return ok, (tail, base, extra + 1)


def _sortable(t):
    items, tail = list_items(t)
    if type(tail) is Var: raise inst_error()
    if tail is not NIL: raise type_error('list', t)
    return items


@det('msort', 2)
def _msort(m, a): return m.unify(a[1], mklist(sorted(_sortable(a[0]), key=sort_key)))


@det('sort', 2)
def _sort(m, a):
    out = []
    for x in sorted(_sortable(a[0]), key=sort_key):
        if not out or compare(out[-1], x) != 0: out.append(x)
    return m.unify(a[1], mklist(out))
