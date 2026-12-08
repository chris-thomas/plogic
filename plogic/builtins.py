"""Builtin predicates (other than control constructs, which live in the solver).

A deterministic builtin is `fn(m, args) -> bool`, where `m` is the running
`Machine` (it offers `m.unify`). A nondeterministic builtin is
`fn(m, args, state) -> (ok, next_state)`: `state` is `None` on the first call,
and a `next_state` other than `None` leaves a choicepoint that calls `fn` again.
"""
import math
from .terms import Atom, String, Var, Struct, NIL, mklist, list_items, deref, indicator, int_str, copy_term
from .store import compare, sort_key, is_ground, term_vars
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
    "A type error. `culprit` is a term, or plain text (a `str` that is not a `String`) for a culprit with no term, such as `foo/0`."
    from .writer import fmt
    text = type(culprit) is str
    c = culprit if text else fmt(culprit)
    formal = None if text else Struct('type_error', (Atom(kind), culprit))
    return PlogicError('type_error', f'expected {kind}, found `{c}`', formal, expected=kind, culprit=c)


def eval_error(what): return PlogicError('evaluation_error', f'arithmetic: {what}', culprit=what)


def domain_error(domain, culprit):
    from .writer import fmt
    return PlogicError('domain_error', f'expected {domain}, found `{fmt(culprit)}`', Struct('domain_error', (Atom(domain), culprit)),
                       domain=domain, culprit=fmt(culprit))


MAX_INT_BITS = 1 << 23  # about 2.5 million decimal digits; bigger results are a resource_error, not a hang


def _too_big(bits):
    if bits > MAX_INT_BITS:
        raise PlogicError('resource_error', f'arithmetic: the result would have about {bits:,} bits (the limit is {MAX_INT_BITS:,})',
                          Struct('resource_error', (Atom('memory'),)))


def _ipow(a, b):
    "a ** b for ints, b >= 0, refusing results too big to compute."
    if abs(a) > 1: _too_big(b * (abs(a).bit_length() - 1))
    return a ** b


def _mul(a, b):
    if type(a) is int and type(b) is int and a and b: _too_big(a.bit_length() + b.bit_length() - 1)
    return a * b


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


def _pow_exact(a, b):
    "SWI-Prolog's integer results for powers with a float involved: x**0 is 1, 1**y is 1, 0**y is 0 (y > 0)."
    if b == 0: return 1
    if type(a) is int and a == 1: return 1
    if type(a) is int and a == 0:
        if b != b: return None  # 0 ^ NaN is undefined, as in SWI-Prolog
        if b > 0: return 0
        raise eval_error('zero_divisor')
    return None


def _pow_caret(a, b):
    r = _pow_exact(a, b)
    if r is not None: return r
    if type(a) is int and type(b) is int:
        if b >= 0: return _ipow(a, b)
        if a == 1: return 1
        if a == -1: return 1 if b % 2 == 0 else -1
        if a == 0: raise eval_error('zero_divisor')
        return _fpow(a, b)  # SWI (prefer_rationals=false): 2 ^ -1 =:= 0.5
    return _fpow(a, b)


def _fpow(a, b):
    try: r = float(a) ** float(b)
    except ZeroDivisionError: raise eval_error('zero_divisor')
    except OverflowError: raise eval_error('float_overflow')
    if isinstance(r, complex): raise eval_error('undefined')
    return r


_starstar = _pow_caret  # SWI-Prolog 11 (prefer_rationals=false): `**` and `^` agree, e.g. 2 ** -1 =:= 0.5, -1 ** -2 =:= 1


def _msb(a):
    _int(a, 'msb')
    if a <= 0: raise domain_error('not_less_than_one', a)
    return a.bit_length() - 1


def _round(x):
    if type(x) is int or math.isinf(x) or math.isnan(x): return x  # SWI passes infinity and NaN through
    return int(math.floor(x + 0.5)) if x >= 0 else -int(math.floor(-x + 0.5))


def _trunc(x):
    if type(x) is int or math.isinf(x) or math.isnan(x): return x
    return int(x)


def _sign(x):
    if type(x) is int: return (x > 0) - (x < 0)
    if x != x: return x
    return math.copysign(1.0, x) if x != 0 else 0.0


def _gcd(a, b): return math.gcd(_int(a, 'gcd'), _int(b, 'gcd'))


def _order(x):
    "Sort key for min/max: numeric value, with -0.0 just below 0 and 0.0 (as SWI-Prolog orders them)."
    return (x, 0 if type(x) is float and x == 0 and math.copysign(1.0, x) < 0 else 1)


def _minmax(want_max):
    def f(a, b):
        if a != a: return a  # NaN wins, as in SWI-Prolog
        if b != b: return b
        ka, kb = _order(a), _order(b)
        if ka == kb: return a if type(a) is float else b  # equal mixed int/float: SWI returns the float
        return (a if ka > kb else b) if want_max else (a if ka < kb else b)
    return f


def _float(x):
    try: return float(x)
    except OverflowError: raise eval_error('float_overflow')


FUNCS = {
    ('+', 2): lambda a, b: a + b, ('-', 2): lambda a, b: a - b, ('*', 2): _mul,
    ('/', 2): _div, ('//', 2): _intdiv, ('mod', 2): _mod, ('rem', 2): _rem,
    ('^', 2): _pow_caret, ('**', 2): _starstar,
    ('-', 1): lambda a: -a, ('+', 1): lambda a: a, ('abs', 1): abs, ('sign', 1): _sign,
    ('min', 2): _minmax(False), ('max', 2): _minmax(True),
    ('gcd', 2): _gcd, ('msb', 1): _msb, ('truncate', 1): _trunc, ('integer', 1): _round,
    ('float', 1): _float,
}


_CHECKED = {('+', 2), ('-', 2), ('*', 2), ('/', 2), ('^', 2), ('**', 2)}


def eval_arith(t):
    """Evaluate an arithmetic expression, iteratively (deep left-nested sums are fine).

    As in SWI-Prolog, arguments are evaluated right to left, and an unknown function is
    reported after its arguments: `foo + 1/0` and `foo(1/0)` are evaluation errors.
    """
    vals, stack = [], [t]
    while stack:
        x = stack.pop()
        if type(x) is tuple:
            key = x[0]
            n = key[1]
            args = vals[len(vals) - n:]
            del vals[len(vals) - n:]
            args.reverse()
            fn = FUNCS.get(key)
            if fn is None: raise type_error('evaluable', f'{key[0]}/{n}')
            try: r = fn(*args)
            except OverflowError: raise eval_error('float_overflow')  # an int too big for a float meets a float
            if type(r) is float and key in _CHECKED:  # SWI-Prolog's float_overflow=error, float_undefined=error
                if r != r: raise eval_error('undefined')
                if r in (math.inf, -math.inf): raise eval_error('float_overflow')
            vals.append(r)
            continue
        x = deref(x)
        tx = type(x)
        if tx is int or tx is float: vals.append(x)
        elif tx is Var: raise inst_error('arithmetic expression is not sufficiently instantiated')
        elif tx is Struct:
            stack.append(((x.name, len(x.args)),))
            stack.extend(x.args)
        elif tx is Atom:
            if x.name == '[]' : raise type_error('evaluable', '[]/0')
            raise type_error('evaluable', f'{x.name}/0')
        elif tx is String:  # "a" evaluates to its code, as in SWI-Prolog
            if len(x) != 1: raise type_error('character', x)
            vals.append(ord(x))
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
    'atomic': lambda t: type(t) in (Atom, String, int, float), 'compound': lambda t: type(t) is Struct,
    'is_list': _proper_list, 'ground': is_ground, 'string': lambda t: type(t) is String,
    'callable': lambda t: type(t) in (Atom, Struct),
}
for _n, _f in _TYPES.items():
    DET[(_n, 1)] = (lambda f: lambda m, a: f(deref(a[0])))(_f)


# ---------- Atoms and text ----------

def text_of(t, what='atomic'):
    t = deref(t)
    if type(t) is String: return str(t)
    if type(t) is Atom: return '' if t is NIL else t.name  # `[]` is empty text, as in SWI-Prolog 7
    if type(t) is int: return int_str(t)
    if type(t) is float: return fmt_float(t)
    if type(t) is Var: raise inst_error()
    raise type_error(what, t)


def parse_number(s, leading_layout=False):
    """The number that text `s` denotes (optional sign, Prolog syntax), or `None`.

    As in SWI-Prolog, `number_codes/2` allows leading layout (`leading_layout`) and
    `atom_number/2` none; neither allows trailing layout.
    """
    from .reader import tokenize
    if leading_layout: s = s.lstrip()
    if not s or s != s.strip(): return None
    neg = s.startswith('-')
    if neg or s.startswith('+'): s = s[1:]
    try: toks = tokenize(s)
    except PlogicError: return None
    if len(toks) != 2 or toks[0].kind != 'num' or toks[0].layout: return None
    return -toks[0].val if neg else toks[0].val


def _code_char(x):
    "The character for code `x`, or a `type_error(character_code, x)` as SWI-Prolog raises."
    if type(x) is int and 0 <= x <= 0x10FFFF: return chr(x)
    raise type_error('character_code', x)


def _text_list(t, kind=None):
    """Text from a list of codes or of one-char atoms (SWI accepts either, whatever `kind`); None if partial.

    A list that mixes codes and chars, or holds anything else, is a `type_error(character_code, X)`.
    A string stands for its text, as SWI-Prolog takes `"ab"` wherever it takes a code list.
    """
    if type(deref(t)) is String: return str(deref(t))
    items, tail = list_items(t)
    if type(tail) is Var: return None
    if tail is not NIL: raise type_error('list', t)
    out, mode = [], None
    for x in items:
        x = deref(x)
        if type(x) is Var: return None
        m = 'chars' if type(x) is Atom and len(x.name) == 1 else 'codes' if type(x) is int else None
        if m is None or (mode and m != mode): raise type_error('character_code', x)
        mode = m
        out.append(x.name if m == 'chars' else _code_char(x))
    return ''.join(out)


def text_in(t):
    "Text of an atom, number, or code or char list (SWI's text input); errors as SWI-Prolog raises them."
    t = deref(t)
    if type(t) is Var: raise inst_error()
    if type(t) is Struct and t.name == '.' and len(t.args) == 2:
        s = _text_list(t)
        if s is None: raise inst_error()
        return s
    return text_of(t)


def _atom_to_list(kind):
    def f(m, a):
        t = deref(a[0])
        if type(t) is not Var:
            s = text_of(t)
            if type(deref(a[1])) is String: return s == deref(a[1])  # SWI compares the texts: atom_codes(abc, "abc")
            tail = list_items(a[1])[1]
            if type(tail) is not Var and tail is not NIL: raise type_error('list', deref(a[1]))
            return m.unify(a[1], mklist([Atom(c) for c in s] if kind == 'chars' else [ord(c) for c in s]))
        s = _text_list(a[1], kind)
        if s is None: raise inst_error()
        return m.unify(t, Atom(s))
    return f


DET[('atom_chars', 2)] = _atom_to_list('chars')
DET[('atom_codes', 2)] = _atom_to_list('codes')


@det('atom_length', 2)
def _atom_length(m, a):
    s = text_in(a[0])
    n = deref(a[1])
    if type(n) not in (Var, int): raise type_error('integer', n)
    return m.unify(n, len(s))


@det('atom_number', 2)
def _atom_number(m, a):
    t, n = deref(a[0]), deref(a[1])
    if type(t) not in (Atom, String) and type(n) in (int, float): return m.unify(t, Atom(text_of(n)))  # atom_number(12, 12) fails, as SWI
    if type(t) is Var:
        if type(n) is Var: raise inst_error()
        raise type_error('number', n)
    if type(t) not in (Atom, String): raise type_error('atom', t)
    v = parse_number(text_of(t))
    return v is not None and m.unify(a[1], v)


@det('number_codes', 2)
def _number_codes(m, a):
    t = deref(a[0])
    if type(t) is not Var:
        if type(t) not in (int, float): raise type_error('number', t)
        return m.unify(a[1], mklist([ord(c) for c in text_of(t)]))
    s = _text_list(a[1], 'codes')
    if s is None: raise inst_error()
    v = parse_number(s, leading_layout=True)
    if v is None: raise PlogicError('syntax_error', f'illegal number `{s}`', Struct('syntax_error', (Atom('illegal_number'),)))
    return m.unify(t, v)


@det('char_code', 2)
def _char_code(m, a):
    c = deref(a[0])
    n = deref(a[1])
    if type(n) is not Var and type(n) is not int: raise type_error('integer', n)
    if type(n) is int: _code_char(n)
    if type(c) is Atom:
        if len(c.name) != 1: raise type_error('character', c)
        return m.unify(n, ord(c.name))
    if type(c) is not Var: raise type_error('character', c)
    if type(n) is Var: raise inst_error()
    return m.unify(c, Atom(_code_char(n)))


@nondet('atom_concat', 3)
def _atom_concat(m, a, state):
    "All modes: with only the third argument bound it enumerates the splits, shortest prefix first."
    if state is None:
        x, y, z = deref(a[0]), deref(a[1]), deref(a[2])
        for t in (x, y, z):
            if type(t) is Struct: raise type_error('atomic', t)
        if type(z) is Var or type(x) is not Var or type(y) is not Var: return _atom_concat_det(m, x, y, z), None
        state = (text_of(z), 0)
    s, i = state
    while i <= len(s):  # a split can fail to unify, e.g. atom_concat(X, X, abab)
        mark = len(m.trail)
        if m.unify(a[0], Atom(s[:i])) and m.unify(a[1], Atom(s[i:])):
            return True, ((s, i + 1) if i < len(s) else None)
        m.trail.undo(mark)
        i += 1
    return False, None


def _atom_concat_det(m, x, y, z):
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
        if x < 0: raise domain_error('not_less_than_zero', x)
        return m.unify(y, x + 1)
    if type(y) is Var: raise inst_error()
    if y < 0: raise domain_error('not_less_than_zero', y)
    return y > 0 and m.unify(x, y - 1)


@nondet('length', 2)
def _length(m, a, state):
    if state is None:
        items, tail = list_items(a[0])
        n = _int_or_var(a[1])
        if tail is NIL: return m.unify(n, len(items)), None
        if type(tail) is not Var: raise type_error('list', deref(a[0]))  # length(a, N), length("ab", N), as SWI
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


@det('keysort', 2)
def _keysort(m, a):
    "Sort `K-V` pairs by key, stably (pairs with equal keys keep their order)."
    items = [deref(x) for x in _sortable(a[0])]
    for x in items:
        if type(x) is Var: raise inst_error()
        if not (type(x) is Struct and x.name == '-' and len(x.args) == 2): raise type_error('pair', x)
    return m.unify(a[1], mklist(sorted(items, key=lambda x: sort_key(x.args[0]))))


_ORDERS = {'@<': (False, True), '@=<': (False, False), '@>': (True, True), '@>=': (True, False)}  # descending, drop duplicates


@det('sort', 4)
def _sort4(m, a):
    "sort(+Key, +Order, +List, -Sorted): stable; Key 0 sorts on whole elements, N on their Nth argument; `@<` and `@>` drop duplicate keys."
    k, o = deref(a[0]), deref(a[1])  # checked in SWI-Prolog's order: Key, Order, then List
    if type(k) is Var: raise inst_error()
    if type(k) not in (int, Atom): raise type_error('sort_key' if type(k) is float else 'integer', k)
    if type(k) is int and k < 0: raise domain_error('not_less_than_one', k)  # SWI's wording, though 0 is allowed
    if type(o) is Var: raise inst_error()
    if type(o) is not Atom: raise type_error('atom', o)
    if o.name not in _ORDERS: raise domain_error('order', o)
    desc, dedup = _ORDERS[o.name]
    items = [deref(x) for x in _sortable(a[2])]
    if type(k) is Atom:  # a dict key in SWI-Prolog; plogic has no dicts
        if items: raise inst_error() if type(items[0]) is Var else type_error('dict', items[0])
        return m.unify(a[3], NIL)
    def key(x):
        if k == 0: return x
        if type(x) is Var: raise inst_error()
        if type(x) is not Struct: raise type_error('compound', x)
        if k > len(x.args): raise _no_arg(k, x)
        return x.args[k - 1]
    keyed = [(key(x), x) for x in items]
    keyed.sort(key=lambda p: sort_key(p[0]), reverse=desc)  # stable either way
    out = []
    for kx, x in keyed:
        if not (dedup and out and compare(out[-1][0], kx) == 0): out.append((kx, x))
    return m.unify(a[3], mklist([x for _, x in out]))


def _no_arg(k, x):
    from .writer import fmt
    return PlogicError('existence_error', f'`{fmt(x)}` has no argument {k}', Struct('existence_error', (Atom('argument'), k, x)))


# ---------- terms ----------

MAX_ARITY = 1 << 24  # a bigger functor/3 arity is a resource_error, not an out-of-memory crash


def _name(t):
    "The name of compound `t`; a list cell is `'[|]'`, as in SWI-Prolog 7."
    return '[|]' if t.name == '.' and len(t.args) == 2 else t.name


def _build(name, args):
    "The compound `name(args...)`; `'[|]'(H, T)` is a list cell."
    return Struct('.' if name == '[|]' and len(args) == 2 else name, tuple(args))


@det('functor', 3)
def _functor(m, a):
    t = deref(a[0])
    if type(t) is Struct: return m.unify(a[1], Atom(_name(t))) and m.unify(a[2], len(t.args))
    if type(t) is not Var: return m.unify(a[1], t) and m.unify(a[2], 0)
    name, n = deref(a[1]), deref(a[2])  # checked in SWI-Prolog's order
    if type(name) is Struct: raise type_error('atomic', name)
    if type(name) is Var or type(n) is Var: raise inst_error()
    if type(n) is not int: raise type_error('integer', n)
    if n < 0: raise domain_error('not_less_than_zero', n)
    if n == 0: return m.unify(t, name)
    if type(name) is not Atom: raise type_error('atom', name)
    if n > MAX_ARITY: raise PlogicError('resource_error', f'functor/3: arity {n} is too big')
    return m.unify(t, _build(name.name, [Var() for _ in range(n)]))


@nondet('arg', 3)
def _arg(m, a, state):
    "arg(?N, +Term, ?Arg): the Nth argument, or each argument in turn when N is unbound."
    if state is None:
        n, t = deref(a[0]), deref(a[1])
        if type(t) is Var: raise inst_error()
        if type(n) not in (Var, int): raise type_error('integer', n)
        if type(t) is not Struct: raise type_error('compound', t)
        if type(n) is int:
            if n < 0: raise domain_error('not_less_than_zero', n)
            return 1 <= n <= len(t.args) and m.unify(a[2], t.args[n - 1]), None
        state = (t, 1)
    t, i = state
    while i <= len(t.args):
        mark = len(m.trail)
        if m.unify(a[0], i) and m.unify(a[2], t.args[i - 1]): return True, ((t, i + 1) if i < len(t.args) else None)
        m.trail.undo(mark)
        i += 1
    return False, None


@det('=..', 2)
def _univ(m, a):
    t = deref(a[0])
    if type(t) is Struct: return m.unify(a[1], mklist([Atom(_name(t)), *t.args]))
    if type(t) is not Var: return m.unify(a[1], mklist([t]))
    items, tail = list_items(a[1])
    if type(tail) is Var: raise inst_error()
    if tail is not NIL: raise type_error('list', deref(a[1]))
    if not items: raise domain_error('non_empty_list', NIL)
    h = deref(items[0])
    if type(h) is Var: raise inst_error()
    if len(items) == 1:
        if type(h) is Struct: raise type_error('atomic', h)
        return m.unify(t, h)
    if type(h) is not Atom: raise type_error('atom', h)
    return m.unify(t, _build(h.name, items[1:]))


DET[('copy_term', 2)] = lambda m, a: m.unify(a[1], copy_term(a[0]))
DET[('term_variables', 2)] = lambda m, a: m.unify(a[1], mklist(term_vars(a[0])))
