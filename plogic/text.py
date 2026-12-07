"""Text predicates for parsing and building text: `split_string/4`, `format/3`, `atomic_list_concat/2,3`,
`sub_atom/5`, and the SWI-Prolog string predicates.

plogic has no string type: `"abc"` reads as a code list, and the predicates that make strings
in SWI-Prolog (`split_string/4`, `atom_string/2`, `format(string(S), ...)`) make code lists.
Text arguments may be atoms, numbers, code lists or char lists.
"""
from decimal import Decimal
from .terms import Atom, Var, Struct, NIL, mklist, list_items, deref, int_str
from .errors import PlogicError
from .builtins import det, nondet, inst_error, type_error, domain_error, eval_arith, text_of, _text_list, parse_number, _code_char
from .writer import fmt, fmt_float

__all__ = ['format_text', 'split_text']


def _text(t, what='text'):
    "Text of an atom, number, or code or char list; `type_error(what)` for anything else."
    t = deref(t)
    if type(t) is Var: raise inst_error()
    if t is NIL: return ''
    if type(t) is Struct and t.name == '.' and len(t.args) == 2:
        try: s = _text_list(t)
        except PlogicError: raise type_error(what, t)
        if s is None: raise inst_error()
        return s
    if type(t) is Struct: raise type_error(what, t)
    return text_of(t, what)


def codes(s, tail=NIL): return mklist([ord(c) for c in s], tail)


# ---------- split_string/4 ----------

def split_text(s, sep, pad):
    """Split `s` at any char in `sep`, then strip chars in `pad` from both ends of each field, as SWI-Prolog does.

    After a separator that is also a pad char, the pad chars that follow are skipped too, separators
    included, so a run of such separators acts as one. After any other separator, pad is stripped
    only within the next field.

    >>> split_text('/home//jan///nice/path', '/', '/'), split_text('y /2', '/ ', '/'), split_text('  hi ', '', ' ')
    (['home', 'jan', 'nice', 'path'], ['y', '', '2'], ['hi'])
    """
    start, end = 0, len(s)
    while start < end and s[start] in pad: start += 1
    while end > start and s[end - 1] in pad: end -= 1
    out = []
    while True:
        el = start
        while el < end and s[el] not in sep: el += 1
        a, b = start, el
        while a < b and s[a] in pad: a += 1
        while b > a and s[b - 1] in pad: b -= 1
        out.append(s[a:b])
        if el >= end: return out
        start = el + 1
        if s[el] in pad:
            while start < end and s[start] in pad: start += 1


@det('split_string', 4)
def _split_string(m, a):
    s, sep, pad = _text(a[0], 'string'), _text(a[1], 'string'), _text(a[2], 'string')
    return m.unify(a[3], mklist([codes(x) for x in split_text(s, sep, pad)]))


# ---------- strings as code lists ----------

@det('atom_string', 2)
def _atom_string(m, a):
    t = deref(a[0])
    if type(t) is not Var: return m.unify(a[1], codes(_text(t, 'atomic')))
    return m.unify(t, Atom(_text(a[1], 'string')))


@det('number_string', 2)
def _number_string(m, a):
    s = deref(a[1])
    if type(s) is Var:
        n = deref(a[0])
        if type(n) is Var: raise inst_error()
        if type(n) not in (int, float): raise type_error('number', n)
        return m.unify(s, codes(text_of(n)))
    v = parse_number(_text(s, 'string'))  # as SWI-Prolog: no layout, and text that is not a number fails
    return v is not None and m.unify(a[0], v)


@det('string_codes', 2)
def _string_codes(m, a):
    t = deref(a[0])
    if type(t) is not Var: return m.unify(a[1], codes(_text(t, 'string')))
    return m.unify(t, codes(_text(a[1], 'list')))


@det('string_chars', 2)
def _string_chars(m, a):
    t = deref(a[0])
    if type(t) is not Var: return m.unify(a[1], mklist([Atom(c) for c in _text(t, 'string')]))
    return m.unify(t, codes(_text(a[1], 'list')))


@det('string_length', 2)
def _string_length(m, a):
    n = deref(a[1])
    if type(n) not in (Var, int): raise type_error('integer', n)
    return m.unify(n, len(_text(a[0], 'string')))


# ---------- atomic_list_concat/2,3 ----------

def _atomic_items(lst):
    "The texts of a proper list of atomic terms, or None if the list or an element is unbound."
    items, tail = list_items(lst)
    if type(deref(tail)) is Var: return None
    if deref(tail) is not NIL: raise type_error('list', lst)
    out = []
    for x in items:
        x = deref(x)
        if type(x) is Var: return None
        if type(x) not in (Atom, int, float): raise type_error('atomic', x)
        out.append(text_of(x))
    return out


@det('atomic_list_concat', 2)
def _alc2(m, a):
    parts = _atomic_items(a[0])
    if parts is None: raise inst_error()
    return m.unify(a[1], Atom(''.join(parts)))


@det('atomic_list_concat', 3)
def _alc3(m, a):
    "Join with a separator, or (list unbound, atom and a non-empty separator given) split, as SWI-Prolog does."
    sep = deref(a[1])
    if type(sep) is Var: raise inst_error()
    if type(sep) not in (Atom, int, float): raise type_error('atomic', sep)
    sep = text_of(sep)
    parts = _atomic_items(a[0])
    if parts is not None: return m.unify(a[2], Atom(sep.join(parts)))
    if not sep: raise domain_error('non_empty_atom', Atom(sep))
    whole = deref(a[2])
    if type(whole) is Var: raise inst_error()
    return m.unify(a[0], mklist([Atom(p) for p in text_of(whole).split(sep)]))


# ---------- sub_atom/5 ----------

def _int_arg(t):
    t = deref(t)
    if type(t) is Var: return None
    if type(t) is not int: raise type_error('integer', t)
    return t


@nondet('sub_atom', 5)
def _sub_atom(m, a, state):
    "sub_atom(+Atom, ?Before, ?Length, ?After, ?Sub): solutions by increasing Before, then increasing Length."
    if state is None:
        t = deref(a[0])
        if type(t) is Var: raise inst_error()
        if type(t) is not Atom: raise type_error('atom', t)
        s = t.name
        n = len(s)
        B, L, A = _int_arg(a[1]), _int_arg(a[2]), _int_arg(a[3])
        sub = deref(a[4])
        if type(sub) not in (Var, Atom): raise type_error('atom', sub)
        if type(sub) is Atom:  # only where Sub occurs
            k = len(sub.name)
            cands = [(b, k) for b in range(n - k + 1) if s.startswith(sub.name, b)]
        else:
            if B is not None and L is not None: cands = [(B, L)]
            elif B is not None and A is not None: cands = [(B, n - B - A)]
            elif L is not None and A is not None: cands = [(n - L - A, L)]
            elif B is not None: cands = [(B, l) for l in range(n - B + 1)] if 0 <= B <= n else []
            elif L is not None: cands = [(b, L) for b in range(n - L + 1)] if 0 <= L <= n else []
            elif A is not None: cands = [(b, n - A - b) for b in range(n - A + 1)] if 0 <= A <= n else []
            else: cands = [(b, l) for b in range(n + 1) for l in range(n - b + 1)]
        state = (s, cands, 0)
    s, cands, i = state
    n = len(s)
    while i < len(cands):
        b, l = cands[i]
        i += 1
        if b < 0 or l < 0 or b + l > n: continue
        mark = len(m.trail)
        if m.unify(a[1], b) and m.unify(a[2], l) and m.unify(a[3], n - b - l) and m.unify(a[4], Atom(s[b:b + l])):
            return True, ((s, cands, i) if i < len(cands) else None)
        m.trail.undo(mark)
    return False, None


# ---------- format/3 ----------

def _ferr(msg): return PlogicError('format', f'format/3: {msg}', Struct('format', (Atom(msg),)))


def _argtype(d, x):
    return PlogicError('format_argument_type', f'format/3: ~{d} cannot print `{fmt(x)}`', Struct('format_argument_type', (Atom(d), x)))


def _group(digits):
    "1234567 -> 1,234,567"
    out = []
    while len(digits) > 3: out.append(digits[-3:]); digits = digits[:-3]
    return ','.join([digits] + out[::-1])


def _fixed(x, n):
    "`x` with `n` digits after the point, rounding the exact value half to even, as C's printf does."
    if type(x) is int: return int_str(x) + ('.' + '0' * n if n else '')
    if x != x or x in (float('inf'), float('-inf')): return 'nan' if x != x else ('inf' if x > 0 else '-inf')
    return f'{Decimal(x):.{n}f}'


def format_text(f, args):
    """The text `format/3` produces for format text `f` and the list of argument terms `args`.

    >>> format_text('~a~t~8|~2f|~3d|~D', [Atom('pi'), 3.14159, 5, 1234567])
    'pi      3.14|0.005|1,234,567'
    """
    out = ''
    fills, stop = [], 0  # fill points [(position, char)] since the last column stop; that stop's column
    seg = shift = 0  # position in `out` of the last column stop; how far overflowing columns pushed later ones
    args = list(args)
    i, n = 0, len(f)

    def take():
        if not args: raise _ferr('not enough arguments')
        return args.pop(0)

    def column(target, absolute):
        "A column stop at `target`. As in SWI-Prolog, a column the text overflows pushes later `~N|` columns right."
        nonlocal out, fills, stop, seg, shift
        line = out.rfind('\n') + 1
        if out.find('\n', seg) >= 0: stop = shift = 0
        cur = len(out) - line
        if absolute: target += shift
        if cur > target: shift += cur - target
        if target > cur:
            pad = target - cur
            pts = fills or [(len(out), ' ')]
            base, rem = divmod(pad, len(pts))
            for k in range(len(pts) - 1, -1, -1):  # the remainder goes to the last fill points, as in SWI
                pos, ch = pts[k]
                w = base + (1 if k >= len(pts) - rem else 0)
                out = out[:pos] + ch * w + out[pos:]
        stop = max(target, cur)
        fills, seg = [], len(out)

    while i < n:
        c = f[i]
        if c != '~':
            out += c; i += 1; continue
        i += 1
        if i >= n: raise _ferr('truncated format specification')
        arg = None
        if f[i] == '*':
            v = eval_arith(take())
            if type(v) is not int or v < 0: raise _ferr('no or negative integer for `*\' argument')
            arg = v; i += 1
        elif f[i] == '`':
            if i + 1 >= n: raise _ferr('truncated format specification')
            arg = ord(f[i + 1]); i += 2
        else:
            j = i
            while j < n and f[j].isdigit(): j += 1
            if j > i: arg = int(f[i:j]); i = j
        if i >= n: raise _ferr('truncated format specification')
        d = f[i]; i += 1
        if d == 'w': out += fmt(take(), quoted=False)
        elif d in 'pq': out += fmt(take())
        elif d == 'a':
            x = deref(take())
            if type(x) is not Atom: raise _argtype('a', x)
            out += x.name
        elif d in 'dD':
            x = eval_arith(take())
            if type(x) is not int: raise _argtype(d, x)
            sign, digits = ('-' if x < 0 else ''), int_str(abs(x))
            k = arg or 0
            if k:
                digits = digits.rjust(k + 1, '0')
                ip, fp = digits[:-k], digits[-k:]
                out += sign + (_group(ip) if d == 'D' else ip) + '.' + fp
            else: out += sign + (_group(digits) if d == 'D' else digits)
        elif d in 'efg':
            x = eval_arith(take())
            k = 6 if arg is None else arg
            if d == 'f': out += _fixed(x, k)
            else: out += ('%.*' + d) % (k, float(x))
        elif d == 'c':
            x = deref(take())
            if type(x) is not int or not 0 <= x <= 0x10FFFF: raise _argtype('c', x)
            out += chr(x) * (1 if arg is None else arg)
        elif d in 'rR':
            x = eval_arith(take())
            if type(x) is not int: raise _argtype(d, x)
            base = 8 if arg is None else arg
            if not 2 <= base <= 36: raise _ferr('radix must be between 2 and 36')
            v, ds = abs(x), ''
            while True:
                v, r = divmod(v, base)
                ds = '0123456789abcdefghijklmnopqrstuvwxyz'[r] + ds
                if not v: break
            out += ('-' if x < 0 else '') + (ds.upper() if d == 'R' else ds)
        elif d == 's':  # a code or char list, or an atom (SWI also takes a string)
            x = deref(take())
            if not (type(x) is Atom or type(x) is Struct and x.name == '.' and len(x.args) == 2): raise _argtype('s', x)
            try: out += _text(x)
            except PlogicError: raise _argtype('s', x)
        elif d == 'n': out += '\n' * (1 if arg is None else arg)
        elif d == '~': out += '~'
        elif d == 'i': take()
        elif d == 't': fills.append((len(out), chr(arg) if arg is not None else ' '))
        elif d == '|':
            if arg is None: column(len(out) - (out.rfind('\n') + 1), False)
            else: column(arg, True)
        elif d == '+': column(stop + (8 if arg is None else arg), False)
        else: raise PlogicError('existence_error', f'format/3: unknown directive `~{d}`',
                                Struct('existence_error', (Atom('format_character'), Atom(d))))
    if args: raise _ferr('too many arguments')
    return out


@det('format', 3)
def _format(m, a):
    "format(+Sink, +Format, +Args), Sink one of atom(A), string(S), codes(C), codes(C, Tail), chars(C), chars(C, Tail)."
    sink = deref(a[0])
    if type(sink) is Var: raise inst_error('format/3: the output sink is unbound')
    f = deref(a[1])
    if type(f) is Var: raise inst_error('format/3: the format is unbound')
    ftxt = _text(f, 'text')
    args = deref(a[2])
    items, tail = list_items(args)
    args = items if deref(tail) is NIL else [args]
    s = format_text(ftxt, args)
    k = (sink.name, len(sink.args)) if type(sink) is Struct else None
    if k == ('atom', 1): return m.unify(sink.args[0], Atom(s))
    if k in (('string', 1), ('codes', 1)): return m.unify(sink.args[0], codes(s))
    if k == ('codes', 2): return m.unify(sink.args[0], codes(s, sink.args[1]))
    if k == ('chars', 1): return m.unify(sink.args[0], mklist([Atom(c) for c in s]))
    if k == ('chars', 2): return m.unify(sink.args[0], mklist([Atom(c) for c in s], sink.args[1]))
    raise PlogicError('existence_error', f'format/3: `{fmt(sink)}` is not an output plogic supports; use atom(A), codes(C) or chars(C)',
                      Struct('existence_error', (Atom('stream'), sink)))
