"""Canonical output, matching SWI-Prolog `writeq` for the forms the tests use.

>>> from .reader import read_term
>>> [fmt(read_term(s)) for s in ['1+2*3', '(1+2)*3', 'a-(b-c)', "f('Hello World', [a|T])", '1 - -1', 'X is 2 mod 3']]
['1+2*3', '(1+2)*3', 'a-(b-c)', "f('Hello World',[a|_])", '1- -1', '_ is 2 mod 3']

Unbound variables print as `_`.
"""
import math
from decimal import Decimal
from .terms import Atom, String, Var, Struct, deref, int_str
from .reader import OPS_INFIX, OPS_PREFIX, SYMBOL_CHARS, is_solo

__all__ = ['fmt', 'fmt_atom', 'fmt_float', 'fmt_string']

SOLO = {'[]', '!', ';', '{}'}
_ESC = {'\\': '\\\\', "'": "\\'", '\n': '\\n', '\t': '\\t', '\r': '\\r', '\0': '\\0\\', '\a': '\\a',
        '\b': '\\b', '\f': '\\f', '\v': '\\v'}


def _plain(name):
    if not name: return False
    if name[0].islower() and name[0].isalpha():
        return all(c.isalnum() or c == '_' for c in name)
    if name in SOLO or len(name) == 1 and is_solo(name): return True
    return all(c in SYMBOL_CHARS for c in name) and not name.startswith('/*') and name != '.'


_SESC = {**_ESC, "'": "'", '"': '\\"'}  # in a string, `"` is escaped and `'` is not


def _esc(c, table=_ESC):
    "Escape for one char in a quoted atom, as SWI-Prolog writes it: `\\n`, `\\0\\`, `\\x1B\\` (other controls)."
    e = table.get(c)
    if e is not None: return e
    o = ord(c)
    if o < 32 or 127 <= o < 160: return f'\\x{o:X}\\'
    return c


def fmt_atom(name, quoted=True):
    if not quoted or _plain(name): return name
    return "'" + ''.join(map(_esc, name)) + "'"


def fmt_string(s, quoted=True):
    "A string's text: as written (`write`), or in double quotes with escapes (`writeq`)."
    if not quoted: return str(s)
    return '"' + ''.join(_esc(c, _SESC) for c in s) + '"'


def fmt_float(x):
    """SWI-Prolog's float text: shortest round-trip digits, in fixed notation unless the
    decimal exponent is below -4 or more than three zeros would follow the digits.

    >>> [fmt_float(x) for x in (1000.0, 1e4, 0.0001, 1.2345e-5, 123456789012345680.0, -0.0)]
    ['1000.0', '1.0e+04', '0.0001', '1.2345e-05', '123456789012345680.0', '-0.0']
    """
    if x != x: return '1.5NaN'
    if x in (float('inf'), float('-inf')): return '1.0Inf' if x > 0 else '-1.0Inf'
    sign = '-' if math.copysign(1.0, x) < 0 else ''
    if x == 0: return sign + '0.0'
    d = Decimal(repr(abs(x))).as_tuple()
    digits = ''.join(map(str, d.digits)).rstrip('0')
    nd = len(digits)
    decpt = len(d.digits) + d.exponent
    if decpt < -3 or decpt - nd > 3:
        e = decpt - 1
        return f"{sign}{digits[0]}.{digits[1:] or '0'}e{'+' if e >= 0 else '-'}{abs(e):02d}"
    if decpt <= 0: return f'{sign}0.{"0" * -decpt}{digits}'
    if decpt >= nd: return f'{sign}{digits}{"0" * (decpt - nd)}.0'
    return f'{sign}{digits[:decpt]}.{digits[decpt:]}'


def _is_op_atom(t): return type(t) is Atom and (t.name in OPS_INFIX or t.name in OPS_PREFIX or t.name == '.')  # SWI writes `a=('.')`


class _W:
    def __init__(self, quoted, varnames=False): self.quoted, self.varnames, self.out = quoted, varnames, []

    def emit(self, s):
        out = self.out
        # keep tokens apart that would otherwise read back as one token
        if out and s:
            prev = out[-1][-1:]
            if (prev in SYMBOL_CHARS and s[0] in SYMBOL_CHARS) or \
               ((prev.isalnum() or prev == '_') and (s[0].isalnum() or s[0] == '_')) or \
               (prev == ',' and s == '|'):
                out.append(' ')
        out.append(s)

    def atom(self, t):
        self.emit(fmt_atom(t.name, self.quoted))

    def write(self, t, maxp=1200, oparg=False):
        t = deref(t)
        tt = type(t)
        if tt is Var: return self.emit(t.name if self.varnames and t.name else '_')
        if tt is int: return self.emit(int_str(t))
        if tt is float: return self.emit(fmt_float(t))
        if tt is String: return self.emit(fmt_string(t, self.quoted))
        if tt is Atom:
            if oparg and _is_op_atom(t): return self.paren(lambda: self.atom(t))
            return self.atom(t)
        if tt is not Struct: return self.emit(repr(t))
        name, args = t.name, t.args
        if name == '.' and len(args) == 2: return self.lst(t)
        if name == '$VAR' and len(args) == 1:  # numbervars, as SWI's write, print and writeq: '$VAR'(1) is B, '$VAR'(27) B1
            x = deref(args[0])
            if type(x) is int and x >= 0: return self.emit(chr(65 + x % 26) + (str(x // 26) if x >= 26 else ''))
            if type(x) is Atom: return self.emit(x.name)
        if name == '{}' and len(args) == 1:
            self.emit('{'); self.write(args[0], 1200); self.emit('}')
            return
        if len(args) == 2 and name in OPS_INFIX:
            p, typ = OPS_INFIX[name]
            lp = p - 1 if typ[0] == 'x' else p
            rp = p - 1 if typ[2] == 'x' else p
            def body():
                self.operand(args[0], lp)
                if name == ',': self.emit(',')
                else:
                    # SWI spaces an operator only where tokens would merge (`[a|b]is c`); an alphanumeric one that
                    # needed a space before gets one after too (`0 is (->)`, but `(;)rem(*)`)
                    n0 = len(self.out)
                    self.emit(fmt_atom(name, self.quoted))
                    if name[0].isalpha() and len(self.out) - n0 == 2: self.out.append(' ')
                self.operand(args[1], rp, after_op=True)
            return self.paren(body) if p > maxp else body()
        if len(args) == 1 and name in OPS_PREFIX and not (name == '-' and type(deref(args[0])) in (int, float)):
            p, typ = OPS_PREFIX[name]
            ap = p - 1 if typ == 'fx' else p
            def body():
                self.emit(fmt_atom(name, self.quoted))
                at = len(self.out)
                self.operand(args[0], ap, after_op=True)
                if name[0].isalpha() and self.out[at][:1] in SYMBOL_CHARS:  # `dynamic -a`, not `dynamic-a` (reads as infix -)
                    self.out.insert(at, ' ')
                if self.out[at] in ('(', '{'): self.out.insert(at, ' ')  # `- (1+2)`, `:- {a}`, as SWI
                elif self.out[at] == ' ' and at + 1 < len(self.out) and self.out[at + 1] in ('(', '{'): pass
            return self.paren(body) if p > maxp else body()
        if len(args) == 1 and name == '-':  # -(1) must not read back as the number -1 (`+1` is +(1), as SWI writes it)
            self.emit(name); self.out.append(' '); self.write(args[0], 200)
            return
        self.atom(Atom(name))
        self.out.append('(')
        for i, a in enumerate(args):
            if i: self.out.append(',')
            self.write(a, 999)
        self.out.append(')')

    def operand(self, t, maxp, after_op=False):
        t = deref(t)
        if after_op and type(t) in (int, float) and (t < 0 or type(t) is float and math.copysign(1.0, t) < 0):
            self.emit(int_str(t) if type(t) is int else fmt_float(t))  # `a- -1`, but `a,-1` and `a xor-1`, as SWI
            return
        self.write(t, maxp, oparg=True)

    def paren(self, body):
        self.out.append('(')
        body()
        self.out.append(')')

    def lst(self, t):
        self.out.append('[')
        first = True
        while True:
            if not first: self.out.append(',')
            first = False
            self.write(t.args[0], 999)
            t = deref(t.args[1])
            if type(t) is Struct and t.name == '.' and len(t.args) == 2: continue
            if not (type(t) is Atom and t.name == '[]'):
                self.out.append('|')
                self.write(t, 999)
            break
        self.out.append(']')


def fmt(t, quoted=True, varnames=False):
    "Canonical text of `t` (`writeq` style; plain `write` when `quoted=False`). `varnames` prints source variable names instead of `_`."
    w = _W(quoted, varnames)
    w.write(t)
    return ''.join(w.out)
