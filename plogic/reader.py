"""Tokenizer and operator-precedence parser for standard Prolog syntax.

>>> from .writer import fmt
>>> fmt(read_term('X = f(a, [1, 2 | T]), \\\\+ g(-1)'))
'_=f(a,[1,2|_]),\\\\+g(-1)'
>>> [fmt(c.term) for c in read_program('p(a).\\nq(X) :- p(X).')]
['p(a)', 'q(_):-p(_)']

Errors are `PlogicError('syntax_error', ...)`, with `line` and `col` (1-based).
"""
import re
from .terms import Atom, String, Var, Struct, NIL, mklist, str_int, deref
from .errors import PlogicError

__all__ = ['OPS_INFIX', 'OPS_PREFIX', 'Clause', 'read_program', 'read_term', 'tokenize']

# priority, type (ISO table, plus SWI's `|` and `*->`)
OPS_INFIX = {
    ':-': (1200, 'xfx'), '-->': (1200, 'xfx'), ';': (1100, 'xfy'), '|': (1100, 'xfy'),
    '->': (1050, 'xfy'), '*->': (1050, 'xfy'), ',': (1000, 'xfy'),
    '=': (700, 'xfx'), '\\=': (700, 'xfx'), '==': (700, 'xfx'), '\\==': (700, 'xfx'),
    '@<': (700, 'xfx'), '@>': (700, 'xfx'), '@=<': (700, 'xfx'), '@>=': (700, 'xfx'),
    '=..': (700, 'xfx'), 'is': (700, 'xfx'), '=:=': (700, 'xfx'), '=\\=': (700, 'xfx'),
    '<': (700, 'xfx'), '>': (700, 'xfx'), '=<': (700, 'xfx'), '>=': (700, 'xfx'),
    ':': (600, 'xfy'), '+': (500, 'yfx'), '-': (500, 'yfx'), '/\\': (500, 'yfx'), '\\/': (500, 'yfx'),
    'xor': (400, 'yfx'), '*': (400, 'yfx'), '/': (400, 'yfx'), '//': (400, 'yfx'), 'rem': (400, 'yfx'),
    'mod': (400, 'yfx'), 'div': (400, 'yfx'), '<<': (400, 'yfx'), '>>': (400, 'yfx'),
    '**': (200, 'xfx'), '^': (200, 'xfy'),
}
OPS_PREFIX = {':-': (1200, 'fx'), '?-': (1200, 'fx'), '\\+': (900, 'fy'), '-': (200, 'fy'),
              '+': (200, 'fy'), '\\': (200, 'fy'),
              # declaration operators, as in SWI-Prolog
              'dynamic': (1150, 'fx'), 'discontiguous': (1150, 'fx'), 'initialization': (1150, 'fx'),
              'multifile': (1150, 'fx'), 'table': (1150, 'fx')}

SYMBOL_CHARS = set('#$&*+-./:<=>?@^~\\')


def is_solo(c):
    "A non-ASCII symbol or punctuation char (`☺`, `→`, `±`): as in SWI-Prolog, it is an atom on its own."
    import unicodedata
    return ord(c) > 127 and unicodedata.category(c)[0] in 'SP'
ALNUM = set('abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_')
DIGITS = set('0123456789')
ESCAPES = {'n': '\n', 't': '\t', 'r': '\r', 'a': '\a', 'b': '\b', 'f': '\f', 'v': '\v', '0': '\0',
           '\\': '\\', "'": "'", '"': '"', '`': '`', 'e': '\x1b', 's': ' '}


class Token:
    __slots__ = ('kind', 'val', 'line', 'col', 'layout', 'pos')
    def __init__(self, kind, val, line, col, layout, pos):
        self.kind, self.val, self.line, self.col, self.layout, self.pos = kind, val, line, col, layout, pos
    def __repr__(self): return f'Token({self.kind}, {self.val!r}, {self.line}:{self.col})'


def tokenize(src):
    """Split `src` into tokens. Kinds: `atom`, `qatom`, `var`, `num`, `str`, `punct`, `end`, `eof`.

    `layout` is True when whitespace or a comment precedes the token: `f(` is a
    functor call, `f (` is not.
    """
    toks, i, n, line, at, nl = [], 0, len(src), 1, 0, -1  # line of `at`, and the last newline before it; all advance with `i`
    def err(msg, at=None):
        p = i if at is None else at
        raise PlogicError('syntax_error', msg, line=src.count('\n', 0, p) + 1, col=p - src.rfind('\n', 0, p), pos=p)
    while True:
        layout = False
        while i < n:  # skip layout and comments
            c = src[i]
            if c in ' \t\r\n': i += 1; layout = True
            elif c == '%':
                j = src.find('\n', i)
                i = n if j < 0 else j
                layout = True
            elif c == '/' and src.startswith('/*', i):
                j = src.find('*/', i + 2)
                if j < 0: err('unterminated block comment')
                i = j + 2; layout = True
            else: break
        k = src.count('\n', at, i)  # only the text since the last token, so tokenizing stays linear
        if k: line, nl = line + k, src.rfind('\n', at, i)
        at, col = i, i - nl
        if i >= n:
            toks.append(Token('eof', None, line, col, layout, i))
            return toks
        start, c = i, src[i]
        def add(kind, val): toks.append(Token(kind, val, line, col, layout, start))
        if c in DIGITS:
            i, val = _number(src, i, err)
            add('num', val)
        elif c == '_' or c.isupper():
            while i < n and (src[i] in ALNUM or src[i].isalnum()): i += 1
            add('var', src[start:i])
        elif c.isalpha():
            while i < n and (src[i] in ALNUM or src[i].isalnum()): i += 1
            add('atom', src[start:i])
        elif c in "'\"`":
            i, val = _quoted(src, i, err)
            add('qatom' if c == "'" else 'str' if c == '"' else 'bq', val)
        elif c in '()[]{},|':
            i += 1
            if c == '|' and i < n and src[i] == '|': err('`||` is not supported')
            add('punct', c)
        elif c in '!;':
            i += 1
            add('atom', c)
        elif c in SYMBOL_CHARS:
            while i < n and src[i] in SYMBOL_CHARS: i += 1
            if src[start:i] == '.' and (i >= n or src[i] in ' \t\r\n%'):
                add('end', '.')
            else: add('atom', src[start:i])
        elif is_solo(c):
            i += 1
            add('atom', c)
        else: err(f'unexpected character {c!r}')


def _number(src, i, err):
    n, start = len(src), i
    if src[i] == '0' and i + 1 < n:
        c = src[i + 1]
        if c == "'":  # character code
            i += 2
            if i >= n: err('incomplete character code')
            if src[i] == '\\':
                if i + 1 < n and src[i + 1] in ESCAPES: return i + 2, ord(ESCAPES[src[i + 1]])
                err('unknown escape in character code')
            if src[i] == "'" and src.startswith("''", i): return i + 2, 39
            return i + 1, ord(src[i])
        base = {'x': 16, 'o': 8, 'b': 2}.get(c)
        if base:
            j = i + 2
            while j < n and (src[j].isalnum() or src[j] == '_'): j += 1
            try: return j, str_int(src[i + 2:j].replace('_', ''), base)
            except ValueError: err(f'bad number {src[i:j]!r}', i)
    def digits(j):
        while j < n and (src[j] in DIGITS or (src[j] == '_' and j + 1 < n and src[j + 1] in DIGITS)): j += 1
        return j
    i = digits(i)
    is_float = False
    if i + 1 < n and src[i] == '.' and src[i + 1] in DIGITS:
        i = digits(i + 1); is_float = True
    if i < n and src[i] in 'eE':
        j = i + 1
        if j < n and src[j] in '+-': j += 1
        if j < n and src[j] in DIGITS: i = digits(j); is_float = True
    text = src[start:i].replace('_', '')
    if is_float and src.startswith('Inf', i): return i + 3, float('inf')  # SWI's special floats: 1.0Inf, 1.5NaN
    if is_float and src.startswith('NaN', i): return i + 3, float('nan')
    return i, float(text) if is_float else str_int(text)


def _quoted(src, i, err):
    q, n, start = src[i], len(src), i
    i += 1
    out = []
    while True:
        if i >= n: err('unterminated quoted text', start)
        c = src[i]
        if c == q:
            if i + 1 < n and src[i + 1] == q: out.append(q); i += 2; continue
            return i + 1, ''.join(out)
        if c == '\\':
            if i + 1 >= n: err('unterminated quoted text', start)
            e = src[i + 1]
            if e == '\n': i += 2; continue
            if e == 'x' or e in '01234567':  # \x41\ or \101\: digits up to a closing backslash
                frm, base = (i + 2, 16) if e == 'x' else (i + 1, 8)
                j = src.find('\\', frm)
                ds = src[frm:j] if j >= 0 else ''
                ok = ds and all(c in '0123456789abcdefABCDEF'[:base + (6 if base == 16 else 0)] for c in ds)
                try:
                    if not ok: raise ValueError
                    out.append(chr(int(ds, base))); i = j + 1; continue
                except (ValueError, OverflowError): err('bad \\x escape' if e == 'x' else 'bad octal escape', i)
            if e not in ESCAPES: err(f'unknown escape \\{e}', i)
            out.append(ESCAPES[e]); i += 2; continue
        if c == '\n' and q == "'": err('quoted atom is not closed on this line (close it with `\'`, or write `\\n` for a newline)', start)
        out.append(c); i += 1


class Clause:
    "A clause as read: the term, its variable names, its 1-based line and its source text."
    __slots__ = ('term', 'varnames', 'line', 'text')
    def __init__(self, term, varnames, line, text): self.term, self.varnames, self.line, self.text = term, varnames, line, text


TERM_END = {')', ',', '|', ']', '}'}


DOUBLE_QUOTES = ('string', 'codes', 'chars', 'atom')


class Parser:
    "`double_quotes` says what `\"abc\"` reads as: a string (SWI-Prolog 7's default), codes, chars or an atom."
    def __init__(self, src, toks, double_quotes='string'):
        self.src, self.toks, self.i = src, toks, 0
        self.varmap = {}
        self.double_quotes = double_quotes

    def peek(self): return self.toks[self.i]
    def next(self):
        t = self.toks[self.i]; self.i += 1
        return t

    def err(self, msg, tok=None):
        t = tok or self.peek()
        near = 'the end of the input' if t.kind == 'eof' else 'the end of the clause' if t.kind == 'end' else f'`{_tok_text(self.src, t)}`'
        raise PlogicError('syntax_error', msg, line=t.line, col=t.col, pos=t.pos, near=near)

    def expect(self, val):
        t = self.peek()
        if t.kind != 'punct' or t.val != val: self.err(f'expected `{val}`')
        self.i += 1

    def var(self, name):
        if name == '_': return Var('_')
        v = self.varmap.get(name)
        if v is None: v = self.varmap[name] = Var(name)
        return v

    def starts_term(self, t):
        if t.kind in ('end', 'eof'): return False
        if t.kind == 'punct': return t.val in '([{'
        if t.kind == 'atom' and t.val in OPS_INFIX and t.val not in OPS_PREFIX:
            nt = self.toks[self.i + 1]  # an infix op is an operand only if a term can't follow
            return nt.kind == 'punct' and nt.val == '(' and not nt.layout
        return True

    def parse(self, maxp, arg=False):
        "Parse a term of priority <= maxp. In an argument (`arg`), any operator but `,` and `|` is allowed, as in SWI."
        left, lp = self.primary(maxp)
        while True:
            t = self.peek()
            if t.kind == 'atom' and t.val in OPS_INFIX: name = t.val
            elif t.kind == 'punct' and t.val in (',', '|') and not arg: name = t.val
            else: break
            p, typ = OPS_INFIX[name]
            lmax = p - 1 if typ[0] == 'x' else p
            rmax = p - 1 if typ[2] == 'x' else p
            if p > maxp or lp > lmax: break
            self.i += 1
            right, _ = self.parse(rmax, arg)
            left, lp = Struct(';' if name == '|' else name, (left, right)), p
        return left, lp

    def args(self):
        out = [self.parse(1200, True)[0]]
        while self.peek().kind == 'punct' and self.peek().val == ',':
            self.i += 1
            out.append(self.parse(1200, True)[0])
        if not (self.peek().kind == 'punct' and self.peek().val == ')'): self.err('expected `,` or `)`')
        self.i += 1
        return tuple(out)

    def primary(self, maxp):
        t = self.next()
        k = t.kind
        if k == 'num': return t.val, 0
        if k == 'var': return self.var(t.val), 0
        if k == 'str':
            dq = self.double_quotes
            if dq == 'codes': return mklist([ord(ch) for ch in t.val]), 0
            if dq == 'chars': return mklist([Atom(ch) for ch in t.val]), 0
            if dq == 'atom': return Atom(t.val), 0
            return String(t.val), 0
        if k == 'bq': return mklist([ord(ch) for ch in t.val]), 0  # `abc` is codes, as SWI's back_quotes=codes
        if k == 'punct':
            if t.val == '(':
                x = self.parse(1200)[0]; self.expect(')')
                return x, 0
            if t.val == '[':
                if self.peek().kind == 'punct' and self.peek().val == ']':
                    self.i += 1
                    return self.after_atom('[]', maxp, False)
                items = [self.parse(1200, True)[0]]
                while self.peek().kind == 'punct' and self.peek().val == ',':
                    self.i += 1
                    items.append(self.parse(1200, True)[0])
                tail = NIL
                if self.peek().kind == 'punct' and self.peek().val == '|':
                    self.i += 1
                    tail = self.parse(1200, True)[0]
                    self.expect(']')
                elif not (self.peek().kind == 'punct' and self.peek().val == ']'): self.err('expected `,`, `|` or `]`')
                else: self.i += 1
                return mklist(items, tail), 0
            if t.val == '{':
                if self.peek().kind == 'punct' and self.peek().val == '}':
                    self.i += 1
                    return self.after_atom('{}', maxp, False)
                x = self.parse(1200)[0]; self.expect('}')
                return Struct('{}', (x,)), 0
            self.err('unexpected `' + t.val + '`', t)
        if k in ('atom', 'qatom'): return self.after_atom(t.val, maxp, k == 'atom')
        if k == 'end': self.err('a term is missing', t)
        self.err('the input ends inside a term', t)

    def after_atom(self, name, maxp, can_be_op):
        nt = self.peek()
        if nt.kind == 'punct' and nt.val == '(' and not nt.layout:
            self.i += 1
            args = self.args()
            if name == '[|]' and len(args) == 2: name = '.'  # '[|]'(H, T) is a list cell, as in SWI-Prolog 7
            return Struct(name, args), 0
        if can_be_op and name == '-' and nt.kind == 'num' and not nt.layout:
            self.i += 1
            return -nt.val, 0
        if can_be_op and name in OPS_PREFIX and self.starts_term(nt):
            p, typ = OPS_PREFIX[name]
            if p > maxp:  # e.g. `X = \+ a`: SWI and ISO reject it (operator_clash)
                self.err(f'operator priority clash: `{name}` (priority {p}) is an operand of an operator that allows at most '
                         f'{maxp} here; add parentheses, e.g. `({name} ...)`')
            arg, _ = self.parse(p - 1 if typ == 'fx' else p)
            return Struct(name, (arg,)), p
        prec = 0
        if can_be_op and (name in OPS_PREFIX or name in OPS_INFIX):
            prec = max(OPS_PREFIX.get(name, (0,))[0], OPS_INFIX.get(name, (0,))[0])
            if prec > maxp: prec = 0
        return Atom(name), prec

    def clause(self):
        self.varmap = {}
        start = self.peek()
        term = self.parse(1200)[0]
        t = self.peek()
        if t.kind != 'end': self.err('operator expected' if t.kind != 'eof' else 'missing `.` at the end of the clause')
        self.i += 1
        return Clause(term, dict(self.varmap), start.line, self.src[start.pos:t.pos + 1])


def _tok_text(src, t):
    "Source text of token `t`, as written (quoted text keeps its quotes)."
    def stop(*a): raise ValueError
    try:
        if t.kind in ('qatom', 'str', 'bq'): return src[t.pos:_quoted(src, t.pos, stop)[0]]
        if t.kind == 'num': return src[t.pos:_number(src, t.pos, stop)[0]]
    except ValueError: return src[t.pos:t.pos + 20]
    return t.val


_END = re.compile(r'\.(?=\s|%|$)')


def _clause_text(src, start, pos):
    "The clause around offset `pos`: from `start` (or the previous clause end) to the next end `.`."
    if start is None:
        ends = [m.end() for m in _END.finditer(src, 0, pos)]
        start = ends[-1] if ends else 0
        lines = src[start:pos].split('\n')
        while len(lines) > 1 and (not lines[0].strip() or lines[0].lstrip().startswith('%')): lines.pop(0)
        start = pos - len('\n'.join(lines))
    m = _END.search(src, max(pos, start))
    text = ' '.join(src[start:m.end() if m else len(src)].split())
    return text if len(text) <= 160 else text[:157] + '...'


def _locate(e, src, start, query=False):
    "Rewrite a syntax error to quote the clause (or query), as teacher-model feedback."
    pos, near = e.info.pop('pos', None), e.info.pop('near', None)
    if pos is None: return e
    at = f" at {near}" if near else ''
    if query:
        e.info.pop('line', None)
        e.message = f"query `{' '.join(src.split())}` has a syntax error{at} (column {e.info['col']}): {e.message}"
    else:
        clause = _clause_text(src, start, pos)
        e.info['clause'] = clause
        e.message = f"line {e.info['line']}: `{clause}` has a syntax error{at} (column {e.info['col']}): {e.message}"
    e.args = (e.message,)
    return e


def read_program(src):
    """Parse program text into a list of `Clause`s. Raises `PlogicError('syntax_error')`.

    The message quotes the clause, as Datalog check messages do:

    >>> try: read_program('p(a).\\nr(c d).')
    ... except PlogicError as e: print(e.message)
    line 2: `r(c d).` has a syntax error at `d` (column 5): expected `,` or `)`
    """
    try: toks = tokenize(src)
    except PlogicError as e: raise _locate(e, src, None) from None
    p = Parser(src, toks)
    out = []
    while p.peek().kind != 'eof':
        start = p.peek().pos
        try: out.append(p.clause())
        except PlogicError as e: raise _locate(e, src, start) from None
        dq = _double_quotes_directive(out[-1].term)
        if dq: p.double_quotes = dq  # for the rest of this text, as SWI scopes the flag to the file
    return out


def _double_quotes_directive(t):
    "The value `t` sets if it is `:- set_prolog_flag(double_quotes, V)` with a valid `V`, else None."
    t = deref(t)
    if not (type(t) is Struct and t.name == ':-' and len(t.args) == 1): return None
    d = deref(t.args[0])
    if not (type(d) is Struct and d.name == 'set_prolog_flag' and len(d.args) == 2): return None
    k, v = deref(d.args[0]), deref(d.args[1])
    if k is Atom('double_quotes') and type(v) is Atom and v.name in DOUBLE_QUOTES: return v.name
    return None


def read_term(src, varmap=None):
    "Parse one term (a query or fact; the final `.` is optional). Fills `varmap` with name -> Var."
    try:
        toks = tokenize(src)
        if len(toks) >= 2 and toks[-2].kind == 'end': del toks[-2]
        p = Parser(src, toks)
        if p.peek().kind == 'eof': p.err('empty term')
        term = p.parse(1200)[0]
        if p.peek().kind != 'eof': p.err('operator expected')
    except PlogicError as e: raise _locate(e, src, None, query=True) from None
    if varmap is not None: varmap.update(p.varmap)
    return term
