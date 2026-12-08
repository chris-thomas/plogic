"""Terms: atoms, numbers, strings, variables and compound terms.

Integers and floats are plain Python `int` and `float`; strings are `String`,
a `str` subclass. Atoms are interned, so two atoms with the same name are the
same object:

>>> Atom('foo') is Atom('foo')
True
>>> mklist([1, 2])
Struct('.', (1, Struct('.', (2, Atom('[]')))))

A `Var` is a mutable cell: `ref` is `None` while unbound. (A Rust port keeps the
cells in an arena and refers to them by index.) Clause variables are stored as
`Arg(i)` placeholders and renamed to fresh `Var`s on each call.
"""

__all__ = ['Atom', 'String', 'Var', 'Struct', 'Arg', 'NIL', 'TRUE', 'mklist', 'list_items', 'deref',
           'is_callable', 'indicator', 'term_map', 'copy_term', 'resolve']


class Atom:
    __slots__ = ('name',)
    _table = {}

    def __new__(cls, name):
        a = cls._table.get(name)
        if a is None:
            a = object.__new__(cls)
            a.name = name
            cls._table[name] = a
        return a

    def __repr__(self): return f'Atom({self.name!r})'
    def __reduce__(self): return (Atom, (self.name,))


class String(str):
    """A Prolog string, as in SWI-Prolog 7: `"abc"` reads as one. Its value is its text.

    >>> String('ab') == 'ab', type(String('ab') + 'c') is str
    (True, True)
    """
    __slots__ = ()
    def __repr__(self): return f'String({str.__repr__(self)})'


class Var:
    __slots__ = ('ref', 'id', 'name')
    _counter = 0

    def __init__(self, name=None):
        self.ref = None
        Var._counter += 1
        self.id = Var._counter
        self.name = name

    def __repr__(self):
        return f'Var({self.name or "_"}#{self.id})' if self.ref is None else f'Var(={self.ref!r})'


class Struct:
    __slots__ = ('name', 'args')

    def __init__(self, name, args):
        self.name = name
        self.args = args

    def __repr__(self): return f'Struct({self.name!r}, {self.args!r})'


class Arg:
    "Placeholder for the `i`-th variable of a stored clause."
    __slots__ = ('i',)
    def __init__(self, i): self.i = i
    def __repr__(self): return f'Arg({self.i})'


NIL = Atom('[]')
TRUE = Atom('true')


def int_str(x):
    "Decimal text of an int of any size (Python refuses over 4300 digits by default)."
    try: return str(x)
    except ValueError:
        import sys
        old = sys.get_int_max_str_digits(); sys.set_int_max_str_digits(0)
        try: return str(x)
        finally: sys.set_int_max_str_digits(old)


def str_int(s, base=10):
    "Parse an int of any size from text (see `int_str`)."
    try: return int(s, base)
    except ValueError:
        if base != 10 or not s.lstrip('+-').isdigit(): raise
        import sys
        old = sys.get_int_max_str_digits(); sys.set_int_max_str_digits(0)
        try: return int(s, base)
        finally: sys.set_int_max_str_digits(old)


def deref(t):
    while type(t) is Var and t.ref is not None: t = t.ref
    return t


def mklist(items, tail=NIL):
    "Build a Prolog list from a Python sequence, without recursion."
    for x in reversed(items): tail = Struct('.', (x, tail))
    return tail


def list_items(t):
    "Return `(items, tail)` for a (possibly partial) list; `tail` is `NIL` for a proper list."
    items = []
    t = deref(t)
    while type(t) is Struct and t.name == '.' and len(t.args) == 2:
        items.append(t.args[0])
        t = deref(t.args[1])
    return items, t


def is_callable(t): return type(t) is Atom or type(t) is Struct


def indicator(t):
    "`name/arity` text for a callable term."
    return f'{t.name}/{len(t.args)}' if type(t) is Struct else f'{t.name}/0'


def term_map(t, leaf):
    """Rebuild `t`, replacing each non-compound subterm `x` with `leaf(x)`.

    If `leaf` returns a `Struct`, that struct is walked too. An explicit stack
    replaces recursion, so 100,000-element lists are fine.
    """
    out, stack = [], [(t, False)]
    while stack:
        x, done = stack.pop()
        if done:
            n = len(x.args)
            args = tuple(out[len(out) - n:])
            del out[len(out) - n:]
            out.append(Struct(x.name, args))
            continue
        if type(x) is not Struct:
            x = leaf(x)
            if type(x) is not Struct:
                out.append(x)
                continue
        stack.append((x, True))
        stack.extend((a, False) for a in reversed(x.args))
    return out[0]


def resolve(t):
    "Replace bound variables by their values throughout `t`."
    return term_map(t, deref)


def copy_term(t, mapping=None):
    "Copy `t` with fresh variables (shared variables stay shared)."
    m = {} if mapping is None else mapping
    def leaf(x):
        x = deref(x)
        if type(x) is Var:
            v = m.get(x)
            if v is None: v = m[x] = Var()
            return v
        return x
    return term_map(t, leaf)
