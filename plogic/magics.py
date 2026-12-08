"""IPython magics: `%%prolog` consults a cell, `%prolog` runs a query.

```
%load_ext plogic
%%prolog [-m datalog] [--reset] [-n kb] [--input VAR] [--lines VAR] [--grid VAR] [--max-steps N] [--max-depth N] [--aoc]
%prolog [-n kb] [-o var] [--limit N] [--trace] [-v Var=expr ...] [--max-steps N] [--max-depth N] [--aoc] parent(tom, X)
```

`--input VAR` makes the Python string `VAR` the fact `input(S)`, `S` a string; `--lines VAR` makes
facts `line(N, S)` and `--grid VAR` facts `cell(R, C, Ch)`, counting from 0 (see `Engine.set_lines`
and `Engine.set_grid`). `-v Var=expr` binds query variable `Var` to the value of Python expression
`expr` (a `str` becomes a string, a list a list); bound variables are left out of the answers.

`--max-steps` and `--max-depth` set the budgets: for the engine on `%%prolog`, for one query on
`%prolog`. `--aoc` sets both very high (`AOC`), for puzzle-sized searches; Ctrl-C stops a query.

Engines live in `engines`, keyed by name, so Python code can reach them too.
"""
import argparse, html, re, shlex
from .engine import Engine, to_term
from .writer import fmt

__all__ = ['engines', 'get_engine', 'PlogicMagics', 'load_ipython_extension', 'render', 'AOC']

AOC = dict(max_steps=10**10, max_depth=10**7)  # the --aoc budgets: no practical step limit

engines = {}


def get_engine(name='kb', mode='prolog', reset=False):
    "The engine called `name`, created (or replaced) when missing, reset, or in a different mode."
    e = engines.get(name)
    if e is None or reset or e.mode != mode: e = engines[name] = Engine(mode)
    return e


def _error_text(err):
    where = f" (line {err['line']})" if 'line' in err else ''
    return f"{err['category']}{where}: {err['message']}"


class _Shown:
    "Rich display wrapper: HTML in notebooks, plain text elsewhere."
    def __init__(self, html_, text): self.html_, self.text = html_, text
    def _repr_html_(self): return self.html_
    def __repr__(self): return self.text


def render(r):
    "A displayable object for a `Result`: a DataFrame if pandas is installed, else an HTML table."
    if r.status != 'ok' and not r.solutions:
        t = _error_text(r.error)
        return _Shown(f'<pre style="color:#b00">{html.escape(t)}</pre>', t)
    if not r.solutions: return _Shown('<pre>false.</pre>', 'false.')
    cols = list(dict.fromkeys(k for s in r.solutions for k in s))
    if not cols: out = _Shown('<pre>true.</pre>', 'true.')
    else:
        try:
            import pandas as pd
            out = pd.DataFrame(r.solutions, columns=cols)
        except ImportError:
            rows = ''.join('<tr>' + ''.join(f'<td>{html.escape(s.get(c, ""))}</td>' for c in cols) + '</tr>' for s in r.solutions)
            head = ''.join(f'<th>{html.escape(c)}</th>' for c in cols)
            text = '\n'.join(', '.join(f'{c} = {s.get(c, "_")}' for c in cols) for s in r.solutions)
            out = _Shown(f'<table><thead><tr>{head}</tr></thead><tbody>{rows}</tbody></table>', text)
    if r.status != 'ok':
        t = _error_text(r.error)
        return _Both(out, _Shown(f'<pre style="color:#b00">{html.escape(t)}</pre>', t))
    return out


class _Both:
    def __init__(self, a, b): self.parts = (a, b)
    def _repr_html_(self): return ''.join(getattr(p, '_repr_html_', lambda: html.escape(repr(p)))() or '' for p in self.parts)
    def __repr__(self): return '\n'.join(repr(p) for p in self.parts)


def _shown_error(err):
    t = _error_text(err)
    return _Shown(f'<pre style="color:#b00">{html.escape(t)}</pre>', t)


def _cell_parser():
    p = argparse.ArgumentParser(prog='%%prolog', add_help=False)
    p.add_argument('-m', '--mode', choices=['prolog', 'datalog'], default=None)
    p.add_argument('--reset', action='store_true')
    p.add_argument('-n', '--name', default='kb')
    p.add_argument('--input', metavar='VAR')
    p.add_argument('--lines', metavar='VAR')
    p.add_argument('--grid', metavar='VAR')
    p.add_argument('--max-steps', type=int)
    p.add_argument('--max-depth', type=int)
    p.add_argument('--aoc', action='store_true')
    return p


_OPT = re.compile(r'(-n|--name|-o|--out|--limit|-v|--var|--max-steps|--max-depth)\s+(\S+)\s*|(--trace|--aoc)(?:\s+|$)')
_KEYS = {'-n': 'name', '-o': 'out', '-v': 'var', '--max-steps': 'max_steps', '--max-depth': 'max_depth'}
_VAR = re.compile(r'([A-Z_][A-Za-z0-9_]*)=(.+)')


def _line_args(line):
    "Leading options, then the query text exactly as typed. `-v` may repeat; its `Var=expr` items collect in `vars`."
    opts = dict(name='kb', out=None, limit=None, trace=False, aoc=False, max_steps=None, max_depth=None, vars=[])
    rest = line.strip()
    while (m := _OPT.match(rest)):
        if m[3]: opts[m[3][2:]] = True
        else:
            k = _KEYS.get(m[1], m[1].lstrip('-'))
            if k == 'var':
                v = _VAR.fullmatch(m[2])
                if not v: raise ValueError(f'-v needs Var=expr with Var a Prolog variable name, not {m[2]!r}')
                opts['vars'].append((v[1], v[2]))
            else: opts[k] = int(m[2]) if k in ('limit', 'max_steps', 'max_depth') else m[2]
        rest = rest[m.end():]
    return opts, rest.strip().removesuffix('.')


def _budgets(a):
    "The budgets that options `a` (`aoc`, `max_steps`, `max_depth`) ask for."
    b = dict(AOC) if a['aoc'] else {}
    for k in ('max_steps', 'max_depth'):
        if a[k] is not None: b[k] = a[k]
    return b


def _bind(q, bindings):
    "Query `q` with each `(Var, value)` unified first."
    pre = ''.join(f'{v} = ({fmt(to_term(x))}), ' for v, x in bindings)
    return f'{pre}({q})' if pre else q


try:
    from IPython.core.magic import Magics, magics_class, line_cell_magic
except ImportError:  # the package works without IPython; only the magics need it
    Magics = object
    def magics_class(c): return c
    def line_cell_magic(f): return f


@magics_class
class PlogicMagics(Magics):
    @line_cell_magic
    def prolog(self, line, cell=None):
        if cell is not None:
            a = _cell_parser().parse_args(shlex.split(line))
            old = engines.get(a.name)
            mode = a.mode or (old.mode if old is not None else 'prolog')
            e = get_engine(a.name, mode, a.reset)
            e.limits.update(_budgets(vars(a)))
            for opt, load in (('input', e.set_input), ('lines', e.set_lines), ('grid', e.set_grid)):
                if getattr(a, opt) is None: continue
                r = load(self._value(getattr(a, opt)))
                if r.status != 'ok': return _shown_error(r.error)
            r = e.consult(cell)
            if r.status != 'ok': return _shown_error(r.error)
            return None
        o, q = _line_args(line)
        e = engines.get(o['name']) or get_engine(o['name'])
        bound = [(v, eval(x, self.shell.user_ns)) for v, x in o['vars']]  # the user's own expressions, as `$x` in IPython
        r = e.check(_bind(q, bound), max_solutions=o['limit'], trace=o['trace'], **_budgets(o))
        for s in r.solutions:
            for v, _ in bound: s.pop(v, None)
        if o['out']: self.shell.user_ns[o['out']] = r
        return render(r)

    def _value(self, name):
        "The value of Python variable `name` in the notebook."
        try: return self.shell.user_ns[name]
        except KeyError: raise NameError(f'%%prolog: no Python variable {name!r}') from None


def load_ipython_extension(ip): ip.register_magics(PlogicMagics)
