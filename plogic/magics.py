"""IPython magics: `%%prolog` consults a cell, `%prolog` runs a query.

```
%load_ext plogic
%%prolog [-m datalog] [--reset] [-n kb]
%prolog [-n kb] [-o var] [--limit N] [--trace] parent(tom, X)
```

Engines live in `engines`, keyed by name, so Python code can reach them too.
"""
import argparse, html, re, shlex
from .engine import Engine

__all__ = ['engines', 'get_engine', 'PlogicMagics', 'load_ipython_extension', 'render']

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


def _cell_parser():
    p = argparse.ArgumentParser(prog='%%prolog', add_help=False)
    p.add_argument('-m', '--mode', choices=['prolog', 'datalog'], default=None)
    p.add_argument('--reset', action='store_true')
    p.add_argument('-n', '--name', default='kb')
    return p


_OPT = re.compile(r'(-n|--name|-o|--out|--limit)\s+(\S+)\s*|(--trace)(?:\s+|$)')


def _line_args(line):
    "Leading options, then the query text exactly as typed."
    opts, rest = dict(name='kb', out=None, limit=None, trace=False), line.strip()
    while (m := _OPT.match(rest)):
        if m[3]: opts['trace'] = True
        else: opts[{'-n': 'name', '-o': 'out'}.get(m[1], m[1].lstrip('-'))] = int(m[2]) if m[1] == '--limit' else m[2]
        rest = rest[m.end():]
    return opts, rest.strip().removesuffix('.')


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
            r = get_engine(a.name, mode, a.reset).consult(cell)
            if r.status != 'ok': return _Shown(f'<pre style="color:#b00">{html.escape(_error_text(r.error))}</pre>', _error_text(r.error))
            return None
        o, q = _line_args(line)
        e = engines.get(o['name']) or get_engine(o['name'])
        r = e.check(q, max_solutions=o['limit'], trace=o['trace'])
        if o['out']: self.shell.user_ns[o['out']] = r
        return render(r)


def load_ipython_extension(ip): ip.register_magics(PlogicMagics)
