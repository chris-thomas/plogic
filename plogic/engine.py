"""The public API: `Engine`, `check()` and `Result`.

>>> r = check('parent(tom, bob).\\nparent(tom, liz).', 'parent(tom, X)')
>>> r.status, r.solutions
('ok', [{'X': 'bob'}, {'X': 'liz'}])
>>> check('', 'X is 1 // 0').error['category']
'evaluation_error'
"""
import json, inspect, os
from dataclasses import dataclass, field
from importlib.resources import files
from .terms import Atom, String, Var, Struct, NIL, mklist, list_items, deref, resolve, indicator
from .store import unify
from .reader import read_program, read_term, DOUBLE_QUOTES
from .writer import fmt
from .errors import PlogicError, LimitExceeded
from .solver import compile_clause, Machine, CONTROL, Pred
from .builtins import DET, NONDET
from . import database, text  # registers their builtins
from .database import declare_dynamic
from .tabling import table_keys, tabled_name, wrapper_clause

__all__ = ['Engine', 'Result', 'check', 'QueryError', 'to_python', 'from_python', 'to_term']

DEFAULTS = dict(max_steps=1_000_000, max_depth=100_000, max_trace_events=10_000)


@dataclass
class Result:
    "Outcome of `consult` or `check`. `status` is `ok`, `error` or `limit`; `ok` includes no solutions."
    status: str = 'ok'
    solutions: list = field(default_factory=list)
    error: dict | None = None
    steps: int = 0
    trace: list | None = None

    def to_dict(self):
        d = dict(status=self.status, solutions=self.solutions, error=self.error, steps=self.steps)
        if self.trace is not None: d['trace'] = self.trace
        return d

    def to_json(self, **kw): return json.dumps(self.to_dict(), ensure_ascii=False, **kw)

    def __bool__(self): return self.status == 'ok' and bool(self.solutions)


class QueryError(Exception):
    "Raised by `Engine.query` for an error or limit result; `.result` holds the `Result`."
    def __init__(self, result):
        super().__init__(f"{result.error['category']}: {result.error['message']}")
        self.result = result


_LIBRARY = None


def _library():
    global _LIBRARY
    if _LIBRARY is None:
        db = {}
        for c in read_program(files('plogic').joinpath('library.pl').read_text(encoding='utf-8')):
            sc = compile_clause(c.term, c.line, c.text)
            db.setdefault(_key(sc.head), Pred()).add(sc)
        _LIBRARY = db
    return _LIBRARY


def _key(head): return (head.name, len(head.args)) if isinstance(head, Struct) else (head.name, 0)


def to_python(t):
    "Convert a term for a Python predicate: atom->str, number->number, proper list->list, others unchanged (a string is a `String`, a `str`)."
    t = deref(t)
    if type(t) is Atom: return [] if t is NIL else t.name
    if type(t) is Struct and t.name == '.' and len(t.args) == 2:
        items, tail = list_items(t)
        if tail is NIL: return [to_python(x) for x in items]
    return t


def from_python(x):
    "Convert a Python value back to a term (str->atom, `String`->string, list/tuple->list)."
    if isinstance(x, bool): raise TypeError('booleans are not Prolog terms')
    if type(x) is String: return x
    if isinstance(x, str): return Atom(x)
    if isinstance(x, (int, float, Atom, Var, Struct)): return x
    if isinstance(x, (list, tuple)): return mklist([from_python(v) for v in x])
    raise TypeError(f'cannot convert {type(x).__name__} to a Prolog term')


def to_term(x):
    """Convert Python data to a term: a `str` becomes a string, a list or tuple a list, a dict a list of
    `Key-Value` pairs; numbers and terms (`Atom`, `String`, `Struct`, `Var`) are unchanged."""
    if isinstance(x, bool): raise TypeError('booleans are not Prolog terms')
    if isinstance(x, (int, float, Atom, String, Var, Struct)): return x
    if isinstance(x, str): return String(x)
    if isinstance(x, (list, tuple)): return mklist([to_term(v) for v in x])
    if isinstance(x, dict): return mklist([Struct('-', (to_term(k), to_term(v))) for k, v in x.items()])
    raise TypeError(f'cannot convert {type(x).__name__} to a Prolog term')


def _pyerr(name, n, e):
    return PlogicError('python_error', f'{type(e).__name__}: {e}', predicate=f'{name}/{n}')


def _python_pred(name, n, fn):
    "Wrap a Python function as a nondeterministic builtin."
    def unify_items(m, args, it):
        for item in it:
            if not isinstance(item, tuple): item = (item,)
            if len(item) != n:
                raise PlogicError('python_error', f'{name}/{n} yielded {len(item)} values, expected {n}', predicate=f'{name}/{n}')
            mark = len(m.trail)
            if all(m.unify(a, from_python(v)) for a, v in zip(args, item)): return True
            m.trail.undo(mark)
        return False
    def pred(m, args, state):
        try:
            if state is None:
                res = fn(*[to_python(a) for a in args])
                if res is None or res is False: return False, None
                if res is True: return True, None
                state = iter(res)
            return (True, state) if unify_items(m, args, state) else (False, None)
        except PlogicError: raise
        except Exception as e: raise _pyerr(name, n, e)
    return pred


class Engine:
    """A knowledge base plus a query engine, in `mode` `"prolog"` or `"datalog"`.

    Budgets (`max_steps`, `max_depth`, `max_trace_events`) set here are the
    defaults for `check` and `query`.
    """
    def __init__(self, mode='prolog', **limits):
        if mode not in ('prolog', 'datalog'): raise ValueError(f'mode must be "prolog" or "datalog", not {mode!r}')
        self.mode = mode
        self.limits = {**DEFAULTS, **limits}
        self.db, self.pyfns, self.tabled = {}, {}, set()
        self.library = _library() if mode == 'prolog' else {}
        self.datalog = None
        self._rs = None  # the Rust engine (`PLOGIC_BACKEND=rust`): consult, check, query, register, explain and follows run there
        if os.environ.get('PLOGIC_BACKEND') == 'rust':
            import plogic_rs
            if mode == 'prolog': self._rs = plogic_rs.Engine(**{k: self.limits[k] for k in DEFAULTS})
            else: self._rs = plogic_rs.Datalog(self.limits['max_steps'], self.limits['max_trace_events'])
        if mode == 'datalog' and self._rs is None:
            from .datalog import Datalog
            self.datalog = Datalog()

    # ---------- loading ----------

    def consult(self, text):
        "Add the clauses in `text`. Returns a `Result` (never raises). On error nothing is added."
        if self._rs is not None:
            err = self._rs.consult(text)
            return Result('ok') if err is None else Result('error', error=err)
        try:
            clauses = read_program(text)
            if self.datalog is not None: self.datalog.add(clauses)
            else: self._add_prolog(clauses)
        except PlogicError as e:
            return Result('error', error=e.to_dict())
        except RecursionError:
            return Result('error', error={'category': 'resource_error', 'message': 'term too deeply nested'})
        except Exception as e:  # a bug in plogic: report it rather than crash the host
            return Result('error', error={'category': 'internal_error', 'message': f'plogic bug: {type(e).__name__}: {e}'})
        return Result('ok')

    def _directive(self, d, c):
        "Run a supported directive: `dynamic`, `discontiguous`, or `set_prolog_flag(double_quotes, V)` (the reader applies it; `table`: see `_add_prolog`)."
        d = deref(d)
        name, n = (d.name, len(d.args)) if type(d) is Struct else (getattr(d, 'name', None), 0)
        if name == 'dynamic' and n == 1: return declare_dynamic(self, d.args[0], c.line)
        if name == 'discontiguous' and n == 1: return
        if name == 'set_prolog_flag' and n == 2 and fmt(d.args[0]) == 'double_quotes' and fmt(d.args[1]) in DOUBLE_QUOTES: return
        raise PlogicError('unsupported_construct', f'line {c.line}: `{c.text}` is a directive plogic does not run; supported '
                          'directives are `table`, `dynamic`, `discontiguous` and `set_prolog_flag(double_quotes, codes)` '
                          '(or `chars`, `atom`, `string`)', line=c.line)

    def _declare_table(self, key, line, new):
        "Make `key` tabled: its clauses go to `'$tbl name'/N` and `key` gets the wrapper clause."
        k = f'{key[0]}/{key[1]}'
        if key in CONTROL or key in DET or key in NONDET or key in self.pyfns or key in self.library:
            raise PlogicError('permission_error', f'line {line}: cannot table the built-in or library predicate {k}', line=line, predicate=k)
        if key in self.tabled: return
        p = self.db.get(key)
        if p is not None and p.clauses:
            raise PlogicError('permission_error', f'line {line}: cannot table {k}: an earlier consult defined it; declare it '
                              'tabled in the same program text as its clauses', line=line, predicate=k)
        self.tabled.add(key)
        new.setdefault(key, []).append(compile_clause(wrapper_clause(key), line, f':- table {k}.'))
        new.setdefault((tabled_name(key[0]), key[1]), [])

    @staticmethod
    def _is_table_directive(t):
        return type(t) is Struct and t.name in (':-', '?-') and len(t.args) == 1 and \
            type(deref(t.args[0])) is Struct and deref(t.args[0]).name == 'table' and len(deref(t.args[0]).args) == 1

    def _add_prolog(self, clauses):
        new, dyn = {}, []
        saved, saved_tabled = dict(self.db), set(self.tabled)
        try:
            for c in clauses:  # a `table` directive applies to the whole text, as in SWI-Prolog
                t = deref(c.term)
                if self._is_table_directive(t):
                    for key in table_keys(deref(t.args[0]).args[0], c.line): self._declare_table(key, c.line, new)
            for c in clauses:
                t = deref(c.term)
                if type(t) is Struct and t.name in (':-', '?-') and len(t.args) == 1:
                    if not self._is_table_directive(t): self._directive(t.args[0], c)
                    continue
                if self.tabled: t = self._rename_tabled(t)
                try: sc = compile_clause(t, c.line, c.text)
                except PlogicError as e:
                    e.info.setdefault('line', c.line); raise
                key = _key(sc.head)
                if key in CONTROL or key in DET or key in NONDET or key in self.pyfns:
                    raise PlogicError('permission_error', f'line {c.line}: cannot redefine built-in predicate {key[0]}/{key[1]}',
                                      line=c.line, predicate=f'{key[0]}/{key[1]}')
                new.setdefault(key, []).append(sc)
            for key in self.tabled:
                p = self.db.get(key)
                if p is not None and p.dynamic:
                    raise PlogicError('unsupported_construct', f'{key[0]}/{key[1]} is declared both `table` and `dynamic`; plogic '
                                      'does not support incremental tabling', predicate=f'{key[0]}/{key[1]}')
        except PlogicError:
            self.db.clear(); self.db.update(saved)  # consult is atomic: drop `dynamic` and `table` declarations too
            self.tabled.clear(); self.tabled.update(saved_tabled)
            raise
        for k, cs in new.items():
            old = self.db.get(k)
            self.db[k] = Pred((old.clauses if old else []) + cs, old.dynamic if old else False)

    def _rename_tabled(self, t):
        "Clause `t` with its head renamed to `'$tbl name'` if its predicate is tabled."
        rule = type(t) is Struct and t.name == ':-' and len(t.args) == 2
        head = deref(t.args[0]) if rule else t
        if type(head) is Atom and (head.name, 0) in self.tabled: head = Atom(tabled_name(head.name))
        elif type(head) is Struct and (head.name, len(head.args)) in self.tabled: head = Struct(tabled_name(head.name), head.args)
        else: return t
        return Struct(':-', (head, t.args[1])) if rule else head

    def register(self, name, arity, fn):
        """Register Python function `fn` as predicate `name/arity` (Prolog mode).

        `fn` gets the arguments as Python values and returns True/False, or yields
        tuples of values to unify with the arguments (one per solution).
        """
        if self.mode != 'prolog': raise ValueError('Python predicates are only supported in Prolog mode')
        key = (name, arity)
        if key in CONTROL or key in DET or key in NONDET: raise ValueError(f'{name}/{arity} is a builtin')
        if self._rs is not None: return self._rs.register(name, arity, fn)
        self.pyfns[key] = _python_pred(name, arity, fn)

    # ---------- data from Python ----------

    def set_facts(self, name, rows, arity=None):
        """Make `name/N` hold exactly the facts in `rows`, replacing any it had (Prolog mode).

        Each row is a tuple of Python values (a bare value is a 1-tuple), converted by `to_term`, so
        a `str` becomes a string. `arity` is needed only when `rows` is empty. The predicate becomes
        dynamic, so the program can also `assertz` and `retract` it. Returns a `Result`, as `consult` does.
        """
        if self.mode != 'prolog': raise ValueError('set_facts() needs mode="prolog"')
        rows = [r if isinstance(r, tuple) else (r,) for r in rows]
        n = len(rows[0]) if rows else arity
        if n is None: raise ValueError('set_facts() needs `arity` when `rows` is empty')
        if any(len(r) != n for r in rows): raise ValueError(f'set_facts(): every row must have {n} values')
        head = fmt(Atom(name))
        r = self.consult(f':- dynamic({head}/{n}).')
        if r.status == 'ok': r = self.check(f'retractall({head}({",".join("_" * n)}))' if n else f'retractall({head})')
        if r.status != 'ok': return Result(r.status, error=r.error)
        return self.consult('\n'.join(fmt(Struct(name, tuple(to_term(v) for v in row)) if n else Atom(name)) + '.' for row in rows))

    def set_input(self, data, name='input'):
        "Make `input(S)` the one `input/1` fact, `S` being `data` as a string (other data is converted by `to_term`)."
        return self.set_facts(name, [(data,)])

    def set_lines(self, text, name='line'):
        "Facts `line(N, S)`: line `N` (from 0) of `text` is the string `S`. A final newline ends the last line."
        return self.set_facts(name, list(enumerate(text.splitlines())), arity=2)

    def set_grid(self, text, name='cell'):
        "Facts `cell(R, C, Ch)`: row `R`, column `C` (both from 0) of `text` holds the char `Ch`, a one-letter atom."
        return self.set_facts(name, [(r, c, Atom(ch)) for r, line in enumerate(text.splitlines()) for c, ch in enumerate(line)], arity=3)

    def existence_error(self, name, n):
        msg = f'unknown procedure {name}/{n}'
        others = sorted(k[1] for k in list(self.db) + list(self.library) if k[0] == name and k[1] != n)
        if others: msg += ' (' + ', '.join(f'{name}/{a}' for a in others) + ' exists)'
        return PlogicError('existence_error', msg, predicate=f'{name}/{n}')

    # ---------- querying ----------

    def _parse_query(self, q):
        varmap = {}
        goal = read_term(q, varmap)
        return goal, {k: v for k, v in varmap.items() if not k.startswith('_')}

    def _solve(self, q, max_steps, max_depth, trace, max_trace_events, out):
        "Generator of `dict[str, Term]`. Sets `out['steps']` and `out['trace']` as it goes."
        goal, names = self._parse_query(q)
        if self.datalog is not None:
            yield from self.datalog.query(goal, names, max_steps, out, trace, max_trace_events)
            return
        m = Machine(self, goal, max_steps, max_depth, [] if trace else None, max_trace_events)
        out['machine'] = m
        if trace: out['trace'] = m.trace
        for _ in m.run():
            out['steps'] = m.steps
            yield {k: resolve(v) for k, v in names.items() if type(deref(v)) is not Var}
        out['steps'] = m.steps

    def _opts(self, max_steps, max_depth, max_trace_events):
        L = self.limits
        return (L['max_steps'] if max_steps is None else max_steps, L['max_depth'] if max_depth is None else max_depth,
                L['max_trace_events'] if max_trace_events is None else max_trace_events)

    def check(self, query, max_solutions=None, trace=False, max_steps=None, max_depth=None, max_trace_events=None):
        "Run `query` and return a `Result` (never raises)."
        ms, md, mt = self._opts(max_steps, max_depth, max_trace_events)
        if self._rs is not None:
            if self.mode == 'datalog': return Result(**self._rs.check(query, max_solutions, trace, ms, mt))
            return Result(**self._rs.check(query, max_solutions, trace, ms, md, mt))
        r, out = Result('ok'), {}
        try:
            if max_solutions is None or max_solutions > 0:
                for sol in self._solve(query, ms, md, trace, mt, out):
                    r.solutions.append({k: fmt(v) for k, v in sol.items()})
                    if max_solutions is not None and len(r.solutions) >= max_solutions: break
        except LimitExceeded as e:
            r.status, r.error = 'limit', e.to_dict()
        except PlogicError as e:
            r.status, r.error = 'error', e.to_dict()
        except RecursionError:
            r.status, r.error = 'error', {'category': 'resource_error', 'message': 'term too deeply nested'}
        except Exception as e:  # a bug in plogic: report it rather than crash the host
            r.status, r.error = 'error', {'category': 'internal_error', 'message': f'plogic bug: {type(e).__name__}: {e}'}
        m = out.get('machine')
        r.steps = m.steps if m is not None else out.get('steps', 0)
        if trace:
            r.trace = out.get('trace', [])
        return r

    def query(self, query, max_steps=None, max_depth=None):
        "Iterate over solutions as `dict[str, Term]`. Raises `QueryError` on an error or limit."
        ms, md, _ = self._opts(max_steps, max_depth, None)
        if self._rs is not None and self.mode == 'datalog':
            r = self._rs.query(query, ms)
            if r[0] != 'solutions': raise QueryError(Result(r[0], error=r[1], steps=r[2]))
            yield from r[1]
            return
        if self._rs is not None:
            q = self._rs.query(query, ms, md)
            while True:
                r = q.next()
                if r[0] == 'solution': yield r[1]
                elif r[0] == 'done': return
                else: raise QueryError(Result(r[0], error=r[1], steps=r[2]))
        out = {}
        try: yield from self._solve(query, ms, md, False, 0, out)
        except PlogicError as e:
            raise QueryError(Result('limit' if isinstance(e, LimitExceeded) else 'error', error=e.to_dict(),
                                    steps=out.get('steps', 0))) from None

    # ---------- Datalog provenance ----------

    def explain(self, fact):
        "Proof tree of a derived (or given) fact as nested dicts, or None if it does not hold. Datalog mode."
        if self._rs is not None and self.mode == 'datalog': return self._rs.explain(fact)
        return self._dl('explain').explain(fact)

    def follows(self, fact, from_facts=()):
        "True if one rule application derives `fact` from `from_facts` plus the program's facts. Datalog mode."
        if self._rs is not None and self.mode == 'datalog': return self._rs.follows(fact, list(from_facts))
        return self._dl('follows').follows(fact, from_facts)

    def _dl(self, what):
        if self.datalog is None: raise ValueError(f'{what}() needs mode="datalog"')
        return self.datalog


def check(program, query, mode='prolog', max_steps=1_000_000, max_depth=100_000, max_solutions=None,
          trace=False, max_trace_events=10_000):
    "One-shot helper: consult `program` into a fresh engine and check `query`. Never raises."
    eng = Engine(mode, max_steps=max_steps, max_depth=max_depth, max_trace_events=max_trace_events)
    r = eng.consult(program)
    if r.status != 'ok': return r
    return eng.check(query, max_solutions=max_solutions, trace=trace)
