"""SLD resolution with explicit stacks: no Python recursion per proof step.

The continuation is an immutable linked list of frames
`(goal, cut_barrier, next, depth, level)`:

- `cut_barrier` is the choicepoint-stack height that `!` in this goal cuts back to.
- `depth` is the length of the continuation, so a last call doesn't grow it.
- `level` is the call-nesting level, which traces report.

Choicepoints save a frame pointer and the trail height. `if-then-else`, `\\+`,
`call/N` and `findall/3` reduce to stack heights and markers, so they need no
sub-solver.
"""
from .terms import Atom, Var, Struct, Arg, NIL, TRUE, mklist, deref, indicator, copy_term, term_map
from .store import Trail, unify
from .errors import PlogicError, LimitExceeded
from .builtins import DET, NONDET
from .writer import fmt

__all__ = ['PStruct', 'StoredClause', 'compile_clause', 'Machine', 'CONTROL']

CLAUSES, GOALS, REDO, FINDALL, TRACEFAIL = range(5)
CONTROL = {(',', 2), (';', 2), ('->', 2), ('\\+', 1), ('!', 0), ('true', 0), ('fail', 0), ('false', 0),
           ('findall', 3)} | {('call', n) for n in range(1, 9)}
_FAIL, _CUT, _COLLECT, _EXIT = Atom('fail'), '$cut', '$collect', '$exit'


class PStruct(Struct):
    "A compound term in a stored clause that contains clause variables (`Arg`s)."
    __slots__ = ()


class StoredClause:
    __slots__ = ('head', 'body', 'nvars', 'key', 'line', 'text')
    def __init__(self, head, body, nvars, key, line, text):
        self.head, self.body, self.nvars, self.key, self.line, self.text = head, body, nvars, key, line, text


def _arg_key(t):
    "Indexing key of a first argument: None for a variable."
    t = deref(t)
    tt = type(t)
    if tt is Var or tt is Arg: return None
    if tt is Struct or tt is PStruct: return (t.name, len(t.args))
    return t


def compile_clause(term, line=0, text=''):
    "Turn a read clause into a `StoredClause` (variables become `Arg(i)`)."
    head, body = term, TRUE
    if type(term) is Struct and term.name == ':-' and len(term.args) == 2: head, body = term.args
    head = deref(head)
    if type(head) is Var: raise PlogicError('instantiation_error', 'clause head is a variable', line=line)
    if type(head) not in (Atom, Struct): raise PlogicError('type_error', f'clause head `{fmt(head)}` is not callable', line=line)
    vmap = {}
    def leaf(x):
        x = deref(x)
        if type(x) is Var:
            a = vmap.get(x)
            if a is None: a = vmap[x] = Arg(len(vmap))
            return a
        return x
    def pattern(t):
        t = term_map(t, leaf)
        # mark compound subterms that contain Args as PStruct, bottom-up
        out, stack = [], [(t, False)]
        while stack:
            x, done = stack.pop()
            if done:
                n = len(x.args)
                args = tuple(out[len(out) - n:]); del out[len(out) - n:]
                out.append(PStruct(x.name, args) if any(type(a) in (Arg, PStruct) for a in args) else Struct(x.name, args))
            elif type(x) is Struct:
                stack.append((x, True)); stack.extend((a, False) for a in reversed(x.args))
            else: out.append(x)
        return out[0]
    goals, stack = [], [body]
    while stack:  # flatten top-level conjunctions
        g = deref(stack.pop())
        if type(g) is Struct and g.name == ',' and len(g.args) == 2: stack.extend((g.args[1], g.args[0]))
        elif type(g) is Var: goals.append(Struct('call', (g,)))
        elif type(g) in (int, float): raise PlogicError('type_error', f'clause body goal `{fmt(g)}` is not callable', line=line)
        elif g is not TRUE: goals.append(g)
    head = pattern(head)
    body = tuple(pattern(g) for g in goals)
    key = _arg_key(head.args[0]) if type(head) is PStruct or type(head) is Struct else None
    return StoredClause(head, body, len(vmap), key, line, text)


def instantiate(p, vs):
    "Build a runtime term from a clause pattern; unset `vs[i]` become fresh variables."
    tp = type(p)
    if tp is Arg:
        v = vs[p.i]
        if v is None: v = vs[p.i] = Var()
        return v
    if tp is not PStruct: return p
    out, stack = [], [(p, False)]
    while stack:
        x, done = stack.pop()
        if done:
            n = len(x.args)
            args = tuple(out[len(out) - n:]); del out[len(out) - n:]
            out.append(Struct(x.name, args))
            continue
        tx = type(x)
        if tx is PStruct:
            stack.append((x, True)); stack.extend((a, False) for a in reversed(x.args))
        elif tx is Arg:
            v = vs[x.i]
            if v is None: v = vs[x.i] = Var()
            out.append(v)
        else: out.append(x)
    return out[0]


def unify_head(p, t, vs, trail):
    "Unify clause pattern `p` with runtime term `t`, binding `vs` lazily."
    stack = [(p, t)]
    while stack:
        p, t = stack.pop()
        tp = type(p)
        if tp is Arg:
            v = vs[p.i]
            if v is None: vs[p.i] = t
            elif not unify(v, t, trail): return False
            continue
        t = deref(t)
        if tp is PStruct:
            if type(t) is Var: trail.bind(t, instantiate(p, vs)); continue
            if type(t) is not Struct or t.name != p.name or len(t.args) != len(p.args): return False
            stack.extend(zip(p.args, t.args))
        elif tp is Struct:
            if not unify(p, t, trail): return False
        elif type(t) is Var: trail.bind(t, p)
        elif type(t) is not tp or t != p: return False
    return True


class Machine:
    """Runs one query against an engine's database. `run()` yields once per solution.

    Raises `PlogicError` for errors and `LimitExceeded` for exhausted budgets.
    """
    def __init__(self, engine, goal, max_steps, max_depth, trace=None, max_trace_events=10_000):
        self.eng, self.goal = engine, goal
        self.max_steps, self.max_depth = max_steps, max_depth
        self.trail, self.cps, self.steps = Trail(), [], 0
        self.trace, self.max_trace_events, self.truncated = trace, max_trace_events, False

    def unify(self, a, b): return unify(a, b, self.trail)

    def event(self, port, goal, level):
        tr = self.trace
        if len(tr) >= self.max_trace_events:
            if not self.truncated:
                self.truncated = True
                tr.append({'truncated': True})
            return
        tr.append({'port': port, 'depth': level, 'goal': fmt(goal)})

    def lookup(self, name, n):
        c = self.eng.db.get((name, n))
        if c is None: c = self.eng.library.get((name, n))
        return c

    def try_clauses(self, goal, clauses, i, nxt, level):
        "Resolve `goal` against `clauses[i:]`; return the body frame, or None if none match."
        args = goal.args if type(goal) is Struct else ()
        key = _arg_key(args[0]) if args else None
        n = len(clauses)
        def cand(j):
            if key is None:
                return j if j < n else None
            while j < n:
                k = clauses[j].key
                if k is None or k == key and type(k) is type(key): return j
                j += 1
            return None
        i = cand(i)
        trail, cps = self.trail, self.cps
        while i is not None:
            j = cand(i + 1)
            h = len(cps)
            if j is not None: cps.append((CLAUSES, len(trail), goal, clauses, j, nxt, level))
            mark = len(trail)
            c = clauses[i]
            vs = [None] * c.nvars
            head = c.head
            ok = True
            if args:
                for pa, ta in zip(head.args, args):
                    if not unify_head(pa, ta, vs, trail): ok = False; break
            if ok:
                frame = nxt
                if self.trace is not None: frame = ((_EXIT, goal, level), 0, frame, _depth(frame) + 1, level)
                for g in reversed(c.body):
                    frame = (instantiate(g, vs), h, frame, _depth(frame) + 1, level + 1)
                return frame if frame is not None else _SUCCESS
            trail.undo(mark)
            if j is not None: cps.pop()
            i = j
        return None

    def backtrack(self):
        "Pop choicepoints until one yields a frame; None when none remain."
        cps, trail = self.cps, self.trail
        while cps:
            cp = cps.pop()
            trail.undo(cp[1])
            kind = cp[0]
            if kind == GOALS: return cp[2]
            if kind == CLAUSES or kind == REDO:
                self.steps += 1
                if self.steps > self.max_steps: self.limit('step_limit')
            if kind == CLAUSES:
                _, _, goal, clauses, j, nxt, level = cp
                if self.trace is not None: self.event('redo', goal, level)
                f = self.try_clauses(goal, clauses, j, nxt, level)
                if f is not None: return f
            elif kind == REDO:
                _, _, fn, goal, state, nxt, level = cp
                if self.trace is not None: self.event('redo', goal, level)
                f = self.call_nondet(fn, goal, state, nxt, level)
                if f is not None: return f
            elif kind == FINDALL:
                _, _, results, out, nxt = cp
                if self.unify(out, mklist(results)): return nxt if nxt is not None else _SUCCESS
            elif kind == TRACEFAIL:
                self.event('fail', cp[2], cp[3])
        return None

    def call_nondet(self, fn, goal, state, nxt, level):
        args = goal.args if type(goal) is Struct else ()
        h = len(self.cps)
        mark = len(self.trail)
        ok, state = fn(self, args, state)
        if not ok:
            self.trail.undo(mark)
            if self.trace is not None: self.event('fail', goal, level)
            return None
        if state is not None: self.cps.insert(h, (REDO, mark, fn, goal, state, nxt, level))
        if self.trace is not None: self.event('exit', goal, level)
        return nxt if nxt is not None else _SUCCESS

    def limit(self, cat):
        if cat == 'step_limit':
            raise LimitExceeded(cat, f'step limit exceeded ({self.max_steps} inferences); the program may loop forever or need a larger max_steps')
        raise LimitExceeded(cat, f'depth limit exceeded ({self.max_depth} pending goals); possibly infinite or left recursion')

    def run(self):
        frame = (self.goal, 0, None, 1, 1)
        cps, trail = self.cps, self.trail
        tracing = self.trace is not None
        while True:
            if frame is None:
                frame = self.backtrack()
                if frame is None: return
                continue
            if frame is _SUCCESS:
                yield
                frame = self.backtrack()
                if frame is None: return
                continue
            goal, cutb, nxt, depth, level = frame
            if type(goal) is tuple:  # internal instruction
                op = goal[0]
                if op == _CUT:
                    del cps[goal[1]:]
                elif op == _COLLECT:
                    goal[1].append(copy_term(goal[2]))
                    frame = None
                    continue
                elif op == _EXIT:
                    self.event('exit', goal[1], goal[2])
                frame = nxt if nxt is not None else _SUCCESS
                continue
            self.steps += 1
            if self.steps > self.max_steps: self.limit('step_limit')
            if depth > self.max_depth: self.limit('depth_limit')
            goal = deref(goal)
            tg = type(goal)
            if tg is Atom: name, n, args = goal.name, 0, ()
            elif tg is Struct: name, n, args = goal.name, len(goal.args), goal.args
            elif tg is Var: raise PlogicError('instantiation_error', 'goal is an unbound variable')
            else: raise PlogicError('type_error', f'goal `{fmt(goal)}` is not callable', expected='callable', culprit=fmt(goal))
            succ = nxt if nxt is not None else _SUCCESS
            # ---- control constructs ----
            if n == 2 and name == ',':
                frame = (args[0], cutb, (args[1], cutb, nxt, depth, level), depth + 1, level)
                continue
            if n == 0:
                if name == 'true': frame = succ; continue
                if name == 'fail' or name == 'false': frame = None; continue
                if name == '!':
                    del cps[cutb:]
                    frame = succ
                    continue
            if n == 2 and name == ';':
                c = deref(args[0])
                if type(c) is Struct and c.name == '->' and len(c.args) == 2:
                    h = len(cps)
                    cps.append((GOALS, len(trail), (args[1], cutb, nxt, depth, level)))
                    then = (c.args[1], cutb, nxt, depth, level)
                    frame = (c.args[0], h + 1, ((_CUT, h), 0, then, depth + 1, level), depth + 2, level)
                else:
                    cps.append((GOALS, len(trail), (args[1], cutb, nxt, depth, level)))
                    frame = (args[0], cutb, nxt, depth, level)
                continue
            if n == 2 and name == '->':
                h = len(cps)
                cps.append((GOALS, len(trail), (_FAIL, cutb, None, depth, level)))
                frame = (args[0], h + 1, ((_CUT, h), 0, (args[1], cutb, nxt, depth, level), depth + 1, level), depth + 2, level)
                continue
            if n == 1 and name == '\\+':
                h = len(cps)
                cps.append((GOALS, len(trail), succ))
                frame = (args[0], h + 1, ((_CUT, h), 0, (_FAIL, 0, None, depth, level), depth + 1, level), depth + 2, level)
                continue
            if name == 'call' and 1 <= n <= 8:
                g = deref(args[0])
                if n > 1:
                    if type(g) is Atom: g = Struct(g.name, args[1:])
                    elif type(g) is Struct: g = Struct(g.name, g.args + args[1:])
                if type(g) is Var: raise PlogicError('instantiation_error', 'call/N: goal is an unbound variable')
                if type(g) not in (Atom, Struct): raise PlogicError('type_error', f'call/N: `{fmt(g)}` is not callable', expected='callable', culprit=fmt(g))
                frame = (g, len(cps), nxt, depth, level)
                continue
            if n == 3 and name == 'findall':
                h = len(cps)
                results = []
                cps.append((FINDALL, len(trail), results, args[2], nxt))
                frame = (args[1], h + 1, ((_COLLECT, results, args[0]), 0, None, depth + 1, level), depth + 1, level)
                continue
            key = (name, n)
            # ---- user predicates ----
            clauses = self.lookup(name, n)
            if clauses is not None:
                if tracing:
                    self.event('call', goal, level)
                    cps.append((TRACEFAIL, len(trail), goal, level))
                frame = self.try_clauses(goal, clauses, 0, nxt, level)
                continue
            # ---- builtins ----
            fn = DET.get(key)
            if fn is not None:
                if tracing: self.event('call', goal, level)
                try: ok = fn(self, args)
                except PlogicError as e:
                    e.info.setdefault('predicate', f'{name}/{n}')
                    raise
                if tracing: self.event('exit' if ok else 'fail', goal, level)
                frame = succ if ok else None
                continue
            fn = NONDET.get(key) or self.eng.pyfns.get(key)
            if fn is not None:
                if tracing: self.event('call', goal, level)
                try: frame = self.call_nondet(fn, goal, None, nxt, level)
                except PlogicError as e:
                    e.info.setdefault('predicate', f'{name}/{n}')
                    raise
                continue
            raise self.eng.existence_error(name, n)


def _depth(frame):
    return 0 if frame is None else frame[3]


_SUCCESS = object()
