"""SLD resolution with explicit stacks: no Python recursion per proof step.

The continuation is an immutable linked list of frames
`(goal, cut_barrier, next, depth, level)`:

- `cut_barrier` is the choicepoint-stack height that `!` in this goal cuts back to.
- `depth` is the length of the continuation, so a last call doesn't grow it.
- `level` is the call-nesting level, which traces report.

Choicepoints save a frame pointer and the trail height. `if-then-else`, `\\+`,
`call/N`, `findall/3` and `catch/3` reduce to stack heights and markers, so they
need no sub-solver.

A predicate's clauses live in a `Pred`, which only ever grows in place (`assertz`).
A call snapshots the clause count, so clauses added later are not seen by it: the
ISO logical update view. `asserta` and `retract` build a new `Pred` instead.
"""
import math
from .terms import Atom, String, Var, Struct, Arg, NIL, TRUE, mklist, deref, indicator, copy_term, term_map
from .store import Trail, unify
from .errors import PlogicError, LimitExceeded, Thrown, error_term
from .builtins import DET, NONDET
from .writer import fmt
from .tabling import abandon

__all__ = ['PStruct', 'StoredClause', 'Pred', 'compile_clause', 'instantiate', 'unify_head', 'clause_body', 'Machine', 'CONTROL']

CLAUSES, GOALS, REDO, FINDALL, TRACEFAIL, CATCH = range(6)
CONTROL = {(',', 2), (';', 2), ('->', 2), ('\\+', 1), ('!', 0), ('true', 0), ('fail', 0), ('false', 0),
           ('findall', 3), ('catch', 3), ('throw', 1)} | {('call', n) for n in range(1, 9)}
_FAIL, _CUT, _COLLECT, _EXIT, _CATCHEXIT = Atom('fail'), '$cut', '$collect', '$exit', '$catchexit'


class PStruct(Struct):
    "A compound term in a stored clause that contains clause variables (`Arg`s)."
    __slots__ = ()


class StoredClause:
    __slots__ = ('head', 'body', 'nvars', 'key', 'line', 'text')
    def __init__(self, head, body, nvars, key, line, text):
        self.head, self.body, self.nvars, self.key, self.line, self.text = head, body, nvars, key, line, text


class Pred:
    """The clauses of one predicate, with a hash index on the first argument.

    `idx` maps a first-argument key to the positions of the clauses with that key.
    It is used only while no clause has a variable first argument (`nvar == 0`).
    """
    __slots__ = ('clauses', 'idx', 'nvar', 'dynamic')

    def __init__(self, clauses=(), dynamic=False):
        self.clauses, self.idx, self.nvar, self.dynamic = [], {}, 0, dynamic
        for c in clauses: self.add(c)

    def add(self, c):
        k = c.key
        if k is None: self.nvar += 1
        else: self.idx.setdefault((type(k), k), []).append(len(self.clauses))
        self.clauses.append(c)

    def without(self, c):
        "A new `Pred` without clause `c` (running calls keep their snapshot of this one)."
        return Pred([x for x in self.clauses if x is not c], self.dynamic)


def clause_body(c, vs):
    "The body of stored clause `c` as a term (`true` for a fact)."
    if not c.body: return TRUE
    t = instantiate(c.body[-1], vs)
    for g in reversed(c.body[:-1]): t = Struct(',', (instantiate(g, vs), t))
    return t


_NOPOS = ()


def _arg_key(t):
    "Indexing key of a first argument: None for a variable."
    t = deref(t)
    tt = type(t)
    if tt is Var or tt is Arg: return None
    if tt is Struct or tt is PStruct: return (t.name, len(t.args))
    if tt is float and t != t: return _NAN  # every NaN gets one key (NaN unifies with NaN)
    if tt is String: return ('$string', str(t))  # not the same key as an atom or another str
    return t


_NAN = object()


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
        elif type(t) is not tp: return False
        elif t != p:
            if not (tp is float and t != t and p != p): return False  # NaN = NaN, as in unify
        elif tp is float and t == 0 and math.copysign(1.0, t) != math.copysign(1.0, p): return False  # -0.0 \= 0.0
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

    def call_pred(self, goal, pred, nxt, level):
        "Resolve `goal` against a snapshot of `pred`, using the first-argument index when it applies."
        seq = None
        if pred.nvar == 0 and type(goal) is Struct:
            key = _arg_key(goal.args[0])
            if key is not None: seq = pred.idx.get((type(key), key), _NOPOS)
        return self.try_clauses(goal, pred.clauses, seq, 0, len(pred.clauses), nxt, level)

    def try_clauses(self, goal, clauses, seq, i, n, nxt, level):
        """Resolve `goal` against the first `n` clauses, from candidate `i`; return the body frame, or None.

        With `seq` (index positions) the candidates are `clauses[seq[i]]`; otherwise `clauses[i]`,
        filtered by first-argument key.
        """
        args = goal.args if type(goal) is Struct else ()
        if seq is None:
            key = _arg_key(args[0]) if args else None
            def cand(j):
                if key is None:
                    return j if j < n else None
                while j < n:
                    k = clauses[j].key
                    if k is None or k == key and type(k) is type(key): return j
                    j += 1
                return None
        else:
            ns = len(seq)
            def cand(j): return j if j < ns and seq[j] < n else None
        i = cand(i)
        trail, cps = self.trail, self.cps
        while i is not None:
            j = cand(i + 1)
            h = len(cps)
            if j is not None: cps.append((CLAUSES, len(trail), goal, clauses, seq, j, n, nxt, level))
            mark = len(trail)
            c = clauses[i] if seq is None else clauses[seq[i]]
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
                _, _, goal, clauses, seq, j, n, nxt, level = cp
                if self.trace is not None: self.event('redo', goal, level)
                f = self.try_clauses(goal, clauses, seq, j, n, nxt, level)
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
            # CATCH: nothing to resume; the catch frame is simply gone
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
        "Yield once per solution. Errors caught by an active `catch/3` resume at its recovery goal."
        frame = (self.goal, 0, None, 1, 1)
        while True:
            try:
                yield from self._run(frame)
                return
            except LimitExceeded: raise
            except PlogicError as e:
                frame = self.recover(e)
                if frame is None: raise

    def recover(self, e):
        """Find the innermost active `catch/3` whose catcher unifies with the ball for `e`.

        Returns the frame of its recovery goal, or None (then `e` is the query's error).
        A catch is active while its goal runs: on exit its flag is bound (undone on backtracking).
        """
        cps, trail = self.cps, self.trail
        ball = None
        for i in range(len(cps) - 1, -1, -1):
            cp = cps[i]
            if cp[0] != CATCH or type(deref(cp[7])) is not Var: continue
            if ball is None: ball = copy_term(error_term(e))  # copy before undoing bindings
            del cps[i:]
            trail.undo(cp[1])
            if getattr(self, 'tables', None) is not None: abandon(self, i)
            mark = len(trail)
            if self.unify(cp[2], ball):
                if self.trace is not None: self.event('exception', ball, cp[6])
                return (cp[3], len(cps), cp[4], cp[5], cp[6])
            trail.undo(mark)
        return None

    def _run(self, frame):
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
                elif op == _CATCHEXIT:
                    h, flag = goal[1], goal[2]
                    if len(cps) == h + 1 and cps[h][0] == CATCH and cps[h][7] is flag: del cps[h:]  # deterministic exit
                    else: trail.bind(flag, TRUE)  # goal left choicepoints: deactivate until backtracked into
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
            else: raise PlogicError('type_error', f'goal `{fmt(goal)}` is not callable', Struct('type_error', (Atom('callable'), goal)),
                                    expected='callable', culprit=fmt(goal))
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
                if type(g) not in (Atom, Struct):
                    raise PlogicError('type_error', f'call/N: `{fmt(g)}` is not callable', Struct('type_error', (Atom('callable'), g)),
                                      expected='callable', culprit=fmt(g))
                frame = (g, len(cps), nxt, depth, level)
                continue
            if n == 3 and name == 'findall':
                h = len(cps)
                results = []
                cps.append((FINDALL, len(trail), results, args[2], nxt))
                frame = (args[1], h + 1, ((_COLLECT, results, args[0]), 0, None, depth + 1, level), depth + 1, level)
                continue
            if n == 3 and name == 'catch':
                h = len(cps)
                flag = Var()
                cps.append((CATCH, len(trail), args[1], args[2], nxt, depth, level, flag))
                frame = (args[0], h + 1, ((_CATCHEXIT, h, flag), 0, nxt, depth + 1, level), depth + 1, level)
                continue
            if n == 1 and name == 'throw':
                ball = deref(args[0])
                if type(ball) is Var: raise PlogicError('instantiation_error', 'throw/1: the ball is an unbound variable', predicate='throw/1')
                raise Thrown(copy_term(ball))
            key = (name, n)
            # ---- user predicates ----
            pred = self.lookup(name, n)
            if pred is not None:
                if tracing:
                    self.event('call', goal, level)
                    cps.append((TRACEFAIL, len(trail), goal, level))
                frame = self.call_pred(goal, pred, nxt, level)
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
