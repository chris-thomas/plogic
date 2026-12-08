"""Compare the Rust port with the Python engine.

`--part syntax` compares the reader and writer (`fmt(read_term(q))`, `read_program`) on every
conformance query and program, difftest's random terms, and random corruptions of them, so syntax
errors are compared too. `--part engine` compares whole `check()` results (status, solutions, error
dicts, step counts, and traces with `--trace`) on the conformance cases and difftest's programs.
`--part datalog` compares Datalog mode: `check()` with traces, `query()`, `explain`, `follows` and
a second consult, on the conformance cases, difftest's Datalog bank and random rules (`dl_case`).

    python tools/compare_rust.py [--part syntax|engine|datalog] [--n 3000] [--seed 1] [--trace]
"""
import argparse, random, sys, tomllib
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import plogic_rs
from plogic.reader import read_term, read_program
from plogic.writer import fmt
from plogic.errors import PlogicError

KEYS = ('category', 'message', 'line', 'col', 'clause')


def py_term(q):
    try: return fmt(read_term(q))
    except PlogicError as e: return {k: v for k, v in e.to_dict().items() if k in KEYS}
    except RecursionError: return {'category': 'resource_error'}


def py_prog(p):
    try: return [(fmt(c.term), c.line, c.text) for c in read_program(p)]
    except PlogicError as e: return {k: v for k, v in e.to_dict().items() if k in KEYS}
    except RecursionError: return {'category': 'resource_error'}


def rs(f, x):
    r = f(x)
    return {k: v for k, v in r.items() if k in KEYS} if isinstance(r, dict) else r


def corrupt(r, s):
    if not s: return s
    i = r.randrange(len(s) + 1)
    k = r.random()
    if k < 0.4: return s[:i] + r.choice("()[]{},.|'\"`0x_ \n%/*\\-+aZ") + s[i:]
    if k < 0.7: return s[:i] + s[i + 1:]
    return s[:i]


def engine_cases(n, seed):
    import difftest
    cases = []
    for f in sorted(Path('tests/conformance').glob('*.toml')):
        for c in tomllib.loads(f.read_text(encoding='utf-8'))['case']:
            if 'prolog' in c['modes']: cases.append((c['program'], c['query'], c.get('options', {}).get('max_solutions')))
    kinds = sorted(k for k in difftest.GENERATORS if k != 'datalog')
    for c in difftest.make_cases(n, seed, kinds):
        cases.append((c['program'], c['query'], difftest._max(c)))
    return cases


def compare_engines(a):
    from plogic.engine import Engine, DEFAULTS
    bad = 0
    cases = engine_cases(a.n, a.seed)
    for prog, q, ms in cases:
        py = Engine('prolog', max_steps=200_000)
        rs = plogic_rs.Engine(max_steps=200_000, max_depth=DEFAULTS['max_depth'], max_trace_events=2_000)
        rp, rr = py.consult(prog).to_dict(), rs.consult(prog)
        if rr is None: rr = dict(status='ok', solutions=[], error=None, steps=0)
        else: rr = dict(status='error', solutions=[], error=rr, steps=0)
        if rp == rr and rp['status'] == 'ok':
            rp = py.check(q, max_solutions=ms, trace=a.trace, max_trace_events=2_000).to_dict()
            rr = rs.check(q, ms, a.trace, None, None, 2_000)
        if rp != rr:
            bad += 1
            if bad <= 10:
                print(f'program: {prog!r}\nquery: {q!r}')
                for k in rp:
                    if rp.get(k) != rr.get(k): print(f'   {k}\n     py: {rp.get(k)!r}\n     rs: {rr.get(k)!r}'[:1500])
    print(f'{len(cases)} cases, {bad} differ')
    return 1 if bad else 0


DL_HABITS = ['length(L, 2)', 'N is X + 1', 'nl', 'p0(f(X))', 'w(X, 1.5)', 'p0([a])', '(p0(X) ; p1(X))', 'not(p0(X))',
             '\\+ (p0(X), p1(X))', 'X @< Y', 'between(1, 3, X)', '(p0(X) -> p1(X) ; true)', 'call(p0(X))', 'true',
             'X =:= 1', 'member(X, [a])', '\\+ X = a', 'findall(X, p0(X), L)', 'atom(X)']


def dl_case(r):
    "A random Datalog program and query over n/1, e/2, w/2 and derived p0..p3."
    consts = ['a', 'b', 'c', 'd', '1', '2', '3']
    nodes = consts[:r.randint(2, 4)]
    prog = [f'n({x}).' for x in nodes]
    prog += [f'e({r.choice(nodes)}, {r.choice(nodes)}).' for _ in range(r.randint(1, 12))]
    prog += [f'w({r.choice(nodes)}, {r.randint(0, 4)}).' for _ in range(r.randint(0, 4))]
    if r.random() < 0.05: prog.append(r.choice(['n(_).', 'e(a, X).', 'w(a, 2.0).', 'n([]).', 'n("s").', 'e(a, f(b)).', 'n(-3).', 'n(99999999999999999999).']))
    ar = {f'p{i}': r.randint(0, 2) for i in range(4)}
    preds = [('n', 1), ('e', 2), ('w', 2)] + list(ar.items())
    vs = ['X', 'Y', 'Z']
    def term(anon=False, pool=None):
        k = r.random()
        if anon and k < 0.15: return '_'
        if pool and k < 0.97: return r.choice(pool) if k < 0.8 else r.choice(consts)
        return r.choice(vs) if k < 0.75 else r.choice(consts)
    def atom(name, n, anon=False, pool=None):
        return name if n == 0 else f'{name}({", ".join(term(anon, pool) for _ in range(n))})'
    for _ in range(r.randint(1, 8)):
        h, n = r.choice(list(ar.items()))
        body, bound = [], []
        for i in range(r.randint(1, 4)):
            k = 0 if i == 0 and r.random() < 0.95 else r.random()
            if k < 0.6:
                body.append(atom(*r.choice(preds)))
                bound += [v for v in vs if v in body[-1]]
            elif k < 0.75: body.append('\\+ ' + atom(*r.choice(preds), anon=True, pool=bound))
            elif k < 0.97: body.append(f'{term(pool=bound)} {r.choice(["=", "\\=", "==", "\\==", "<", ">", "=<", ">="])} {term(pool=bound)}')
            else: body.append(r.choice(DL_HABITS))
        head = atom(h, n) if r.random() < 0.03 or not bound else h if n == 0 else f'{h}({", ".join(r.choice(bound + consts[:1]) for _ in range(n))})'
        prog.append(f'{head} :- {", ".join(body)}.')
    if r.random() < 0.05: prog.append(r.choice([':- table p0/1.', ':- table p0/1, p1/2.', ':- dynamic p0/1.', ':- table foo.', '?- p0(X).']))
    r.shuffle(prog)
    q = ', '.join(atom(*r.choice(preds)) for _ in range(r.randint(1, 2)))
    if r.random() < 0.2: q += ', ' + r.choice(['\\+ e(X, X)', 'X \\= Y', 'X < 3', 'X = a', 'Y = X', r.choice(DL_HABITS)])
    return '\n'.join(prog), q


def dl_cases(n, seed):
    import difftest
    cases = []
    for f in sorted(Path('tests/conformance').glob('*.toml')):
        for c in tomllib.loads(f.read_text(encoding='utf-8'))['case']:
            if 'datalog' in c['modes']: cases.append((c['program'], c['query']))
    cases += [(c['program'], c['query']) for c in difftest.make_cases(n // 3, seed, ['datalog'])]
    from plogic.engine import Engine
    r = random.Random(f'dl{seed}')
    for i in range(n):
        for _ in range(30):  # three in four cases load and run cleanly in the Python engine; the rest are as generated
            c = dl_case(r)
            if i % 4 == 0: break
            e = Engine('datalog', max_steps=50_000)
            if e.consult(c[0]).status == 'ok' and (e.check(c[1]).error or {}).get('category') != 'existence_error': break
        cases.append(c)
    cases += [(corrupt(r, p), q) if r.random() < 0.5 else (p, corrupt(r, q)) for p, q in r.sample(cases, len(cases) // 10)]
    return cases


def dl_run(eng, calls):
    "Run `calls` on a Datalog engine; each result, or the exception it raised, as comparable data."
    out = []
    for f, *args in calls:
        try:
            x = getattr(eng, f)(*args)
            if f == 'query': x = [{k: fmt(v) for k, v in s.items()} for s in x]
            elif hasattr(x, 'to_dict'): x = x.to_dict()
            out.append(x)
        except Exception as e:
            out.append((type(e).__name__, getattr(e, 'result', None) and e.result.to_dict(), str(e)))
    return out


def compare_datalog(a):
    import os
    from plogic.engine import Engine
    bad = 0
    cases = dl_cases(a.n, a.seed)
    r = random.Random(f'facts{a.seed}')
    for prog, q in cases:
        ref = Engine('datalog', max_steps=50_000, max_trace_events=500)
        res = ref.check(q, trace=True)
        facts = [f'{k}({v})' for s in res.solutions for k, v in [('p0', s.get('X', 'a')), ('n', s.get('X', 'a'))]]
        facts += [f'{p}({", ".join(r.choice("abc12") for _ in range(k))})' if k else p
                  for p, k in r.sample([('n', 1), ('e', 2), ('w', 2), ('p0', 1), ('p1', 2), ('p2', 0), ('p3', 1)], 3)]
        facts += [r.choice(['p0(X)', 'f(', '3', 'e(a, 1.5)', '"s"'])]
        calls = [('consult', prog), ('check', q, None, True), ('query', q)]
        calls += [('explain', f) for f in facts] + [('follows', f, facts[:r.randint(0, 3)]) for f in facts[:4]]
        calls += [('consult', r.choice(['p0(a).', 'e(a, z). e(z, a).', 'n(q).', 'p0(X) :- n(X), \\+ p0(X).', 'e(a b).'])), ('check', q, 3, True)]
        got = {}
        for backend in ('python', 'rust'):
            if backend == 'rust': os.environ['PLOGIC_BACKEND'] = 'rust'
            else: os.environ.pop('PLOGIC_BACKEND', None)
            got[backend] = dl_run(Engine('datalog', max_steps=50_000, max_trace_events=500), calls)
        os.environ.pop('PLOGIC_BACKEND', None)
        if got['python'] != got['rust']:
            bad += 1
            if bad <= 10:
                print(f'program: {prog!r}\nquery: {q!r}')
                for c, p, s in zip(calls, got['python'], got['rust']):
                    if p != s: print(f'   {c[0]}{c[1:]!r}\n     py: {p!r}\n     rs: {s!r}'[:1500])
    print(f'{len(cases)} cases, {bad} differ')
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--part', default='syntax', choices=['syntax', 'engine', 'datalog'])
    ap.add_argument('--n', type=int, default=3000)
    ap.add_argument('--seed', default='1')
    ap.add_argument('--trace', action='store_true')
    a = ap.parse_args()
    if a.part == 'engine': return compare_engines(a)
    if a.part == 'datalog': return compare_datalog(a)
    import difftest
    queries, progs = [], []
    for f in sorted(Path('tests/conformance').glob('*.toml')):
        for c in tomllib.loads(f.read_text(encoding='utf-8'))['case']:
            queries.append(c['query']); progs.append(c['program'])
    for c in difftest.make_cases(a.n, a.seed, ['terms', 'unify', 'arith', 'strings', 'atoms', 'control']):
        queries.append(c['query']); progs.append(c['program'])
    r = random.Random(a.seed)
    queries += [corrupt(r, q) for q in queries]
    progs += [corrupt(r, p) for p in progs if p]
    bad = 0
    for kind, items, pf, rf in (('query', queries, py_term, plogic_rs.roundtrip), ('program', progs, py_prog, plogic_rs.read_program)):
        for x in items:
            p, q = pf(x), rs(rf, x)
            if p != q:
                bad += 1
                if bad <= 12: print(f'{kind}: {x!r}\n   py: {p!r}\n   rs: {q!r}')
    print(f'{len(queries)} queries, {len(progs)} programs, {bad} differ')
    return 1 if bad else 0


if __name__ == '__main__': sys.exit(main())
