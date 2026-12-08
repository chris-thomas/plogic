"""Differential testing against SWI-Prolog: random programs and queries through both engines.

    python tools/difftest.py --n 2000 --seed 1                 # all kinds; report mismatches
    python tools/difftest.py --n 500 --kinds arith lists       # some kinds
    python tools/difftest.py --replay runs/diff.jsonl          # re-run saved mismatches after a fix
    python tools/difftest.py --n 3000 --emit tests/conformance/generated.toml --per-kind 40

Each case is generated from its own seed, so `--seed S --only I` reproduces case I exactly.
Both engines stop after 20 solutions (Prolog mode; Datalog cases compare every answer). A case where either engine hits its budget is not
compared (`limit` outcomes are counted, not reported). Everything else must agree exactly:
status, error category and the solutions (in order for Prolog, as a set for Datalog).

SWI-Prolog runs `tools/difftest_driver.pl` with its default flags (`"..."` is a string); Datalog cases run
there with `:- table` on every rule head, which gives the same least model.
"""
import argparse, json, os, random, re, subprocess, sys, time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from plogic import check  # noqa: E402
from plogic.terms import Atom, String, Var, Struct, mklist  # noqa: E402
from plogic.writer import fmt  # noqa: E402

DRIVER = Path(__file__).with_name('difftest_driver.pl')
MAX_SOLUTIONS, MAX_DATALOG, PLOGIC_STEPS = 20, 10_000, 500_000  # Datalog answers are unordered: compare all


# ---------- term helpers ----------

def S(name, *args): return Struct(name, tuple(args))
def A(name): return Atom(name)
def conj(goals):
    t = goals[-1]
    for g in reversed(goals[:-1]): t = S(',', g, t)
    return t
def text(t): return fmt(t, varnames=True)
def clause(head, body=None): return text(head if not body else S(':-', head, conj(body))) + '.'


class Gen:
    "Random terms over a small vocabulary, with named variables."
    # No atoms that sort before `[`: SWI 7 orders `[]` before every atom, plogic (ISO) as the atom '[]' (see NOTES.md).
    ATOMS = ['a', 'b', 'c', 'foo', 'q x', 'é']
    INTS = [0, 1, 2, 3, -1, -7, 12, 2**64 + 3, -(2**70)]
    FLOATS = [0.5, -2.5, 3.0, 1.0e20, 1.5e-7, 0.1, -0.0]

    def __init__(self, r): self.r, self.vars = r, {}

    def var(self, name):
        v = self.vars.get(name)
        if v is None: v = self.vars[name] = Var(name)
        return v

    def atom(self): return A(self.r.choice(self.ATOMS))
    def num(self): return self.r.choice(self.INTS) if self.r.random() < 0.7 else self.r.choice(self.FLOATS)
    def small_int(self, lo=-3, hi=6): return self.r.randint(lo, hi)

    def term(self, depth, varnames=(), ground=False):
        r = self.r
        if depth <= 0 or r.random() < 0.35:
            k = r.random()
            if not ground and varnames and k < 0.35: return self.var(r.choice(varnames))
            return self.atom() if k < 0.7 else self.num()
        k = r.random()
        if k < 0.25: return mklist([self.term(depth - 1, varnames, ground) for _ in range(r.randint(0, 3))],
                                   self.var(r.choice(varnames)) if varnames and not ground and r.random() < 0.2 else A('[]'))
        if k < 0.4: return S('-', self.term(depth - 1, varnames, ground), self.term(depth - 1, varnames, ground))
        name, n = r.choice([('f', 1), ('g', 2), ('h', 3), ('f', 2)])
        return S(name, *[self.term(depth - 1, varnames, ground) for _ in range(n)])

    def linear(self, depth, pool):
        "A term in which each variable of `pool` occurs at most once (so unifying two such terms is acyclic)."
        pool = list(pool)
        def walk(d):
            r = self.r
            if d <= 0 or r.random() < 0.35:
                if pool and r.random() < 0.4: return self.var(pool.pop(r.randrange(len(pool))))
                return self.atom() if r.random() < 0.7 else self.num()
            if r.random() < 0.3: return mklist([walk(d - 1) for _ in range(r.randint(0, 3))])
            name, n = r.choice([('f', 1), ('g', 2), ('h', 3)])
            return S(name, *[walk(d - 1) for _ in range(n)])
        return walk(depth)


# ---------- generators: each returns (mode, program, query, tabled) ----------

def gen_unify(r):
    g, goals = Gen(r), []
    for i in range(r.randint(1, 3)):
        k = r.random()
        if k < 0.55:
            if r.random() < 0.5:
                left, right = g.term(3, [f'X{i}', f'Y{i}']), g.term(3, ground=True)
            else:
                left, right = g.linear(3, [f'X{i}', f'Y{i}']), g.linear(3, [f'Z{i}', f'W{i}'])
            if r.random() < 0.5: left, right = right, left
            goals.append(S(r.choice(['=', '=', '\\=', '==', '\\==']), left, right))
        elif k < 0.75:
            goals.append(S(r.choice(['@<', '@>', '@=<', '@>=', '==']), g.term(2, ground=True), g.term(2, ground=True)))
        elif k < 0.85:
            goals.append(S('compare', g.var(f'O{i}'), g.term(2, ground=True), g.term(2, ground=True)))
        else:
            items = mklist([g.term(2, ground=True) for _ in range(r.randint(0, 5))])
            goals.append(S(r.choice(['msort', 'sort']), items, g.var(f'L{i}')))
    return 'prolog', '', text(conj(goals)), []


ARITH_BIN = ['+', '-', '*', '/', '//', 'mod', 'rem', 'min', 'max', '**', '^', 'gcd']
ARITH_UN = ['-', 'abs', 'sign', 'truncate', 'float', 'integer', 'msb']


def gen_arith(r):
    g = Gen(r)
    def expr(d, bound):
        if d <= 0 or r.random() < 0.3:
            k = r.random()
            if bound and k < 0.2: return g.var(r.choice(bound))
            if k < 0.75: return g.small_int(-6, 9)
            return g.num()
        if r.random() < 0.25: return S(r.choice(ARITH_UN), expr(d - 1, bound))
        op = r.choice(ARITH_BIN)
        if op in ('**', '^'): return S(op, expr(d - 1, bound), r.choice([0, 1, 2, 3, 5, -1, -2, 0.5, 2.0]))
        return S(op, expr(d - 1, bound), expr(d - 1, bound))
    goals, bound = [], []
    for i in range(r.randint(1, 3)):
        k = r.random()
        if k < 0.55:
            v = f'X{i}'
            goals.append(S('is', g.var(v), expr(3, bound))); bound.append(v)
        elif k < 0.85:
            goals.append(S(r.choice(['<', '>', '=<', '>=', '=:=', '=\\=']), expr(2, bound), expr(2, bound)))
        elif k < 0.95:
            goals.append(S('succ', g.var(f'S{i}'), g.small_int(-1, 5)) if r.random() < 0.5 else S('succ', g.small_int(-1, 5), g.var(f'S{i}')))
        else:
            goals.append(S('is', g.var(f'U{i}'), S('+', g.var('Unbound'), 1)))
    return 'prolog', '', text(conj(goals)), []


def gen_control(r):
    g = Gen(r)
    consts = [A('a'), A('b'), A('c'), 1, 2]
    prog = []
    for c in r.sample(consts, r.randint(2, 4)): prog.append(clause(S('p', c)))
    for _ in range(r.randint(2, 4)): prog.append(clause(S('q', r.choice(consts), r.choice(consts))))
    V = lambda: g.var(r.choice(['X', 'Y', 'Z'])) if r.random() < 0.75 else r.choice(consts)
    def goal(d):
        k = r.random()
        if d > 0 and k < 0.12: return S(';', S('->', goal(d - 1), goal(d - 1)), goal(d - 1))
        if d > 0 and k < 0.18: return S('->', goal(d - 1), goal(d - 1))
        if d > 0 and k < 0.25: return S(';', goal(d - 1), goal(d - 1))
        if d > 0 and k < 0.32: return S('\\+', goal(d - 1))
        if d > 0 and k < 0.36: return S('call', goal(d - 1))
        if d > 0 and k < 0.41: return S('findall', g.var('X'), goal(d - 1), g.var('L'))
        return r.choice([
            lambda: S('p', V()), lambda: S('p', V()), lambda: S('q', V(), V()), lambda: A('!'), lambda: A('!'),
            lambda: S('=', V(), r.choice(consts)), lambda: S('\\=', V(), r.choice(consts)), lambda: S('==', V(), V()),
            lambda: A('true'), lambda: A('fail'), lambda: S('between', 1, 3, V()), lambda: S('atom', V()),
            lambda: S('integer', V()), lambda: S('var', V()), lambda: S('atom_length', V(), g.var('N')),
        ])()
    for _ in range(r.randint(1, 3)):
        head = S('r', g.var('X') if r.random() < 0.8 else r.choice(consts))
        prog.append(clause(head, [goal(2) for _ in range(r.randint(1, 3))]))
    has_s = r.random() < 0.4
    if has_s: prog.append(clause(S('s', g.var('X')), [S('r', g.var('X')), A('!')]))
    q = r.choice([
        lambda: S('r', g.var('A')), lambda: conj([S('r', g.var('A')), S('p', g.var('A'))]),
        lambda: S('\\+', S('r', A('a'))), lambda: S('findall', g.var('A'), S('r', g.var('A')), g.var('L')),
        lambda: S(';', S('->', S('r', g.var('A')), A('true')), S('=', g.var('A'), A('none'))),
        lambda: S('s' if has_s else 'r', g.var('A')),
        lambda: conj([S('r', g.var('A')), A('!')]),
    ])()
    return 'prolog', '\n'.join(prog), text(q), []


def _items(t):
    out = []
    while type(t) is Struct and t.name == '.': out.append(t.args[0]); t = t.args[1]
    return out


def gen_lists(r):
    g = Gen(r)
    elems = [1, 2, 3, A('a'), A('b'), 0, -4]
    lst = lambda n=None: mklist([r.choice(elems) for _ in range(r.randint(0, 4) if n is None else n)])
    def partial():
        items = [g.var(f'E{i}') if r.random() < 0.3 else r.choice(elems) for i in range(r.randint(0, 3))]
        return mklist(items, g.var('T') if r.random() < 0.4 else A('[]'))
    ints = lambda: mklist([r.choice([1, 2, 3, 0, -4, 7, 2.5]) for _ in range(r.randint(0, 4))])
    L, X, Y, N = (g.var(n) for n in 'LXYN')
    k = r.randrange(16)
    if k == 0:
        a, b = lst(), lst(); c = mklist([*_items(a), *_items(b)])
        args = [a, b, c]
        for i in r.sample(range(3), r.randint(1, 2)): args[i] = g.var('ABC'[i])
        q = S('append', *args)
    elif k == 1: q = S('member', X, lst()) if r.random() < 0.6 else S('member', r.choice(elems), partial())
    elif k == 2: q = S('memberchk', r.choice([X, r.choice(elems)]), partial())
    elif k == 3: q = S('reverse', lst(), L) if r.random() < 0.7 else S('reverse', partial(), lst())
    elif k == 4: q = S(r.choice(['nth0', 'nth1']), r.choice([X, r.randint(-1, 4)]), lst(), r.choice([Y, r.choice(elems)]))
    elif k == 5: q = S('last', partial(), X)
    elif k == 6:
        q = r.choice([S('length', partial(), N), S('length', L, r.randint(0, 3)), S('length', L, N), S('length', lst(), N)])
    elif k == 7: q = S(r.choice(['msort', 'sort']), partial() if r.random() < 0.2 else lst(), L)
    elif k == 8: q = S(r.choice(['sum_list', 'max_list', 'min_list']), ints(), X)
    elif k == 9: q = S(r.choice(['include', 'exclude']), A('even'), ints(), L)
    elif k == 10: q = S('maplist', A('succ'), r.choice([lst(), mklist([g.var('P'), 2])]), L)
    elif k == 11: q = S('foldl', A('add'), ints(), 0, X)
    elif k == 12: q = conj([S('append', X, Y, lst()), S('length', X, N)])
    elif k == 13: q = S('findall', X, S('member', X, lst()), L)
    elif k == 14: q = conj([S('msort', lst(), L), S('last', L, X)])
    else: q = S('maplist', A('pair'), lst(3), lst(3), L)
    prog = '\n'.join([clause(S('even', X), [S('=:=', S('mod', X, 2), 0)]),
                      clause(S('add', X, Y, N), [S('is', N, S('+', Y, X))]),
                      clause(S('pair', X, Y, S('-', X, Y)))])
    return 'prolog', prog, text(q), []


DL_RULES = {
    'r_left': ['r(X, Y) :- e(X, Y).', 'r(X, Y) :- r(X, Z), e(Z, Y).'],
    'r_right': ['r(X, Y) :- e(X, Y).', 'r(X, Y) :- e(X, Z), r(Z, Y).'],
    'r_double': ['r(X, Y) :- e(X, Y).', 'r(X, Y) :- r(X, Z), r(Z, Y).'],
    'sym': ['sym(X, Y) :- e(X, Y).', 'sym(X, Y) :- e(Y, X).'],
    'nr': ['nr(X, Y) :- n(X), n(Y), \\+ r(X, Y).'],
    'cyc': ['cyc(X) :- r(X, X).'],
    'heavy': ['heavy(X) :- w(X, W), W > 3.'],
    'sg': ['sg(X, Y) :- e(P, X), e(P, Y), X \\= Y.'],
    'src': ['hasin(X) :- e(_, X).', 'src(X) :- n(X), \\+ hasin(X).'],
    'lt': ['lt(X, Y) :- w(X, A), w(Y, B), A < B.'],
    'reach_w': ['rw(X, W) :- r(X, Y), w(Y, W), W >= 2.'],
    'same': ['same(X) :- e(X, Y), X = Y.'],
}
DL_NEEDS_R = {'nr', 'cyc', 'reach_w'}
DL_HEADS = {'r': 2, 'sym': 2, 'nr': 2, 'cyc': 1, 'heavy': 1, 'sg': 2, 'hasin': 1, 'src': 1, 'lt': 2, 'rw': 2, 'same': 1}


def gen_datalog(r):
    nodes = list('abcdef')[:r.randint(3, 6)]
    prog = [f'n({x}).' for x in nodes]
    prog += [f'e({r.choice(nodes)}, {r.choice(nodes)}).' for _ in range(r.randint(3, 9))]
    prog += [f'w({x}, {r.randint(0, 6)}).' for x in r.sample(nodes, r.randint(1, len(nodes)))]
    picks = r.sample(list(DL_RULES), r.randint(1, 4))
    if any(p in DL_NEEDS_R for p in picks) and not any(p.startswith('r_') for p in picks):
        picks.append(r.choice(['r_left', 'r_right', 'r_double']))
    rs = [p for p in picks if p.startswith('r_')]
    picks = [p for p in picks if not p.startswith('r_')] + rs[:1]
    for p in picks: prog += DL_RULES[p]
    heads = sorted({re.match(r'(\w+)\(', c).group(1) for p in picks for c in DL_RULES[p]})
    h = r.choice(heads)
    args = [r.choice(nodes) if r.random() < 0.3 else ['X', 'Y'][i] for i in range(DL_HEADS[h])]
    q = f'{h}({", ".join(args)})'
    if r.random() < 0.2 and 'X' in args: q = f'{q}, \\+ e(X, X)'
    return 'datalog', '\n'.join(prog), q, [f'{x}/{DL_HEADS[x]}' for x in heads]


TB_RULES = {  # Prolog-only tabled programs, beyond the Datalog bank
    'fib': (['fib(0, 0).', 'fib(1, 1).', 'fib(N, F) :- N > 1, A is N - 1, B is N - 2, fib(A, FA), fib(B, FB), F is FA + FB.'], {'fib': 2}),
    'dist': (['dist(X, Y, 1) :- e(X, Y).', 'dist(X, Y, D) :- dist(X, Z, D0), D0 < 4, e(Z, Y), D is D0 + 1.'], {'dist': 3}),
    'parity': (['ev(X, X) :- n(X).', 'ev(X, Y) :- od(X, Z), e(Z, Y).', 'od(X, Y) :- ev(X, Z), e(Z, Y).'], {'ev': 2, 'od': 2}),
    'firstc': (['fc(X, Y) :- e(X, Y), !.', 'fc(X, Y) :- n(X), Y = none.'], {'fc': 2}),
    'nonground': (['pv(X, f(Y, Z)) :- e(X, Y).', 'pv(X, f(X, _)) :- n(X).'], {'pv': 2}),
    'lists': (['wlk(X, [X]).', 'wlk(X, [X|P]) :- e(X, Y), wlk(Y, P), length(P, L), L < 4.'], {'wlk': 2}),
    'throw': (['bad(X) :- r(X, Y), Y == X, throw(cycle).', 'bad(X) :- n(X).'], {'bad': 1}),  # which cycle is found first is implementation-defined
}


def gen_tabling(r):
    "Tabled Prolog: left, right and mutual recursion over cyclic graphs, arithmetic, cut, non-ground answers, exceptions."
    big = r.random() < 0.2  # larger graphs give larger strongly connected components of tables
    nodes = [f'v{i}' for i in range(r.randint(10, 25))] if big else list('abcdef')[:r.randint(3, 6)]
    prog = [f'n({x}).' for x in nodes]
    prog += [f'e({r.choice(nodes)}, {r.choice(nodes)}).' for _ in range(r.randint(len(nodes), 3 * len(nodes)) if big else r.randint(3, 9))]
    prog += [f'w({x}, {r.randint(0, 6)}).' for x in r.sample(nodes, r.randint(1, len(nodes)))]
    heads = {}
    if r.random() < 0.6:
        picks = r.sample(list(DL_RULES), r.randint(1, 3))
        if any(p in DL_NEEDS_R for p in picks) and not any(p.startswith('r_') for p in picks): picks.append('r_left')
        rs = [p for p in picks if p.startswith('r_')]
        picks = [p for p in picks if not p.startswith('r_')] + rs[:1]
        for p in picks:
            prog += DL_RULES[p]
            for c in DL_RULES[p]: h = re.match(r'(\w+)\(', c).group(1); heads[h] = DL_HEADS[h]
    else:
        k = r.choice(list(TB_RULES))
        rules, hs = TB_RULES[k]
        if k == 'throw': rules = DL_RULES[r.choice(['r_left', 'r_right', 'r_double'])] + rules; hs = {**hs, 'r': 2}
        prog += rules; heads.update(hs)
    tabled = [h for h in heads if r.random() < 0.85 or h in ('r', 'ev', 'od', 'dist', 'wlk')] or [r.choice(list(heads))]
    decl = ':- table ' + ', '.join(f'{h}/{heads[h]}' for h in tabled) + '.'
    if r.random() < 0.2: prog.append(decl)  # a declaration applies to the whole text
    else: prog.insert(0, decl)
    h = r.choice(list(heads))
    vals = nodes + ([str(r.randint(0, 40))] if h == 'fib' else [])
    def call():
        if h == 'fib': return f'fib({r.choice([str(r.randint(0, 60)), "N"])}, F)'
        return f'{h}({", ".join(r.choice(vals) if r.random() < 0.35 else "XYZ"[i] for i in range(heads[h]))})'
    k = r.random()
    if h == 'pv' and 0.5 <= k < 0.8: k = 0  # its answers keep variables, and their standard order is implementation-defined
    if k < 0.5: q = call()
    elif k < 0.7: c = call(); q = f'findall({c}, {c}, _L), msort(_L, L)'
    elif k < 0.8: q = f'findall(t, {call()}, _L), length(_L, N)'
    elif k < 0.9: q = f'\\+ {call()}'
    else: q = f'{call()}, {call()}'
    if 'bad' in heads: q = f'catch(({q}), cycle, C = caught)'
    return 'prolog', '\n'.join(prog), q, []


FMT_DIRECTIVES = [('~w', 'any'), ('~q', 'any'), ('~p', 'any'), ('~a', 'atom'), ('~d', 'int'), ('~2d', 'int'), ('~D', 'int'),
                  ('~1D', 'int'), ('~e', 'num'), ('~3e', 'num'), ('~f', 'num'), ('~2f', 'num'), ('~0f', 'num'), ('~g', 'num'),
                  ('~c', 'code'), ('~2c', 'code'), ('~8r', 'int'), ('~16R', 'int'), ('~r', 'int'), ('~s', 'text'), ('~i', 'any'),
                  ('~*c', 'star'), ('~n', None), ('~~', None), ('~t', None), ('~`-t', None), ('~10|', None), ('~5+', None),
                  ('~+', None), ('~|', None), ('~t~6|', None)]


def gen_text(r):
    "split_string/4, format/3, atomic_list_concat/2,3, sub_atom/5, sub_string/5 and the string predicates."
    g = Gen(r)
    toa = 'toa(S, A) :- atom_codes(A, S).'  # fields as atoms, so a case also checks atom_codes/2 on strings
    words = ['a', 'bc', '', ' x ', '1', '-2', 'p q', 'é']
    def qs(x): return '"' + x.replace('\\', '\\\\').replace('"', '\\"') + '"'
    def qa(x): return text(A(x))
    k = r.randrange(12)
    if k <= 2:  # format/3
        parts, args = [], []
        for _ in range(r.randint(1, 5)):
            if r.random() < 0.3: parts.append(r.choice(['x', ' ', ':', 'ab', '|'])); continue
            d, kind = r.choice(FMT_DIRECTIVES)
            parts.append(d)
            if kind is None: continue
            good = r.random() < 0.85
            pools = {'any': [A('a'), A('B c'), 12, -1.5, S('f', A('x'), mklist([1])), A('☺'), S('-', 1, 2)],  # no []: see NOTES.md
                     'atom': [A('ab'), A(''), A('it\'s'), String('st')], 'int': [0, 7, -42, 1234567, 2**70, S('+', 1, 2)],
                     'num': [1.5, -0.25, 2, 1.0e10, 0.125, 2**70, S('/', 1, 3)], 'code': [65, 0x263A, 32],
                     'text': [mklist([104, 105]), A('hi'), mklist([A('o'), A('k')]), String('s t')], 'star': [3]}
            bad = [A('a'), 1.5, -1, S('f', A('x')), mklist([A('ab')])]
            if kind == 'star': args += [r.choice([0, 2, 3]), 0x78]
            else: args.append(r.choice(pools[kind]) if good else r.choice(bad))
        if r.random() < 0.08: args.append(A('extra'))
        if r.random() < 0.08 and args: args.pop()
        f = ''.join(parts)
        a = text(mklist(args)) if r.random() < 0.9 or len(args) != 1 else text(args[0])
        sink = r.choice(['atom(A)', 'atom(A)', 'string(A)', 'codes(C), atom_codes(A, C)', 'chars(C), atom_chars(A, C)'])
        q = f'format({sink.split(",")[0]}, {qs(f) if r.random() < 0.8 else qa(f)}, {a})' + (', ' + sink.split(', ', 1)[1] if ',' in sink else '')
        return 'prolog', '', q, []
    if k <= 4:  # split_string/4
        alpha = r.choice([',', ' ', '/', ', ', 'ab'])
        src = ''.join(r.choice(alpha + 'xyz12 ') for _ in range(r.randint(0, 10)))
        sep = ''.join(r.sample(alpha + ' ', r.randint(0, 2)))
        pad = ''.join(r.sample(alpha + ' ', r.randint(0, 2)))
        conv = r.choice([qs, qa]) if r.random() < 0.9 else (lambda x: text(r.choice([S('f', A('x')), g.var('U')])))
        return 'prolog', toa, f'split_string({conv(src)}, {qs(sep)}, {qs(pad)}, _P), maplist(toa, _P, L)', []
    if k == 5:  # atomic_list_concat
        items = [r.choice([A(w) for w in words] + [1, -2, 2.5]) for _ in range(r.randint(0, 4))]
        sep = r.choice(['', ',', '-', ', ', 'ab'])
        m = r.randrange(4)
        if m == 0: q = f'atomic_list_concat({text(mklist(items))}, L)'
        elif m == 1: q = f'atomic_list_concat({text(mklist(items))}, {qa(sep)}, L)'
        elif m == 2: q = f'atomic_list_concat(L, {qa(sep)}, {qa(r.choice(["a,b,,c", "x-y", "", "abab", "1, 2"]))})'
        else: q = f'atomic_list_concat([a, X, c], {qa(sep)}, L)'
        return 'prolog', '', q, []
    if k == 6:  # sub_atom/5
        atom = r.choice(['abc', 'abab', '', 'hello'])
        args = [r.choice([str(r.randint(0, 4)), v]) if r.random() < 0.4 else v for v in ['B', 'L', 'A']]
        sub = r.choice(['Sub', 'Sub', qa('ab'), qa('l'), qa(''), qa('zz')])
        return 'prolog', '', f'sub_atom({qa(atom)}, {", ".join(args)}, {sub})', []
    if k == 9:  # sub_string/5 and string_concat/3, all modes
        st = r.choice(['abc', 'abab', '', 'hello', 'a b'])
        if r.random() < 0.5:
            args = [r.choice([str(r.randint(0, 4)), v]) if r.random() < 0.4 else v for v in ['B', 'L', 'A']]
            sub = r.choice(['Sub', 'Sub', qs('ab'), qs('l'), qs(''), qa('b'), qs('zz')])
            return 'prolog', '', f'sub_string({r.choice([qs, qs, qa])(st)}, {", ".join(args)}, {sub})', []
        x, y, z = r.choice([('X', 'Y', qs(st)), (qs('ab'), 'Y', qs(st)), ('X', qs('b'), qs(st)), (qa('a'), '1', 'Z'), (qs(''), qs(''), 'Z'), ('X', 'Y', 'Z')])
        return 'prolog', '', f'string_concat({x}, {y}, {z})', []
    if k == 10:  # string_code/3, string_lines/2, string_to_atom/2, case conversion
        st = r.choice(['abc', '', 'x\ny', 'a\n\nb\n', 'Mixed Case', 'é'])
        q = r.choice([f'string_code({r.randint(-1, 4)}, {qs(st)}, C)', f'string_code(I, {qs(st)}, C)', f'string_lines({qs(st)}, L)',
                      f'string_lines(S, {text(mklist([String(x) for x in r.sample(["a", "", "b c"], r.randint(0, 3))]))})',
                      f'string_to_atom({qs(st)}, A)', f'string_to_atom(S, {qa(st)})', f'string_lower({qs(st)}, S)',
                      f'string_upper({qa(st)}, S)', f'upcase_atom({qs(st)}, A)', f'downcase_atom({qa(st)}, A)', f'text_to_string({qa(st)}, S)',
                      f'string({r.choice([qs(st), qa(st), "1", "[]"])})', f'X is {qs(st)} + 0'])
        return 'prolog', '', q, []
    if k == 11:  # strings in standard order, comparison and term_string/2
        items = [r.choice([String('b'), String('a'), String(''), A('a'), A('b'), 1, 2.5, S('f', A('x'))]) for _ in range(r.randint(0, 5))]
        q = r.choice([f'msort({text(mklist(items))}, L)', f'sort({text(mklist(items))}, L)', f'compare(O, {qs("a")}, {qa("a")})',
                      f'{qs("ab")} == {qa("ab")}', f'{qs("ab")} = X, string(X)', f'term_string(T, {qs("f(X, " + chr(34) + "s" + chr(34) + ", Y, X)")})',
                      f'term_string({text(S("f", A("a b"), String("s"), 1))}, S)', f'atom_length({qs("héllo")}, N)'])
        return 'prolog', '', q, []
    # string predicates
    w = r.choice(words + ['12', ' 3.5 ', '0x1F', '1e3', 'abc'])
    q = r.choice([f'number_string(N, {qs(w)})', f'atom_string(A, {qs(w)})', f'atom_string({qa(w)}, _S), atom_codes(A, _S)',
                  f'string_codes({qs(w)}, C)', f'string_chars({qs(w)}, C)', f'string_length({qs(w)}, N)',
                  f'number_string({r.choice(["12", "-3.5", "2.0e10"])}, _S), atom_codes(A, _S)', f'string_length({qa(w)}, N)'])
    return 'prolog', '', q, []


def gen_dynamic(r):
    g = Gen(r)
    vals = [A('a'), A('b'), 1, 2, S('f', A('a'))]
    prog = [':- dynamic d/1.'] if r.random() < 0.6 else []
    if prog and r.random() < 0.5: prog += [clause(S('d', v)) for v in r.sample(vals, r.randint(1, 3))]
    X = g.var('X')
    ops, has_d2 = [], False
    for _ in range(r.randint(1, 5)):
        k = r.random()
        if k < 0.3: ops.append(S('assertz', S('d', r.choice(vals))))
        elif k < 0.45: ops.append(S('asserta', S('d', r.choice(vals))))
        elif k < 0.6: ops.append(S('retract', S('d', r.choice(vals + [g.var('R')]))))
        elif k < 0.7: ops.append(S('retractall', S('d', r.choice([g.var('_'), r.choice(vals)]))))
        elif k < 0.8: ops.append(S(';', conj([S('d', X), S('assertz', S('d', S('g', X))), A('fail')]), A('true')))
        elif k < 0.9: ops.append(S('assertz', S(':-', S('d2', X), conj([S('d', X), S('\\==', X, A('b'))])))); has_d2 = True
        else: ops.append(S('findall', X, S('retract', S('d', X)), g.var('Gone')))
    if not prog and any('retract(' in text(o) for o in ops):
        prog = [':- dynamic d/1.']  # SWI's retract/1 on an unknown predicate depends on compiler stubs; ISO says fail
    ops.append(S('findall', X, S('d', X), g.var('L')))
    if has_d2 and r.random() < 0.7: ops.append(S('findall', X, S('d2', X), g.var('L2')))
    return 'prolog', '\n'.join(prog), text(conj(ops)), []


def gen_catch(r):
    g = Gen(r)
    X, E = g.var('X'), g.var('E')
    def goal(d):
        k = r.randrange(10)
        if d > 0 and k == 0: return S('catch', goal(d - 1), catcher(), recovery(d - 1))
        return [lambda: S('throw', A('t')), lambda: S('throw', S('f', X)), lambda: S('is', X, S('/', 1, 0)),
                lambda: S('atom_length', g.var('U'), g.var('N')), lambda: A('undefined_p'), lambda: A('true'),
                lambda: S('member', X, mklist([1, 2, 3])), lambda: S('is', X, S('+', A('foo'), 1)),
                lambda: conj([S('member', X, mklist([1, 2])), S('>', X, 1), S('throw', S('big', X))]),
                lambda: S('atom_codes', 1, 2)][k]()
    n = iter(range(100))
    def catcher():
        # Fresh variables per catcher: SWI tries a catcher before undoing bindings (documented), ISO after.
        i = next(n)
        return r.choice([A('t'), S('f', g.var(f'V{i}')), S('error', g.var(f'E{i}'), g.var('_')), g.var(f'Any{i}'), A('other'),
                         S('error', S('type_error', g.var(f'T{i}'), g.var(f'C{i}')), g.var('_')), S('big', g.var(f'B{i}'))])
    def recovery(d):
        return r.choice([A('true'), S('=', g.var('Y'), A('caught')), S('throw', A('r')), A('fail')] + ([goal(d)] if d > 0 else []))
    q = S('catch', goal(2), catcher(), recovery(1))
    if r.random() < 0.3: q = conj([q, S('throw', A('after'))]) if r.random() < 0.3 else S('findall', X, q, g.var('L'))
    return 'prolog', '', text(q), []


def gen_strings(r):
    alphabet = 'ab 12-x\'"\\\n'
    def lit():
        s = ''.join(r.choice(alphabet) for _ in range(r.randint(0, 5)))
        return '"' + s.replace('\\', '\\\\').replace('"', '""').replace('\n', '\\n') + '"'
    digits = lambda: '"' + str(r.randint(-50, 999)) + '"'
    k = r.randrange(8)
    q = ['X = ' + lit(), f'atom_codes(A, {lit()})', f'append(X, Y, {lit()})', f'number_codes(N, {digits()})',
         f'length({lit()}, N)', f'atom_codes(abc, {lit()})', f'msort({lit()}, L)',
         f'append({lit()}, {lit()}, L), atom_codes(A, L)'][k]
    if k == 2: q += ', length(X, 1)'
    return 'prolog', '', q, []


OPS2 = ['+', '-', '*', '/', '**', '^', 'mod', 'rem', ':', '=', '<', '>=', ',', ';', '->', ':-', '-->', 'is', '=..', '@<', '\\=', '//', 'xor', '>>', '\\/']
OPS1 = ['-', '+', '\\+', '\\', ':-', '?-', 'dynamic']
OP_ATOMS = ['-', '+', '*', 'mod', 'is', ':-', ',', '|', '[]', '{}', '\\+', 'dynamic', ';', '->', '.']


def gen_terms(r):
    "Operator-heavy ground terms: checks the writer (and reader) against SWI's writeq."
    def t(d):
        k = r.random()
        if d <= 0 or k < 0.25:
            return r.choice([A(r.choice(OP_ATOMS)), A(r.choice(['a', 'b', "it's", 'a\nb', 'A', '_x', 'é', 'ab c', '\\'])),
                             r.choice([1, -1, 0, 2.5, -2.5, -0.0, 1.0e-10, 2**70, -(2**70), 10])])
        if k < 0.6: return S(r.choice(OPS2), t(d - 1), t(d - 1))
        if k < 0.78: return S(r.choice(OPS1), t(d - 1))
        if k < 0.86: return mklist([t(d - 1) for _ in range(r.randint(0, 3))])
        if k < 0.92: return S('{}', t(d - 1))
        return S(r.choice(['f', '-', 'mod', '+']), *[t(d - 1) for _ in range(r.randint(1, 3))])
    g = Gen(r)
    goals = [S('=', g.var(f'T{i}'), t(3)) for i in range(r.randint(1, 3))]
    return 'prolog', '', text(conj(goals)), []


def gen_atoms(r):
    "Text builtins in all modes, with bad types."
    g = Gen(r)
    vals = [A(x) for x in ['', 'abc', 'é', '12', '-3', '1.5', '0x1F', ' 7', 'a b', "it's", '1e3', '0.0', '-', '1.0Inf']] + \
           [12, -3, 1.5, 0, 2**65, S('f', A('a')), mklist([A('a')])]
    V = lambda n: g.var(n)
    pick = lambda: r.choice(vals)
    k = r.randrange(12)
    if k == 0:
        a, b = r.choice(vals[:9]), r.choice(vals[:9])
        args = [a, b, A(a.name + b.name) if r.random() < 0.8 else pick()]
        for i in r.sample(range(3), r.randint(0, 2)): args[i] = V('ABC'[i])
        q = S('atom_concat', *args)
    elif k == 1: q = S('atom_concat', V('A'), V('B'), r.choice(vals[:9]))
    elif k == 2: q = S('atom_length', r.choice([pick(), V('X')]), r.choice([V('N'), r.randint(-1, 4), A('x')]))
    elif k == 3: q = S(r.choice(['atom_chars', 'atom_codes']), pick(), V('L'))
    elif k == 4: q = S(r.choice(['atom_chars', 'atom_codes']), V('A'), r.choice([
        mklist([A(c) for c in 'ab']), mklist([97, 98]), mklist([A('a'), V('X')]), mklist([]), mklist([A('ab')]), mklist([-1]), A('x')]))
    elif k == 5: q = S('char_code', r.choice([A('a'), A('ab'), V('C'), 1]), r.choice([V('N'), 98, -1, A('x')]))
    elif k == 6: q = S('atom_number', r.choice(vals[:14] + [V('A'), 12]), r.choice([V('N'), 12, 1.5]))
    elif k == 7: q = S('number_codes', V('N'), r.choice([mklist([ord(c) for c in x]) for x in ['12', '-3', ' 7', '1.5e3', '0x1F', 'a', '', '0\'a', '1.0Inf']]))
    elif k == 8: q = S('number_codes', r.choice([12, -3, 1.5, 2**65, A('a')]), V('L'))
    elif k == 9: q = S(r.choice(['atom', 'number', 'atomic', 'compound', 'integer', 'float', 'is_list', 'var', 'nonvar', 'ground']), pick())
    elif k == 10: q = S('atom_concat', pick(), pick(), V('C'))
    else: q = S('atom_length', S('f', A('a')), V('N'))
    return 'prolog', '', text(q), []


def gen_order(r):
    "Standard order of terms over mixed types (no variables: their order is implementation-defined)."
    g = Gen(r)
    pool = [1, 1.0, 0.5, 0, -0.0, 0.0, -1, 2**70, -1.0e20, 1.0e20, 3, 2.9999999999999996, A('a'), A('b'), A('é'),
            S('f', A('a')), S('f', A('b')), S('f', A('a'), A('b')), S('g', A('a')), mklist([1]), mklist([1, 2]), S('-', 1, 2)]
    items = lambda: mklist([r.choice(pool) for _ in range(r.randint(0, 6))])
    k = r.randrange(5)
    if k == 0: q = S(r.choice(['msort', 'sort']), items(), g.var('L'))
    elif k == 1: q = S('compare', g.var('O'), r.choice(pool), r.choice(pool))
    elif k == 2: q = S(r.choice(['@<', '@>', '@=<', '@>=', '==', '\\==']), r.choice(pool), r.choice(pool))
    elif k == 3: q = conj([S('msort', items(), g.var('L')), S('sort', g.var('L'), g.var('S'))])
    else: q = S(r.choice(['=:=', '<', '>=', '=\\=']), r.choice(pool[:12]), r.choice(pool[:12]))
    return 'prolog', '', text(q), []


REC_PROGS = [
    ('len([], N, N).\nlen([_|T], A, N) :- A1 is A + 1, len(T, A1, N).', 'len({L}, 0, N)'),
    ('sum([], 0).\nsum([X|Xs], S) :- sum(Xs, S0), S is S0 + X.', 'sum({NL}, S)'),
    ('nrev([], []).\nnrev([H|T], R) :- nrev(T, RT), append(RT, [H], R).', 'nrev({L}, R)'),
    ('mx([X], X) :- !.\nmx([X|Xs], M) :- mx(Xs, M0), (X > M0 -> M = X ; M = M0).', 'mx({NL}, M)'),
    ('fib(0, 0) :- !.\nfib(1, 1) :- !.\nfib(N, F) :- N1 is N - 1, N2 is N - 2, fib(N1, F1), fib(N2, F2), F is F1 + F2.', 'fib({N}, F)'),
    ('mem(X, [X|_]).\nmem(X, [_|T]) :- mem(X, T).', 'mem(X, {L})'),
    ('mem1(X, [X|_]) :- !.\nmem1(X, [_|T]) :- mem1(X, T).', 'mem1(X, {L})'),
    ('cnt(_, [], 0).\ncnt(X, [X|T], N) :- !, cnt(X, T, N0), N is N0 + 1.\ncnt(X, [_|T], N) :- cnt(X, T, N).', 'cnt({E}, {L}, N)'),
    ('del(X, [X|T], T).\ndel(X, [H|T], [H|R]) :- del(X, T, R).', 'del(X, {L}, R)'),
    ('perm([], []).\nperm(L, [X|P]) :- del(X, L, R), perm(R, P).\ndel(X, [X|T], T).\ndel(X, [H|T], [H|R]) :- del(X, T, R).', 'perm({S}, P)'),
    ('pos(X) :- X > 0.\nflt([], []).\nflt([X|Xs], Ys) :- ( pos(X) -> Ys = [X|Ys1] ; Ys = Ys1 ), flt(Xs, Ys1).', 'flt({NL}, Ys)'),
    ('cd(0) :- !.\ncd(N) :- N1 is N - 1, cd(N1).', 'cd({N})'),
    ('ev(0).\nev(N) :- N > 0, N1 is N - 2, ev(N1).', 'ev({N})'),
    ('pal(L) :- reverse(L, L).', 'pal({L})'),
    ('rng(N, N, [N]) :- !.\nrng(I, N, [I|T]) :- I < N, I1 is I + 1, rng(I1, N, T).', 'rng({N}, {N2}, L)'),
]


def gen_library(r):
    "Term inspection, keysort/2, sort/4, the list, pairs and ordset library, aggregate_all/3, yall lambdas and assoc."
    pick = r.choice
    atoms = ['1', '2', '3', 'a', 'b', '0', '-4', '2.5', 'f(a)', 'g(1,b)', '"s"', 'X']
    def lst(lo=0, hi=5, pool=atoms): return '[' + ','.join(pick(pool) for _ in range(r.randint(lo, hi))) + ']'
    def ints(lo=0, hi=6): return lst(lo, hi, ['1', '2', '3', '0', '-4', '7', '2'])
    def pairs(lo=0, hi=5): return '[' + ','.join(f'{pick(["1","2","3","a","b","2.0"])}-{pick(["x","y","1","z"])}' for _ in range(r.randint(lo, hi))) + ']'
    def keys(lo=0, hi=7):  # distinct integer keys, unsorted
        ks = r.sample(range(1, 20), r.randint(lo, hi)); return '[' + ','.join(f'{k}-v{k}' for k in ks) + ']'
    term = lambda: pick(['f(a,X,b)', 'g(1)', 'foo', '7', '"s"', '[a,b]', 'X', 'h(Y,X,Y)', '-(1)', "'[|]'(a,b)", '{a}'])
    k = r.randrange(26)
    if k == 0: q = pick([f'functor({term()}, N, A)', f'functor(T, {pick(["foo","1","f(x)","[]","N"])}, {pick(["0","2","-1","a","N"])})'])
    elif k == 1: q = f'arg({pick(["N","0","1","2","3","-1","a"])}, {term()}, A)'
    elif k == 2:
        univ = ['[foo,1,2]', '[foo]', '[]', '[1]', '[1,2]', '[f(x)]', '[f(x),1]', '[F,1]', '[foo|T0]', '[foo|a]', "['[|]',1,[]]", '["s"]']
        q = pick([f'{term()} =.. L', f'T =.. {pick(univ)}'])
    elif k == 3: q = pick([f'copy_term({term()}, C)', f'term_variables({term()}, Vs)', 'copy_term(f(X,Y,X), C), C = f(1,B,D)'])
    elif k == 4: q = f'keysort({pick([pairs(), "[a-1,b]", "[X-1]", "[a-1|T]", "x"])}, L)'
    elif k == 5:
        key = pick(['0', '0', '1', '2', '-1', '1.0', 'K', 'a']); order = pick(['@<', '@=<', '@>', '@>=', 'foo', '1', 'O'])
        l = pick([lst(), '[f(2,a),f(1,b),f(1,c),f(2,a)]', '[f(1),g(2,a)]', '[f(1,X),f(1,Y)]', '[c|a]', 'L0'])
        q = f'sort({key}, {order}, {l}, L)'
    elif k == 6: q = f'predsort({pick(["compare", "[O,A,B]>>compare(O,B,A)", "[O,A-_,B-_]>>compare(O,A,B)"])}, {pick([lst(), pairs()])}, L)'
    elif k == 7: q = pick([f'pairs_keys_values({pairs()}, K, V)', f'pairs_keys_values(P, {lst(0,3)}, {lst(0,3)})', 'pairs_keys_values(P, K, V)',
                           f'pairs_keys({pairs()}, K)', f'pairs_values({pairs()}, V)', f'transpose_pairs({pairs()}, T)'])
    elif k == 8: q = pick([f'clumped({pick([lst(0, 6, ["a","b","1"]), "[a,a,b,a]"])}, C)', f'numlist({pick(["1","3","-2","a","X"])}, {pick(["3","1","4","b"])}, L)'])
    elif k == 9: q = pick([f'max_member(M, {lst()})', f'min_member(M, {lst()})', f'list_to_set({lst(0, 7, ["a","b","1","1.0","X","Y"])}, S)'])
    elif k == 10: q = f'{pick(["subtract","union","intersection"])}({lst(0,4,["a","b","1","c"])}, {lst(0,4,["a","b","1","c"])}, R)'
    elif k == 11: q = pick([f'delete({lst()}, {pick(["a","1","f(_)","X"])}, R)', f'select({pick(["a","1","X"])}, {lst()}, R)',
                           f'selectchk({pick(["a","1","X"])}, {lst()}, R)', f'select(a, {lst(0,3,["a","b"])}, z, R)', f'nextto(X, Y, {lst(0,4)})'])
    elif k == 12: q = pick([f'permutation({lst(0,3,["a","b","c"])}, P)', f'flatten({pick(["[a,[b,[c,X]],[]]","a","[[1],[2,[3]]]","[]"])}, F)'])
    elif k == 13: q = pick([f'partition([X]>>(X>1), {ints()}, I, E)', f'partition([X,O]>>compare(O,X,2), {ints()}, L, E, G)', f'partition([X,O]>>(O = X), {lst(0,3,["<","=",">","a"])}, L, E, G)',
                           f'{pick(["sumlist","sum_list"])}({ints()}, S)', f'plus({pick(["1","X"])}, {pick(["2","Y"])}, {pick(["3","Z"])})'])
    elif k == 14:
        a, b = sorted(set(r.sample(['a', 'b', 'c', 'd', '1', '2'], r.randint(0, 4)))), sorted(set(r.sample(['a', 'b', 'c', 'd', '1', '2'], r.randint(0, 4))))
        a, b = '[' + ','.join(a) + ']', '[' + ','.join(b) + ']'
        q = pick([f'ord_union({a}, {b}, U)', f'ord_subtract({a}, {b}, U)', f'ord_intersection({a}, {b}, U)', f'ord_subset({a}, {b})',
                  f'ord_memberchk({pick(["a","c","1"])}, {a})', f'list_to_ord_set({lst()}, S)', f'ord_add_element({a}, c, S)', f'ord_del_element({a}, b, S)'])
    elif k in (15, 16):
        gl = pick([f'member(X, {ints()})', 'member(X-W, [3-a,1-b,3-c,2-d])', 'member(X, [1,2.0,0])', 'fail', f'member(X, {lst()})', f'between(1, {r.randint(0,5)}, X)'])
        t = pick(['count', 'sum(X)', 'max(X)', 'min(X)', 'max(X,W)', 'min(X,W)', 'bag(X)', 'set(X)', 'r(count,sum(X))', 'r(max(X),bag(X))',
                  'r(min(X,W),count)', 'sum(X*2)', 'max(X+1)', 'foo', '1', 'f(foo)', 'T'])
        q = f'aggregate_all({t}, {gl}, R)'
    elif k == 17: q = pick([f'maplist([X,Y]>>(Y is X*2), {ints()}, L)', f'foldl([X,A0,A]>>(A is A0+X), {ints()}, 0, S)',
                           f'include([X]>>(X > 1), {ints()}, L)', f'maplist([X]>>(Y = X), {ints(0,3)})', f'maplist({{Y}}/[X]>>(Y = X), {pick(["[1,1]","[1,2]","[]"])})',
                           'N = 2, maplist([X,Y]>>(Y is X+N), [1,2], L)', 'call([X,Y]>>(Z = X-Y), 1, 2)', 'call([X]>>(Z = X), 1, 2)',
                           'call(foo>>true, 1)', 'call([X|T]>>true, 1)', 'call(F>>true)', 'call({Y}/[X]>>(Y = X), 3)',
                           'call({Y}/p, 1)', 'call(f/[X]>>true, 1)', 'call(Q/[X]>>true, 1)', 'call([]>>(Z = 1))', 'maplist([X]>>(X = f(_)), [A,B]), A == B'])
    elif k == 18: q = pick(['forall(member(X, [1,2]), X > 0)', 'forall(member(X, [1,a]), integer(X))', 'once(member(X, [a,b]))',
                           'ignore(member(X, [a,b]))', 'ignore(fail)', 'not(member(c, [a,b]))', 'once(fail)'])
    elif k in (19, 20, 21):
        kv = keys()
        q = pick([f'list_to_assoc({kv}, A)', f'list_to_assoc({kv}, A), assoc_to_list(A, L)',
                  f'list_to_assoc({kv}, A0), put_assoc({r.randint(0, 21)}, A0, new, A)',
                  f'foldl([K-V,T0,T]>>put_assoc(K,T0,V,T), {kv}, t, A)',
                  f'foldl([K-V,T0,T]>>put_assoc(K,T0,V,T), {kv}, t, A), assoc_to_keys(A, Ks), assoc_to_values(A, Vs)',
                  f'list_to_assoc({kv}, A), get_assoc({r.randint(0, 21)}, A, V)',
                  f'list_to_assoc({kv}, A), max_assoc(A, K, V), min_assoc(A, K2, V2)',
                  f'list_to_assoc({kv}, A0), del_min_assoc(A0, K, V, A)', f'list_to_assoc({kv}, A0), del_max_assoc(A0, K, V, A)',
                  f'foldl([K-V,T0,T]>>put_assoc(K,T0,V,T), {kv}, t, A0), del_assoc({r.randint(0, 21)}, A0, V, A)',
                  f'list_to_assoc({kv}, A0), del_assoc({r.randint(0, 21)}, A0, V, A)',
                  f'foldl([K-V,T0,T]>>put_assoc(K,T0,V,T), {kv}, t, A0), foldl([K-_,S0,S]>>del_assoc(K,S0,_,S), {kv}, A0, A)',
                  f'list_to_assoc({kv}, A0), map_assoc([V,W]>>atom_length(V,W), A0, A)',
                  'list_to_assoc([a-1,a-2], A)', 'list_to_assoc([a-1,b], A)', 'ord_list_to_assoc([b-1,a-2], A)', 'empty_assoc(A), get_assoc(x, A, V)'])
    elif k == 22: q = pick([f'msort({lst()}, L), sort(0, @>=, L, D)', f'sort(0, @=<, {lst()}, L)', f'sort(1, @>=, {pairs()}, L)', f'sort(2, @<, {pairs()}, L)'])
    elif k == 23: q = f'compare(O, {term()}, {term()})'
    elif k == 24: q = pick(['functor(T, foo, 3), arg(2, T, x)', 'T =.. [p|Xs], length(Xs, 2)', 'functor([a], N, A)', "X = '[|]'(1, []), is_list(X)"])
    else: q = pick([f'last({lst(1)}, X), nth0(I, {lst(1)}, X)', f'max_list({ints(1)}, M), min_list({ints(1)}, N)',
                    f'aggregate_all(count, member(_, {lst()}), N)', f'aggregate_all(bag(X-Y), (member(X, {lst(0,3)}), member(Y, [p,q])), L)',
                    f'findall(X-Y, nth1(X, {lst(0,4)}, Y), L), keysort(L, S), pairs_values(S, V)'])
    return 'prolog', 'p(1, a).\np(2, b).', q, []


def gen_recursion(r):
    prog, q = r.choice(REC_PROGS)
    elems = [A('a'), A('b'), 1, 2, 3]
    fill = dict(L=text(mklist([r.choice(elems) for _ in range(r.randint(0, 5))])),
                NL=text(mklist([r.randint(-5, 9) for _ in range(r.randint(0, 6))])),
                S=text(mklist(r.sample([A('a'), A('b'), A('c'), A('d')], r.randint(0, 3)))),
                N=str(r.randint(-1, 12)), N2=str(r.randint(-1, 12)), E=text(r.choice(elems)))
    lines = prog.split('\n')
    if r.random() < 0.25 and len(lines) > 1: lines.reverse()  # clause order matters in Prolog
    return 'prolog', '\n'.join(lines), q.format(**fill), []


GENERATORS = {'library': gen_library, 'unify': gen_unify, 'arith': gen_arith, 'control': gen_control, 'lists': gen_lists,
              'datalog': gen_datalog, 'dynamic': gen_dynamic, 'catch': gen_catch, 'strings': gen_strings,
              'terms': gen_terms, 'atoms': gen_atoms, 'order': gen_order, 'recursion': gen_recursion, 'tabling': gen_tabling, 'text': gen_text}
SET_KINDS = {'tabling'}  # Prolog kinds whose answers come back in an implementation-defined order (SWI's answer tries)


def make_cases(n, seed, kinds, only=None):
    out = []
    for i in range(n):
        if only is not None and i not in only: continue
        kind = kinds[i % len(kinds)]
        r = random.Random(f'{seed}:{i}')
        mode, prog, q, tabled = GENERATORS[kind](r)
        out.append(dict(id=f'{seed}_{i}', kind=kind, mode=mode, program=prog, query=q, tabled=tabled,
                        order='set' if mode == 'datalog' or kind in SET_KINDS else 'exact'))
    return out


# ---------- running ----------

def run_plogic(c):
    r = check(c['program'], c['query'], mode=c['mode'], max_steps=PLOGIC_STEPS, max_solutions=_max(c))
    return dict(status=r.status, category=(r.error or {}).get('category'), solutions=r.solutions,
                message=(r.error or {}).get('message'))


def _max(c): return MAX_DATALOG if c.get('order') == 'set' else MAX_SOLUTIONS  # a set must be compared whole


def _pl_string(s): return '"' + s.replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n') + '"'


def run_swi(cases, batch=200, timeout=120):
    """Run cases through SWI in batches. A batch that stalls (no case should take more than its 10 s limit)
    marks its next unfinished case as `crash` and resumes after it in a fresh process."""
    out = {}
    todo = list(cases)
    while todo:
        chunk, todo = todo[:batch], todo[batch:]
        stdout, stalled = _swi_batch(chunk, timeout)
        _parse_swi(stdout, chunk, out)
        if stalled:
            rest = [c for c in chunk if c['id'] not in out]
            if rest:
                out[rest[0]['id']] = dict(status='crash', category=None, solutions=[])
                todo = rest[1:] + todo
        for c in chunk:
            if not stalled: out.setdefault(c['id'], dict(status='crash', category=None, solutions=[]))
    return out


SWI_ENV = {**os.environ, 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8'}  # SWI-Prolog's pipes follow the locale; plogic's side is UTF-8


def _swi_batch(chunk, timeout):
    src = ''.join(f"case({i}, {_pl_string(c['program'])}, {_pl_string(c['query'])}, [{', '.join(c['tabled'])}], {_max(c)}).\n"
                  for i, c in enumerate(chunk))
    try:
        p = subprocess.run(['swipl', '--no-tty', '-q', str(DRIVER)], input=src, capture_output=True, text=True,
                           encoding='utf-8', env=SWI_ENV, timeout=timeout)
        return p.stdout, False
    except subprocess.TimeoutExpired as e:
        return (e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or '')), True


def _parse_swi(stdout, chunk, out):
        cur = None
        for line in stdout.splitlines():
            if line.startswith('CASE '):
                cur = dict(status=None, category=None, solutions=[]); idx = int(line[5:])
            elif cur is None: continue
            elif line.startswith('SOL'):
                line = re.sub(r"\bm_\d+:", '', line)  # each case runs in module m_<i>; SWI qualifies some terms with it
                cur['solutions'].append(dict(kv.split('=', 1) for kv in line.split('\t')[1:]))
            elif line.startswith('END '):
                parts = line.split()
                cur['status'] = parts[1]; cur['category'] = parts[2] if len(parts) > 2 else None
            elif line == 'ENDCASE':
                out[chunk[idx]['id']] = cur; cur = None


def _strip_context(s):
    "Replace the arguments of every `context(...)` in term text by `_`: ISO leaves the context implementation-defined."
    out, i, n = [], 0, len(s)
    while i < n:
        j = s.find('context(', i)
        if j < 0 or (j > 0 and (s[j - 1].isalnum() or s[j - 1] == '_')): 
            if j < 0: out.append(s[i:]); break
            out.append(s[i:j + 8]); i = j + 8; continue
        out.append(s[i:j] + 'context(_)')
        k, depth, q = j + 8, 1, None
        while k < n and depth:
            c = s[k]
            if q:
                if c == '\\': k += 1
                elif c == q: q = None
            elif c in "'\"`": q = c
            elif c == '(': depth += 1
            elif c == ')': depth -= 1
            k += 1
        i = k
    return ''.join(out)


def _short(x, n=300):
    t = str(x)
    return t if len(t) <= n else t[:n] + f'... ({len(t)} chars)'


def compare(c, p, s):
    "None if the engines agree; 'limit' if a budget ran out; otherwise a short signature of the disagreement."
    if p['status'] == 'limit' or s['status'] in ('limit', 'crash'): return 'limit'
    if p['status'] != s['status'] or p['category'] != s['category']:
        return f"status: plogic {p['status']}/{p['category']} vs swi {s['status']}/{s['category']}"
    norm = lambda sols: [{k: _strip_context(v) for k, v in sol.items()} for sol in sols]
    ps, ss = norm(p['solutions']), norm(s['solutions'])
    if c.get('order') == 'set': ps, ss = sorted(map(json.dumps, ps)), sorted(map(json.dumps, ss))
    if ps != ss: return 'solution count' if len(ps) != len(ss) else 'solution text'
    return None


def run(cases):
    t = time.time()
    swi = run_swi(cases)
    results = [(c, p, swi[c['id']], compare(c, p, swi[c['id']])) for c in cases for p in [run_plogic(c)]]
    return results, time.time() - t


def to_toml(c, s):
    def lit(x): return "'''\n" + x + "\n'''" if '\n' in x or "'" in x else f"'{x}'"
    def val(v): return json.dumps(v, ensure_ascii=False)
    strip = any('context(' in v for sol in s['solutions'] for v in sol.values())  # implementation-defined: compare without it
    sols = ', '.join('{ ' + ', '.join(f'{k} = {val(_strip_context(v) if strip else v)}' for k, v in sol.items()) + ' }' if sol else '{}'
                     for sol in s['solutions'])
    exp = f'status = "{s["status"]}"' + (f', category = "{s["category"]}"' if s['category'] else '') + f', solutions = [ {sols} ]'
    lines = ['[[case]]', f'name = "gen_{c["kind"]}_{c["id"]}"', f'modes = ["{c["mode"]}"]', f'program = {lit(c["program"])}',
             f'query = {lit(c["query"])}', f'options = {{ max_solutions = {_max(c)} }}']
    if c.get('order') == 'set': lines.append('order = "set"')
    if strip: lines.append('strip_context = true')
    lines.append(f'expect = {{ {exp} }}')
    return '\n'.join(lines) + '\n'


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--n', type=int, default=400)
    ap.add_argument('--seed', default='1')
    ap.add_argument('--kinds', nargs='+', default=list(GENERATORS), choices=list(GENERATORS))
    ap.add_argument('--only', type=int, nargs='+', help='run only these case indexes')
    ap.add_argument('--out', default='runs/diff.jsonl', help='mismatches, one JSON object per line')
    ap.add_argument('--replay', help='re-run the cases in a mismatch file')
    ap.add_argument('--emit', help='append agreeing cases to this conformance TOML file')
    ap.add_argument('--per-kind', type=int, default=25, help='with --emit: at most this many new cases per kind')
    ap.add_argument('--show', type=int, default=2, help='examples to print per signature')
    ap.add_argument('--query', nargs='+', help='triage: run these queries through both engines and print both results')
    ap.add_argument('--program', default='', help='with --query: the program text')
    ap.add_argument('--mode', default='prolog', choices=['prolog', 'datalog'])
    ap.add_argument('--engine', default='python', choices=['python', 'rust'], help='plogic backend (rust needs plogic_rs)')
    a = ap.parse_args(argv)
    if a.engine == 'rust': os.environ['PLOGIC_BACKEND'] = 'rust'  # read when each Engine is made
    if a.query:
        cases = [dict(id=f'q_{i}', kind='query', mode=a.mode, program=a.program, query=q, tabled=[]) for i, q in enumerate(a.query)]
        for c, p, s, sig in run(cases)[0]:
            show = lambda r: f"{r['status']:5} {r['category'] or '':22} {_short(r['solutions'][:3])}"
            print(f"{'  ' if sig is None else '!!' if sig != 'limit' else '..'} {c['query']}\n     plogic {show(p)}\n     swi    {show(s)}")
        return 0
    if a.replay: cases = [json.loads(l)['case'] for l in open(a.replay, encoding='utf-8')]
    else: cases = make_cases(a.n, a.seed, a.kinds, set(a.only) if a.only else None)
    results, dt = run(cases)
    tally, groups = Counter(), defaultdict(list)
    for c, p, s, sig in results:
        tally[(c['kind'], 'agree' if sig is None else 'limit' if sig == 'limit' else 'MISMATCH')] += 1
        if sig and sig != 'limit': groups[(c['kind'], sig)].append((c, p, s))
    print(f'{len(results)} cases in {dt:.0f}s')
    for kind in sorted({k for k, _ in tally}):
        print(f'  {kind:8} agree {tally[(kind, "agree")]:5}   limit {tally[(kind, "limit")]:4}   MISMATCH {tally[(kind, "MISMATCH")]:4}')
    out = Path(a.out); out.parent.mkdir(parents=True, exist_ok=True)
    with out.open('w', encoding='utf-8') as f:
        for (kind, sig), items in sorted(groups.items(), key=lambda kv: -len(kv[1])):
            print(f'\n[{kind}] {sig}  x{len(items)}')
            for c, p, s in items[:a.show]:
                print(f"  id {c['id']}  query: {c['query']}")
                if c['program']: print('  program: ' + c['program'].replace('\n', '\n           '))
                print(f"  plogic: {p['status']} {p['category'] or ''} {_short(p['solutions'][:4])} {p['message'] or ''}")
                print(f"  swi:    {s['status']} {s['category'] or ''} {_short(s['solutions'][:4])}")
            for c, p, s in items: f.write(json.dumps(dict(signature=sig, case=c, plogic=p, swi=s), ensure_ascii=False) + '\n')
    if a.emit:
        emitted, per = [], Counter()
        existing = Path(a.emit).read_text(encoding='utf-8') if Path(a.emit).exists() else ''
        key = lambda block: re.sub(r'^(name|options|expect) = .*$', '', block, flags=re.M).strip()  # program + query + modes
        seen = {key(b) for b in existing.split('\n[[case]]')[1:]}
        for c, p, s, sig in results:
            q = to_toml(c, s)
            k = key(q.split('[[case]]', 1)[1])
            if sig is None and per[c['kind']] < a.per_kind and k not in seen:
                seen.add(k); per[c['kind']] += 1; emitted.append(q)
        with open(a.emit, 'a', encoding='utf-8') as f:
            if not existing: f.write('# Generated by tools/difftest.py: random cases on which plogic and SWI-Prolog 11 agree.\n'
                                     '# Regenerate with tools/difftest.py --emit; do not edit by hand.\n')
            for b in emitted: f.write('\n' + b)
        print(f'\nemitted {len(emitted)} cases to {a.emit}: {dict(per)}')
    return sum(len(v) for v in groups.values())


if __name__ == '__main__':
    sys.exit(1 if main() else 0)
