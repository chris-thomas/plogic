"""Compare plogic's writer with SWI-Prolog `writeq` (reference only; needs `swipl` on PATH).

Usage: python tools/compare_writer.py ['term' ...]   (defaults to the unit-test round-trip terms)
"""
import os, re, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent.parent / 'tests'))
from plogic.reader import read_term
from plogic.writer import fmt

GOAL = ("(catch((term_string(T, {!r}), copy_term(T, T2), numbervars(T2, 0, _, [singletons(false)]), "
        "write_term(T2, [quoted(true), numbervars(true), spacing(standard)])), E, print(err(E))), nl, halt)")


def swi(s):
    r = subprocess.run(['swipl', '-q', '-g', GOAL.format(s)], capture_output=True, text=True, encoding='utf-8', env={**os.environ, 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8'}, timeout=30)
    return re.sub(r'\b[A-Z]\d*\b', '_', r.stdout.strip())


if __name__ == '__main__':
    terms = sys.argv[1:]
    if not terms:
        from test_reader_writer import ROUND_TRIP
        terms = ROUND_TRIP
    bad = [(s, swi(s), fmt(read_term(s))) for s in terms]
    bad = [b for b in bad if b[1] != b[2]]
    for s, a, b in bad: print(f'{s!r:20} SWI={a:24} plogic={b}')
    print(f'{len(terms)} terms, {len(bad)} differ')
