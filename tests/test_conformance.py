"Runs every case in tests/conformance/*.toml once per mode (see PLAN.md, section 11)."
import json, tomllib
from pathlib import Path
import pytest
from plogic import check

HERE = Path(__file__).parent / 'conformance'
CASES = [(c, mode) for f in sorted(HERE.glob('*.toml')) for c in tomllib.loads(f.read_text(encoding='utf-8'))['case'] for mode in c['modes']]


def strip_context(s):
    "Replace the arguments of every `context(...)` in term text by `_` (ISO leaves the context implementation-defined)."
    out, i = [], 0
    while (j := s.find('context(', i)) >= 0:
        if j and (s[j - 1].isalnum() or s[j - 1] == '_'): out.append(s[i:j + 8]); i = j + 8; continue
        out.append(s[i:j] + 'context(_)')
        k, depth, q = j + 8, 1, None
        while k < len(s) and depth:
            c = s[k]
            if q:
                if c == '\\': k += 1
                elif c == q: q = None
            elif c in "'\"`": q = c
            else: depth += (c == '(') - (c == ')')
            k += 1
        i = k
    return ''.join(out) + s[i:]


def _norm(sols, ignore, strip=False):
    return [{k: strip_context(v) if strip else v for k, v in s.items() if k not in ignore} for s in sols]


@pytest.mark.parametrize('case,mode', CASES, ids=[f"{c['name']}[{m}]" for c, m in CASES])
def test_case(case, mode):
    r = check(case['program'], case['query'], mode=mode, **case.get('options', {}))
    exp = case['expect']
    assert r.status == exp['status'], r.to_dict()
    if 'solutions' in exp:
        got, want = _norm(r.solutions, set(case.get('ignore_vars', [])), case.get('strip_context', False)), exp['solutions']
        if case.get('order', 'exact') == 'set':
            got, want = sorted(map(json.dumps, got)), sorted(map(json.dumps, want))
        assert got == want, r.to_dict()
    for k in ('category', 'line', 'predicate'):
        if k in exp: assert (r.error or {}).get(k) == exp[k], r.to_dict()


def test_all_cases_collected():
    names = {c['name'] for c, _ in CASES}
    assert len({n for n in names if not n.startswith('gen_')}) == 116  # hand-written
    assert len({n for n in names if n.startswith('gen_')}) == 560  # tools/difftest.py --emit, checked against SWI
