"Runs every case in tests/conformance/*.toml once per mode (see PLAN.md, section 11)."
import json, tomllib
from pathlib import Path
import pytest
from plogic import check

HERE = Path(__file__).parent / 'conformance'
CASES = [(c, mode) for f in sorted(HERE.glob('*.toml')) for c in tomllib.loads(f.read_text())['case'] for mode in c['modes']]


def _norm(sols, ignore):
    return [{k: v for k, v in s.items() if k not in ignore} for s in sols]


@pytest.mark.parametrize('case,mode', CASES, ids=[f"{c['name']}[{m}]" for c, m in CASES])
def test_case(case, mode):
    r = check(case['program'], case['query'], mode=mode, **case.get('options', {}))
    exp = case['expect']
    assert r.status == exp['status'], r.to_dict()
    if 'solutions' in exp:
        got, want = _norm(r.solutions, set(case.get('ignore_vars', []))), exp['solutions']
        if case.get('order', 'exact') == 'set':
            got, want = sorted(map(json.dumps, got)), sorted(map(json.dumps, want))
        assert got == want, r.to_dict()
    for k in ('category', 'line', 'predicate'):
        if k in exp: assert (r.error or {}).get(k) == exp[k], r.to_dict()


def test_all_cases_collected(): assert len({c['name'] for c, _ in CASES}) == 48
