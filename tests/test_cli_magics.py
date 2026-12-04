import json, subprocess, sys
import pytest
from plogic import check
from plogic.cli import main

PROG = 'parent(tom, bob).\nparent(tom, liz).\n'


def test_cli_json_matches_check(tmp_path, capsys):
    f = tmp_path / 'p.pl'
    f.write_text(PROG)
    assert main(['check', str(f), 'parent(tom, X)']) == 0
    assert json.loads(capsys.readouterr().out) == check(PROG, 'parent(tom, X)').to_dict()
    assert main(['check', str(f), 'foo(X)']) == 1
    assert json.loads(capsys.readouterr().out)['error']['category'] == 'existence_error'


def test_cli_stdin_and_modes():
    out = subprocess.run([sys.executable, '-m', 'plogic.cli', 'check', '-', 'parent(tom, X)', '-m', 'datalog', '--trace'],
                         input=PROG, capture_output=True, text=True)
    assert out.returncode == 0 and json.loads(out.stdout)['trace'] == []


@pytest.fixture
def ip():
    pytest.importorskip('IPython')
    from IPython.core.interactiveshell import InteractiveShell
    from plogic import magics
    magics.engines.clear()
    shell = InteractiveShell.instance()
    shell.run_line_magic('load_ext', 'plogic')
    return shell


def test_magics_consult_and_query(ip):
    from plogic.magics import engines
    assert ip.run_cell_magic('prolog', '', PROG) is None
    shown = ip.run_line_magic('prolog', '-o res parent(tom, X).')
    assert ip.user_ns['res'].solutions == [{'X': 'bob'}, {'X': 'liz'}]
    assert 'bob' in (shown._repr_html_() if hasattr(shown, '_repr_html_') else shown.to_html())
    assert repr(ip.run_line_magic('prolog', 'parent(bob, X)')) == 'false.'
    assert repr(ip.run_line_magic('prolog', 'parent(tom, bob)')) == 'true.'
    assert repr(ip.run_line_magic('prolog', "X = 'a  b'")) .count('a  b') == 1
    assert engines['kb'].mode == 'prolog'


def test_magics_datalog_named_engine_and_errors(ip):
    from plogic.magics import engines
    ip.run_cell_magic('prolog', '-m datalog -n g', 'e(a, b).\nr(X, Y) :- e(X, Y).')
    assert engines['g'].mode == 'datalog'
    ip.run_line_magic('prolog', '-n g --limit 1 -o out r(a, X)')
    assert ip.user_ns['out'].solutions == [{'X': 'b'}]
    err = ip.run_cell_magic('prolog', '-n g', 'p(X) :- q(X), X is 1.')
    assert 'unsupported_construct (line 1)' in repr(err)
    ip.run_cell_magic('prolog', '-n g --reset', 'z(1).')
    assert 'existence_error' in repr(ip.run_line_magic('prolog', '-n g e(a, X)'))
    assert ip.run_line_magic('prolog', '-n g --trace -o t z(X)') is not None and ip.user_ns['t'].trace == []
