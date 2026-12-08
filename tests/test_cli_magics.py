import json, subprocess, sys
import pytest
from plogic import check
from plogic.cli import main

PROG = 'parent(tom, bob).\nparent(tom, liz).\n'


def test_cli_json_matches_check(tmp_path, capsys):
    f = tmp_path / 'p.pl'
    f.write_text(PROG, encoding='utf-8')
    assert main(['check', str(f), 'parent(tom, X)']) == 0
    assert json.loads(capsys.readouterr().out) == check(PROG, 'parent(tom, X)').to_dict()
    assert main(['check', str(f), 'foo(X)']) == 1
    assert json.loads(capsys.readouterr().out)['error']['category'] == 'existence_error'


def test_cli_stdin_and_modes():
    out = subprocess.run([sys.executable, '-m', 'plogic.cli', 'check', '-', 'parent(tom, X)', '-m', 'datalog', '--trace'],
                         input=PROG, capture_output=True, text=True, encoding='utf-8')
    assert out.returncode == 0 and json.loads(out.stdout)['trace'] == []


def test_cli_is_utf8_whatever_the_console_encoding(tmp_path):
    "Programs and JSON are UTF-8 even where the console encoding is cp1252, as on Windows."
    import os
    env = {**os.environ, 'PYTHONIOENCODING': 'cp1252', 'PYTHONUTF8': '0'}
    run = lambda args, stdin=b'': subprocess.run([sys.executable, '-m', 'plogic.cli', 'check', *args], input=stdin, capture_output=True, env=env)
    # from stdin: `Ł` is C5 81 in UTF-8, and 0x81 is undefined in cp1252
    out = run(['-', 'name(X)'], "name('Łódź').\n".encode('utf-8'))
    assert out.returncode == 0, out.stderr.decode('utf-8', 'replace')
    assert json.loads(out.stdout.decode('utf-8'))['solutions'] == [{'X': "'Łódź'"}]
    # from a file: `λ` is read correctly, but has no cp1252 encoding for the output
    f = tmp_path / 'p.pl'
    f.write_text("name('λx').\n", encoding='utf-8')
    out = run([str(f), 'name(X)'])
    assert out.returncode == 0, out.stderr.decode('utf-8', 'replace')
    assert json.loads(out.stdout.decode('utf-8'))['solutions'] == [{'X': 'λx'}]  # a lowercase letter starts an unquoted atom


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


def test_magics_load_python_data(ip):
    ip.user_ns.update(data='1 2\n3 4\n', grid='#.\n.#\n')
    assert ip.run_cell_magic('prolog', '--input data --lines data --grid grid', 'nums(Ns) :- input(S), split_string(S, " \\n", " \\n", Ws), maplist([W,N]>>number_string(N, W), Ws, Ns).') is None
    ip.run_line_magic('prolog', '-o r nums(Ns), sum_list(Ns, T)')
    assert ip.user_ns['r'].solutions == [{'Ns': '[1,2,3,4]', 'T': '10'}]
    ip.run_line_magic('prolog', '-o r line(1, S)')
    assert ip.user_ns['r'].solutions == [{'S': '"3 4"'}]
    ip.run_line_magic('prolog', "-o r aggregate_all(count, cell(_, _, '#'), N)")
    assert ip.user_ns['r'].solutions == [{'N': '2'}]
    with pytest.raises(NameError): ip.run_cell_magic('prolog', '--input nope', '% no clauses')


def test_magics_bind_query_variables(ip):
    ip.user_ns.update(xs=[3, 1, 2], name='bob')
    ip.run_cell_magic('prolog', '', 'parent(bob, ann).')
    ip.run_line_magic('prolog', '-v Xs=xs -v K=len(xs) -o r msort(Xs, S), length(S, K)')
    assert ip.user_ns['r'].solutions == [{'S': '[1,2,3]'}]  # bound variables are left out of the answers
    ip.run_line_magic('prolog', '-v N=name -o r atom_string(A, N), parent(A, C)')
    assert ip.user_ns['r'].solutions == [{'A': 'bob', 'C': 'ann'}]  # a Python str is a string
    with pytest.raises(ValueError): ip.run_line_magic('prolog', '-v x=1 true')


def test_magics_budgets(ip):
    from plogic.magics import engines, AOC
    ip.run_cell_magic('prolog', '--max-steps 50', 'count(N, N) :- !.\ncount(I, N) :- I1 is I + 1, count(I1, N).')
    assert engines['kb'].limits['max_steps'] == 50
    ip.run_line_magic('prolog', '-o r count(0, 100)')
    assert ip.user_ns['r'].status == 'limit'
    ip.run_line_magic('prolog', '--max-steps 1000 -o r count(0, 100)')
    assert ip.user_ns['r'].status == 'ok'
    ip.run_cell_magic('prolog', '--aoc', '% no clauses')
    assert engines['kb'].limits['max_steps'] == AOC['max_steps'] and engines['kb'].limits['max_depth'] == AOC['max_depth']
