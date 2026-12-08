"Tests for the AoC additions that SWI-Prolog cannot check: `\\X^` lambdas, loading Python data, and interrupting a query."
import os, subprocess, sys
import pytest
from plogic import Engine, String, Atom, to_term, check


def sols(prog, q): return check(prog, q).solutions


def test_backslash_lambda_parameters_are_local():
    "`\\X^Body` copies the lambda for each call, then each `^` takes one argument (the older yall and Logtalk form)."
    assert sols('', 'maplist(\\X^Y^(Y is X * 2), [1, 2], L)') == [{'L': '[2,4]'}]
    assert sols('', 'maplist(\\X^(Z = X), [1, 2])') == [{}]  # Z is local to each call, so both calls succeed
    assert sols('', 'foldl(\\X^A0^A^(A is A0 + X), [1, 2, 3], 0, S)') == [{'S': '6'}]


def test_bar_functor_reads_as_a_list_cell():
    assert sols('', "X = '[|]'(1, []), is_list(X)") == [{'X': '[1]'}]
    assert sols('', "compare(O, [a], 'A'(a, b))") == [{'O': '>'}]  # a list cell orders as '[|]', after 'A'


def test_to_term():
    assert to_term('ab') == String('ab') and to_term(Atom('ab')) is Atom('ab')
    assert str(check('', 'true').solutions) == '[{}]'
    with pytest.raises(TypeError): to_term(True)


def test_set_input_replaces_the_fact():
    e = Engine()
    assert e.set_input('3 4\n5 6\n').status == 'ok'
    assert e.set_input('1 2\n').status == 'ok'  # replaces, not adds
    assert e.check('input(S)').solutions == [{'S': '"1 2\\n"'}]
    e.consult('total(T) :- input(S), split_string(S, " \\n", " \\n", Ws), maplist([W,N]>>number_string(N, W), Ws, Ns), sum_list(Ns, T).')
    assert e.check('total(T)').solutions == [{'T': '3'}]


def test_set_lines_and_grid_count_from_zero():
    e = Engine()
    assert e.set_lines('ab\r\ncd\n').status == 'ok'
    assert e.check('line(N, S)').solutions == [{'N': '0', 'S': '"ab"'}, {'N': '1', 'S': '"cd"'}]
    assert e.set_grid('#.\n.#\n').status == 'ok'
    assert e.check("findall(R-C, cell(R, C, '#'), L)").solutions == [{'L': '[0-0,1-1]'}]
    assert e.check('cell(0, 1, Ch), atom(Ch)').solutions == [{'Ch': "'.'"}]


def test_set_facts_rows_and_errors():
    e = Engine()
    assert e.set_facts('edge', [(1, 'a'), (2, [1, 2.5])]).status == 'ok'
    assert e.check('edge(X, Y)').solutions == [{'X': '1', 'Y': '"a"'}, {'X': '2', 'Y': '[1,2.5]'}]
    assert e.check('assertz(edge(3, x)), aggregate_all(count, edge(_, _), N)').solutions == [{'N': '3'}]  # dynamic
    assert e.set_facts('none', [], arity=2).status == 'ok' and e.check('none(X, Y)').solutions == []
    e.consult('p(a).')
    assert e.set_facts('p', [1]).error['category'] == 'permission_error'  # the program defines p/1 as static
    assert e.set_facts('last', [(1, 2)]).error['category'] == 'permission_error'  # a library predicate
    with pytest.raises(ValueError): e.set_facts('q', [(1,), (1, 2)])
    with pytest.raises(ValueError): Engine('datalog').set_input('x')


@pytest.mark.skipif(sys.platform == 'win32', reason='sends SIGINT with kill')
def test_ctrl_c_stops_a_long_query():
    """With a huge step budget, Ctrl-C stops the query with KeyboardInterrupt, on both backends. The SIGINT
    comes from another process: the Rust engine holds the GIL, so a Python timer thread could not send it."""
    e = Engine(max_steps=10**10)
    e.consult('loop(N) :- N1 is N + 1, loop(N1).')
    d = Engine('datalog', max_steps=10**10)  # a graph whose closure takes far longer than the test
    d.consult('\n'.join(f'e({i}, {j}).' for i in range(300) for j in (i + 1, (i * 7) % 300)) + '\nr(X, Y) :- e(X, Y).\nr(X, Y) :- r(X, Z), r(Z, Y).')
    for eng, q in ((e, 'loop(0)'), (d, 'r(0, X)')):
        kill = subprocess.Popen(['sh', '-c', f'sleep 0.5; kill -INT {os.getpid()}'])
        try:
            with pytest.raises(KeyboardInterrupt): eng.check(q)
        finally: kill.wait()
