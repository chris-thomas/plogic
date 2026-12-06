"Tabling (`:- table`) in Prolog mode: termination, completeness, scope and errors."
from plogic import check, Engine

G = 'e(a,b). e(b,c). e(c,a). e(c,d).\n'
LEFT = ':- table path/2.\npath(X,Y) :- path(X,Z), e(Z,Y).\npath(X,Y) :- e(X,Y).\n' + G
RIGHT = ':- table path/2.\npath(X,Y) :- e(X,Z), path(Z,Y).\npath(X,Y) :- e(X,Y).\n' + G


def ys(r): return sorted(s['Y'] for s in r.solutions)


def test_left_recursion_terminates(): assert ys(check(LEFT, 'path(a,Y)')) == ['a', 'b', 'c', 'd']
def test_right_recursion_on_a_cycle(): assert ys(check(RIGHT, 'path(a,Y)')) == ['a', 'b', 'c', 'd']
def test_no_answers(): assert check(LEFT, 'path(d,Y)').solutions == []


def test_double_recursion_all_pairs():
    prog = ':- table p/2.\np(X,Y) :- e(X,Y).\np(X,Y) :- p(X,Z), p(Z,Y).\n' + G
    assert check(prog, 'findall(X-Y, p(X,Y), L), length(L, N)').solutions[0]['N'] == '12'


def test_mutual_recursion():
    r = check(':- table p/1, q/1.\np(X) :- q(X).\np(a).\nq(X) :- p(X).\nq(b).', 'p(X)')
    assert sorted(s['X'] for s in r.solutions) == ['a', 'b']


def test_declaration_after_clauses(): assert ys(check(LEFT.replace(':- table path/2.\n', '') + ':- table path/2.\n', 'path(a,Y)')) == ['a', 'b', 'c', 'd']
def test_self_loop_fails(): assert check(':- table c/0.\nc :- c.', 'c').solutions == []


def test_memoised_fib_is_fast():
    r = check(':- table fib/2.\nfib(0,0). fib(1,1).\nfib(N,F) :- N > 1, A is N-1, B is N-2, fib(A,FA), fib(B,FB), F is FA+FB.',
              'fib(200, F)', max_steps=100_000)
    assert r.solutions == [{'F': '280571172992510140037611932413038677189525'}]


def test_answers_are_deduplicated_up_to_variants():
    r = check(':- table p/1.\np(f(_)).\np(f(_)).\np(f(a)).', 'findall(X, p(X), L), length(L, N)')
    assert r.solutions[0]['N'] == '2'


def test_exception_abandons_the_table():
    r = check(':- table p/1.\np(_) :- throw(oops).', 'catch(p(1), E, true), catch(p(1), E2, true)')
    assert r.solutions == [{'E': 'oops', 'E2': 'oops'}]


def test_tables_last_one_query():
    e = Engine()
    e.consult(':- dynamic f/1.\n:- table t/1.\nt(X) :- f(X).')
    assert e.check('t(X)').solutions == []
    e.check('assertz(f(1))')
    assert e.check('t(X)').solutions == [{'X': '1'}]


def test_cut_in_a_tabled_predicate():  # as in SWI-Prolog: the cut prunes member/2 and the second clause
    assert check(':- table fc/1.\nfc(X) :- member(X, [1,2]), !.\nfc(3).', 'fc(X)').solutions == [{'X': '1'}]


def test_errors():
    assert check(':- table p/1.\n:- dynamic p/1.', 'true').error['category'] == 'unsupported_construct'
    assert check(':- table member/2.', 'true').error['category'] == 'permission_error'
    assert check(':- table p(_, min).', 'true').error['category'] == 'unsupported_construct'
    e = Engine(); e.consult('p(1).')
    assert e.consult(':- table p/1.').error['category'] == 'permission_error'


def test_table_is_accepted_in_datalog_mode():
    assert ys(check(LEFT, 'path(a,Y)', mode='datalog')) == ['a', 'b', 'c', 'd']
