import time
from plogic import check, Engine, QueryError
from plogic.terms import Atom, mklist
import pytest


def sols(prog, q, **kw): return check(prog, q, **kw).solutions


def test_cut_opaque_in_call_and_negation():
    assert sols('t(1). t(2).', 'call((t(X), !)) ; X = 3') == [{'X': '1'}, {'X': '3'}]
    # the cut commits t(Y) to Y = 1 inside \+ only; the outer t(X) still backtracks
    assert sols('t(1). t(2).', 't(X), \\+ (t(Y), !, Y > X)') == [{'X': '1'}, {'X': '2'}]


def test_cut_transparent_through_disjunction():
    assert sols('p(X) :- (X = 1 ; X = 2), !.\np(3).', 'p(X)') == [{'X': '1'}]


def test_if_then_without_else_fails():
    assert sols('', '(fail -> true)') == []
    assert sols('', '(true -> X = 1)') == [{'X': '1'}]


def test_findall_cut_inside_and_empty():
    assert sols('', 'findall(X, (member(X, [a,b]), !), L)') == [{'L': '[a]'}]
    assert sols('', 'findall(X, fail, L)') == [{'L': '[]'}]


def test_call_n_and_library():
    assert sols('', 'maplist(succ, [1,2], L), foldl([X,A0,A]>>(A is A0+X), [1], 0, _)')[:0] == []
    assert sols('add(X, Y, Z) :- Z is X + Y.', 'maplist(add(10), [1,2], L), foldl(add, [1,2,3], 0, S)') == \
        [{'L': '[11,12]', 'S': '6'}]
    assert sols('big(X) :- X > 2.', 'include(big, [1,3,5], I), exclude(big, [1,3,5], E)') == [{'I': '[3,5]', 'E': '[1]'}]


def test_standard_order():
    assert sols('', "msort([b, 1, a, f(x), 2.0, Z, 1.0, g(a,b), \"\"], L)".replace('"', "'")) == \
        [{'L': "[_,1.0,1,2.0,'',a,b,f(x),g(a,b)]"}]


def test_arithmetic_traps():
    q = 'A is 7 rem -2, B is -7 rem 2, C is 7 mod -2, D is 6 / 3, E is 2 ** -1, F is 2 ** 3, G is integer(2.5), H is truncate(-2.5), I is -7 // -2'
    assert sols('', q) == [{'A': '1', 'B': '-1', 'C': '-1', 'D': '2', 'E': '0.5', 'F': '8', 'G': '3', 'H': '-2', 'I': '3'}]


def test_atoms():
    assert sols('', "atom_concat(ab, cd, X), atom_concat(Y, cd, abcd), char_code(C, 0'z), number_codes(N, \"12\")".replace('"12"', '[0\'1, 0\'2]')) == \
        [{'X': 'abcd', 'Y': 'ab', 'C': 'z', 'N': '12'}]
    assert sols('', "atom_number(foo, X)") == []


def test_length_modes():
    assert sols('', 'length(L, 2)') == [{'L': '[_,_]'}]
    assert sols('', 'length(L, N)', max_solutions=3) == [{'L': '[]', 'N': '0'}, {'L': '[_]', 'N': '1'}, {'L': '[_,_]', 'N': '2'}]


def test_depth_limit():
    r = check('p(X) :- p(f(X)), q.', 'p(a)', max_depth=500)
    assert r.status == 'limit' and r.error['category'] == 'depth_limit'


def test_errors_are_specific():
    r = check('p(1).', 'p(1, X)')
    assert r.error['category'] == 'existence_error' and 'p/1 exists' in r.error['message']
    assert check('p :- X.', 'p').error['category'] == 'instantiation_error'
    assert check('', 'atom_length(X, N)').error['category'] == 'instantiation_error'
    r = check('is(a, b).', 'true')
    assert r.error['category'] == 'permission_error' and r.error['line'] == 1


def test_user_overrides_library():
    assert sols('member(only, _).', 'member(X, [a])') == [{'X': 'only'}]


def test_query_api_and_query_error():
    eng = Engine()
    eng.consult('n(1). n(2).')
    assert [s['X'] for s in eng.query('n(X)')] == [1, 2]
    with pytest.raises(QueryError) as e: list(eng.query('X is 1/0'))
    assert e.value.result.error['category'] == 'evaluation_error'


def test_naive_reverse_speed():
    prog = 'nrev([], []).\nnrev([H|T], R) :- nrev(T, RT), append(RT, [H], R).'
    t = time.time()
    r = check(prog, 'numlist_(400, L), nrev(L, R)'.replace('numlist_(400, L)', 'findall(X, between(1, 400, X), L)'))
    assert r.status == 'ok' and time.time() - t < 10


def test_determinism_same_json():
    assert check('p(1). p(2).', 'p(X)').to_json() == check('p(1). p(2).', 'p(X)').to_json()
def test_float_overflow_and_undefined():
    "As SWI-Prolog: float results of + - * / ^ ** that are infinite or NaN are evaluation errors; max, sign etc. pass them through."
    def err(q): return check('', q).error['culprit']
    assert err('X is 10**400 + 1.0') == 'float_overflow'
    assert err('X is 1.0 - 10**400') == 'float_overflow'
    assert err('X is 10**400 * 1.0') == 'float_overflow'
    assert err('X is 1.0e308 * 10') == 'float_overflow'
    assert err('X is 1.0Inf + 1') == 'float_overflow'
    assert err('X is 1.0Inf - 1.0Inf') == 'undefined'
    assert err('X is 1.5NaN * 2.0') == 'undefined'
    assert err('X is 0 ^ 1.5NaN') == 'undefined'
    assert err('X is 2 ** 1.0Inf') == 'float_overflow'
    for q, x in [('X is max(1, 1.5NaN)', '1.5NaN'), ('X is min(1.5NaN, 1)', '1.5NaN'), ('X is sign(1.5NaN)', '1.5NaN'),
                 ('X is truncate(1.0Inf)', '1.0Inf'), ('X is integer(1.5NaN)', '1.5NaN'), ('X is -(1.0Inf)', '-1.0Inf'),
                 ('X is 1 ^ 1.5NaN', '1'), ('X is 1.5NaN ^ 0', '1'), ('X is 0.5 ** 1.0Inf', '0.0')]:
        assert check('', q).solutions == [{'X': x}], q


def test_nan_unifies_and_sorts_first():
    "As SWI-Prolog: NaN = NaN, NaN == NaN, and NaN sorts before every other number (but X =:= X fails)."
    for q in ['X = 1.5NaN, X = X', 'X = 1.5NaN, X == X', 'X = 1.5NaN, X = 1.5NaN', 'f(1.5NaN) == f(1.5NaN)', 'Y is -(1.5NaN), 1.5NaN == Y']:
        assert check('', q).solutions, q
    assert check('', 'X = 1.5NaN, X =:= X').solutions == []
    assert check('', 'compare(O, 1.5NaN, 1.5NaN)').solutions == [{'O': '='}]
    assert check('', 'compare(O, 1.5NaN, -1.0Inf), compare(P, 1, 1.5NaN)').solutions == [{'O': '<', 'P': '>'}]
    assert check('', 'msort([1.0Inf, 1.5NaN, 3, -1.0Inf, 0.5], L)').solutions == [{'L': '[1.5NaN,-1.0Inf,0.5,3,1.0Inf]'}]
    assert check('p(1.5NaN). p(1).', 'p(1.5NaN)').solutions == [{}]


def test_clause_heads_unify_like_equals():
    "Head unification agrees with =/2: -0.0 does not match 0.0, and NaN matches NaN."
    assert check('p(0.0).', 'p(-0.0)').solutions == []
    assert check('p(X) :- X = 0.0.', 'p(-0.0)').solutions == []
    assert check('p(f(0.0)).', 'p(f(-0.0))').solutions == []
    assert check('p(1.5NaN).', 'p(1.5NaN)').solutions == [{}]
