"""0.2: the dynamic database, catch/throw and double-quoted strings (engine behaviour SWI can't check)."""
from plogic import Engine, check


def test_asserts_persist_across_queries_but_not_engines():
    e = Engine()
    assert e.check('assertz(seen(a))').status == 'ok'
    assert e.check('seen(X)').solutions == [{'X': 'a'}]
    assert Engine().check('seen(X)').error['category'] == 'existence_error'


def test_static_modification_message_names_the_fix():
    r = check('s(1).', 'assertz(s(2))')
    assert r.error['category'] == 'permission_error'
    assert r.error['message'] == ('cannot modify s/1: it was consulted, so it is static '
                                  '(declare it with `:- dynamic s/1.` to change it at run time)')
    assert check(':- dynamic s/1.\ns(1).', 'assertz(s(2)), findall(X, s(X), L)').solutions == [{'L': '[1,2]'}]


def test_dynamic_declaration_placement():
    "As in SWI, the declaration may follow the clauses in the same program text, but not a separate earlier consult."
    assert check('s(1).\n:- dynamic s/1.', 'assertz(s(2)), findall(X, s(X), L)').solutions == [{'L': '[1,2]'}]
    e = Engine(); e.consult('s(1).')
    r = e.consult(':- dynamic s/1.')
    assert r.error['category'] == 'permission_error' and 'an earlier consult defined it as static' in r.error['message']


def test_consult_is_atomic_for_dynamic_declarations():
    e = Engine()
    assert e.consult(':- dynamic d/1.\nbad(').status == 'error'
    assert e.check('d(X)').error['category'] == 'existence_error'


def test_unsupported_directive_message():
    r = Engine().consult('p.\n:- initialization(main).')
    assert r.error['category'] == 'unsupported_construct'
    assert r.error['message'].startswith('line 2: `:- initialization(main).` is a directive plogic does not run')
    assert Engine().consult(':- set_prolog_flag(double_quotes, codes).\n:- discontiguous p/1.\np(1).').status == 'ok'


def test_uncaught_throw_messages():
    r = check('', 'throw(oops(1))')
    assert r.error == {'category': 'uncaught_exception', 'ball': 'oops(1)',
                       'message': 'uncaught exception `oops(1)` (thrown by throw/1 and not caught)'}
    r = check('', 'throw(error(domain_error(positive, -1), _))')
    assert r.error['category'] == 'domain_error' and r.error['message'] == 'uncaught error `domain_error(positive,-1)`'


def test_uncaught_builtin_errors_keep_their_messages():
    "An error that no catch/3 handles is reported exactly as in 0.1, even inside a non-matching catch."
    plain = check('', 'X is foo + 1').error
    assert check('', 'catch(X is foo + 1, nomatch, true)').error == plain


def test_limits_are_not_catchable():
    r = check('loop :- loop.', 'catch(loop, _, true)', max_steps=1000)
    assert r.status == 'limit' and r.error['category'] == 'step_limit'


def test_catch_trace_has_exception_event():
    r = check('', 'catch(throw(x), x, true)', trace=True)
    assert {'port': 'exception', 'depth': 1, 'goal': 'x'} in r.trace


def test_catch_and_rethrow_from_user_predicate():
    prog = 'safe_div(X, Y, Z) :- catch(Z is X / Y, error(evaluation_error(E), _), (Z = E)).'
    assert check(prog, 'safe_div(6, 3, A), safe_div(1, 0, B)').solutions == [{'A': '2', 'B': 'zero_divisor'}]


def test_memo_uses_first_argument_index():
    "10,000 memo facts: a lookup must not scan them all (this would take minutes without the index)."
    e = Engine(max_steps=10_000_000)
    e.consult(':- dynamic memo/2.')
    assert e.check('between(1, 10000, I), assertz(memo(I, I)), fail ; true').status == 'ok'
    r = e.check('between(1, 10000, I), memo(I, V), V =\\= I ; true')
    assert r.status == 'ok' and r.steps < 100_000


def test_strings_in_datalog_mode_are_unsupported():
    r = Engine('datalog').consult('p("ab").')
    assert r.error['category'] == 'unsupported_construct' and 'the string `"ab"`' in r.error['message'], r.error
