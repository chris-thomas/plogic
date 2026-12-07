from plogic import Engine, check

SALLY = '''put(marble, basket, 1).
move(marble, box, 3).
present(sally, 1).
present(anne, 1).
present(anne, 3).
saw(A, O, C, T) :- put(O, C, T), present(A, T).
saw(A, O, C, T) :- move(O, C, T), present(A, T).
superseded(A, O, T) :- saw(A, O, _, T), saw(A, O, _, T2), T2 > T.
believes(A, O, C) :- saw(A, O, C, T), \\+ superseded(A, O, T).
'''


def dl(prog):
    e = Engine('datalog')
    r = e.consult(prog)
    assert r.status == 'ok', r.error
    return e


def test_error_messages_name_the_clause():
    r = Engine('datalog').consult('num(1).\nnext(X, Y) :- num(X), Y is X + 1.')
    assert r.error['line'] == 2
    assert r.error['message'] == 'line 2: `next(X, Y) :- num(X), Y is X + 1.` uses arithmetic (`is/2`), which Datalog mode does not support'
    r = Engine('datalog').consult('p(a).\nr(X) :- p(X), \\+ q(Y).')
    assert 'variable Y' in r.error['message'] and r.error['category'] == 'unsafe_rule'


def test_rejections():
    cases = {'p(X).': 'unsafe_rule', 'p(1.5).': 'unsupported_construct', 'p(X) :- q(X) ; r(X).': 'unsupported_construct',
             'p(X) :- q(X), (X > 1 -> true ; fail).': 'unsupported_construct', 'p(X) :- q(X), X > Y.': 'unsafe_rule',
             'p(X) :- q(Y), X > Y + 1.': 'unsupported_construct', 'p :- \\+ p.': 'unstratified_negation'}
    for prog, cat in cases.items(): assert Engine('datalog').consult(prog).error['category'] == cat, prog


def test_equality_binds_and_anonymous_negation():
    e = dl('q(a). q(b). r(b, x).\np(X, Y) :- q(X), Y = X.\ns(X) :- q(X), \\+ r(X, _).')
    assert e.check('p(X, Y)').solutions == [{'X': 'a', 'Y': 'a'}, {'X': 'b', 'Y': 'b'}]
    assert e.check('s(X)').solutions == [{'X': 'a'}]


def test_query_conjunction_and_sorted_output():
    e = dl('e(c, a). e(a, b). e(b, a).')
    assert e.check('e(X, Y), \\+ e(Y, X)').solutions == [{'X': 'c', 'Y': 'a'}]
    assert [s['X'] for s in e.check('e(X, _)').solutions] == ['a', 'b', 'c']


def test_undefined_predicate():
    assert Engine('datalog').check('nope(X)').error['category'] == 'existence_error'
    e = Engine('datalog'); e.consult('p(X) :- q(X).')
    assert e.check('p(X)').error == {'category': 'existence_error', 'line': 1, 'predicate': 'q/1',
                                     'message': 'line 1: `p(X) :- q(X).` uses q/1, which has no facts or rules'}


def test_incremental_consult_and_atomic_failure():
    e = dl('edge(a, b).')
    e.consult('reach(X, Y) :- edge(X, Y).\nreach(X, Y) :- reach(X, Z), edge(Z, Y).')
    assert e.consult('edge(b, c).\nbad(X).').status == 'error'
    assert len(e.check('reach(a, X)').solutions) == 1
    e.consult('edge(b, c).')
    assert len(e.check('reach(a, X)').solutions) == 2


def test_transitive_closure_scale():
    prog = ''.join(f'edge({i}, {i + 1}).\n' for i in range(300)) + 'reach(X, Y) :- edge(X, Y).\nreach(X, Y) :- reach(X, Z), edge(Z, Y).'
    r = check(prog, 'reach(0, X)', mode='datalog')
    assert r.status == 'ok' and len(r.solutions) == 300
    assert check(prog, 'reach(0, X)', mode='datalog', max_steps=1000).error['category'] == 'step_limit'


def test_explain_sally_anne():
    e = dl(SALLY)
    t = e.explain('believes(sally, marble, basket)')
    assert t['rule'] == 3 and t['line'] == 9 and t['absent'] == ['superseded(sally,marble,1)']
    saw = t['premises'][0]
    assert saw['fact'] == 'saw(sally,marble,basket,1)' and saw['line'] == 6
    assert [p['fact'] for p in saw['premises']] == ['put(marble,basket,1)', 'present(sally,1)']
    assert all(p['given'] for p in saw['premises'])
    assert e.explain('believes(sally, marble, box)') is None
    assert e.explain('present(anne, 3)') == {'fact': 'present(anne,3)', 'given': True, 'line': 5, 'clause': 'present(anne, 3).'}


def test_follows():
    e = dl(SALLY)
    assert e.follows('saw(anne, marble, box, 3)')                    # from program facts alone
    assert e.follows('believes(anne, marble, box)', ['saw(anne, marble, box, 3)'])
    assert not e.follows('believes(anne, marble, box)')                # premise not supplied
    assert not e.follows('believes(anne, marble, basket)', ['saw(anne, marble, basket, 1)'])  # superseded
    # one valid step from a false premise is still a valid step; the premise fails its own check
    assert e.follows('believes(sally, marble, box)', ['saw(sally, marble, box, 3)'])
    assert not e.follows('saw(sally, marble, box, 3)')


def _msg(prog, query='q(X)'):
    e = Engine('datalog'); r = e.consult(prog)
    if r.error is None: r = e.check(query)
    return r.error['category'], r.error['message']


def test_prolog_habits_get_hints():
    cat, msg = _msg('r(b).\nq(X) :- r(X), not(s(X)).\ns(a).')
    assert cat == 'unsupported_construct'
    assert msg == 'line 2: `q(X) :- r(X), not(s(X)).` uses `not/1` in `not(s(X))`, which Datalog mode does not support; write negation as `\\+ s(X)`'
    cat, msg = _msg('p(a).\nq(X) :- ( p(X) -> true ; X = b ).')
    assert cat == 'unsupported_construct' and 'if-then-else (`->`) with an else branch' in msg and 'one rule per case' in msg
    assert 'disjunction (`;`)' in _msg('p(a).\nq(X) :- p(X) ; X = b.')[1]
    assert 'if-then-else (`->`), which' in _msg('p(a).\nq(X) :- p(X), (X = a -> true).')[1]
    cat, msg = _msg('p(a).\nq(X) :- p(X), p(Y), X @< Y.')
    assert (cat, msg) == ('unsupported_construct', 'line 2: `q(X) :- p(X), p(Y), X @< Y.` uses the Prolog predicate `@</2`, which Datalog mode does not support; to keep each pair only once, use `\\=`, or `<` when the values are integers')
    assert _msg('p(a).', 'p(X), X @< b')[0] == 'unsupported_construct'
    for prog, pred in [('p(a).\nq(N) :- setof(X, p(X), L), length(L, N).', 'setof/3'), ('p(a).\nq(N) :- p(X), length(X, N).', 'length/2'),
                       ('p(a).\nq(X) :- p(X), once(p(X)).', 'once/1'), ('p(a).\nq(X) :- p(X), forall(p(X), p(X)).', 'forall/2')]:
        cat, msg = _msg(prog)
        assert cat == 'unsupported_construct' and f'the Prolog predicate `{pred}`' in msg, msg
    for prog in ['p(a).\nq(X) :- p(X), \\+ (p(X), p(_)).', 'p(a).\nq(X) :- p(X), not((p(X), p(X))).']:
        cat, msg = _msg(prog)
        assert cat == 'unsupported_construct' and 'applied to the conjunction' in msg and 'helper predicate' in msg


def test_habit_names_are_still_usable_relations():
    e = dl('member(a, club). length(road, 5).\nq(X) :- member(X, club).\nr(N) :- length(road, N).')
    assert e.check('q(X)').solutions == [{'X': 'a'}] and e.check('r(N)').solutions == [{'N': '5'}]


def test_messages_keep_variable_names():
    assert '`f(X,_Y)`' in _msg('p(a).\nq(X) :- p(X), r(f(X, _Y)).')[1]


def test_zero_arity_prolog_builtin_gets_its_hint():
    r = check('p(a).\nq :- p(a), nl.', 'q', mode='datalog')
    assert r.error['category'] == 'unsupported_construct' and 'side effects' in r.error['message'], r.error
    r = check('p(a).', 'p(X), nl', mode='datalog')
    assert r.error['category'] == 'unsupported_construct' and 'side effects' in r.error['message'], r.error


def test_query_equality_needs_a_bound_side():
    r = check('p.', 'p, Y = X', mode='datalog')
    assert r.error['category'] == 'unsafe_rule', r.to_dict()
    r = check('n(a).', 'n(X), Y = X', mode='datalog')
    assert r.solutions == [{'X': 'a', 'Y': 'a'}], r.to_dict()
