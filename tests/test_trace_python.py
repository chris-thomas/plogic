import pytest
from plogic import Engine, check, Var

ANCESTOR = '''parent(tom, bob).
parent(bob, ann).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
'''


def test_prolog_trace_ports():
    r = check(ANCESTOR, 'ancestor(tom, ann)', trace=True)
    evs = [(e['port'], e['depth'], e['goal']) for e in r.trace]
    assert evs[:4] == [('call', 1, 'ancestor(tom,ann)'), ('call', 2, 'parent(tom,ann)'), ('fail', 2, 'parent(tom,ann)'),
                       ('redo', 1, 'ancestor(tom,ann)')]
    assert ('call', 2, 'ancestor(bob,ann)') in evs and ('exit', 1, 'ancestor(tom,ann)') in evs
    assert {e['port'] for e in r.trace} == {'call', 'exit', 'fail', 'redo'}
    assert check(ANCESTOR, 'ancestor(tom, X)').trace is None


def test_trace_is_capped():
    r = check('loop(N) :- N1 is N + 1, loop(N1).', 'loop(0)', trace=True, max_trace_events=50, max_steps=1000)
    assert r.status == 'limit' and len(r.trace) == 51 and r.trace[-1] == {'truncated': True}


def test_datalog_trace_lists_derivations():
    r = check('e(a, b). e(b, c).\nr(X, Y) :- e(X, Y).\nr(X, Y) :- r(X, Z), e(Z, Y).', 'r(a, c)', mode='datalog', trace=True)
    assert r.solutions == [{}]
    assert r.trace[-1] == {'fact': 'r(a,c)', 'rule': 1, 'line': 3, 'premises': ['r(a,b)', 'e(b,c)']}


def test_python_nondeterministic_yield():
    e = Engine()
    def capital(country, city):
        for c, k in [('france', 'paris'), ('peru', 'lima')]:
            if isinstance(country, Var) or country == c: yield (c, k)
    e.register('capital', 2, capital)
    assert e.check('capital(X, Y)').solutions == [{'X': 'france', 'Y': 'paris'}, {'X': 'peru', 'Y': 'lima'}]
    assert e.check('capital(peru, Y)').solutions == [{'Y': 'lima'}]
    assert e.check('capital(X, lima)').solutions == [{'X': 'peru'}]  # yielded tuples that don't unify are skipped


def test_python_true_false_lists_and_backtracking():
    e = Engine()
    e.register('even', 1, lambda n: n % 2 == 0)
    e.register('total', 2, lambda xs, out: [(xs, sum(xs))])
    assert e.check('between(1, 6, X), even(X)').solutions == [{'X': '2'}, {'X': '4'}, {'X': '6'}]
    assert e.check('total([1, 2, 3], S)').solutions == [{'S': '6'}]
    e.register('nothing', 0, lambda: None)
    assert e.check('nothing').solutions == []


def test_python_exception_becomes_python_error():
    e = Engine()
    e.register('boom', 1, lambda x: 1 / 0)
    r = e.check('boom(1)')
    assert r.status == 'error' and r.error == {'category': 'python_error', 'message': 'ZeroDivisionError: division by zero', 'predicate': 'boom/1'}
    def gen(x):
        yield (1,)
        raise ValueError('second answer failed')
    e.register('gen', 1, gen)
    r = e.check('gen(X)')
    assert r.solutions == [{'X': '1'}] and r.error['category'] == 'python_error'


def test_register_guards():
    with pytest.raises(ValueError): Engine().register('is', 2, lambda a, b: True)
    with pytest.raises(ValueError): Engine('datalog').register('p', 1, lambda a: True)
