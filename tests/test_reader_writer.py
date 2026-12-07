import pytest
from plogic.reader import read_term, read_program
from plogic.writer import fmt
from plogic.errors import PlogicError

ROUND_TRIP = ['1+2*3', '(1+2)*3', 'a-(b-c)', 'a-b-c', '2^3^4', '(2^3)^4', 'f(x,[1,2|_])', '[]', "'Hello World'",
              "'Abc'", 'abc', '[a|b]', '1- -1', '- 1', '-a', '- -a', '_ is 2 mod 3', 'a:-b,c;d', 'f((a,b))',
              '{a,b}', 'f(-)', '(-)-(-)', "f(;,'|',',')", 'a=(\\+b)', "'don\\'t'", "'\\n'", '[a,b,c]', '3.5',
              '-1+2', '\\+a', "''", "'.'", '!', '{}', '- (1+2)', '\\+ (a,b)', '[(a;b)]', '1.0e-10', '1234000.0']


@pytest.mark.parametrize('s', ROUND_TRIP)
def test_round_trip(s): assert fmt(read_term(s)) == s


def test_numbers():
    assert [read_term(s) for s in ['42', '-7', "0'a", '0x1F', '0b101', '0o17', '1_000', '1.5e3', '2.0']] == \
        [42, -7, 97, 31, 5, 8 + 7, 1000, 1500.0, 2.0]
    assert fmt(read_term('1.0e22')) == '1.0e+22' and fmt(read_term('2.0')) == '2.0'


def test_lenient_arguments():
    "Like SWI, an argument may hold an operator above 999 (except `,`); the writer adds ISO parentheses."
    assert fmt(read_term('f(a;b, c:-d)')) == 'f((a;b),(c:-d))'


def test_unquoted_write(): assert fmt(read_term("'Hello World'"), quoted=False) == 'Hello World'


def test_comments_and_lines():
    cs = read_program('% header\np(a). /* block\ncomment */ q(b).\n\nr(X) :-\n  p(X).\n')
    assert [c.line for c in cs] == [2, 3, 5]
    assert cs[2].text == 'r(X) :-\n  p(X).'


@pytest.mark.parametrize('src,line', [('p(a).\nq(b).\nr(c d).\n', 3), ('p(a).\np(b', 2), ('p :- .\n', 1),
                                      ("p('abc).\n", 1), ('p("str).', 1)])
def test_syntax_error_lines(src, line):
    with pytest.raises(PlogicError) as e: read_program(src)
    assert e.value.category == 'syntax_error' and e.value.info['line'] == line


@pytest.mark.parametrize('src,clause,msg', [
    ('p(a).\nq(b).\nr(c d).\n', 'r(c d).', "line 3: `r(c d).` has a syntax error at `d` (column 5): expected `,` or `)`"),
    ('p(a).\n% note\np(\'abc).\nq(b).\n', "p('abc).", "line 3: `p('abc).` has a syntax error (column 3): quoted atom is not closed"),
    ('ok.\np :-\n  q(X,\n    s t).', 'p :- q(X, s t).', 'line 4: `p :- q(X, s t).` has a syntax error at `t` (column 7): expected `,` or `)`'),
    ('p(a) q(b).', 'p(a) q(b).', 'line 1: `p(a) q(b).` has a syntax error at `q` (column 6): operator expected'),
    ('p(b', 'p(b', 'line 1: `p(b` has a syntax error at the end of the input (column 4)'),
])
def test_syntax_error_quotes_clause(src, clause, msg):
    "Like Datalog check errors, syntax errors quote the clause, for teacher-model feedback."
    with pytest.raises(PlogicError) as e: read_program(src)
    assert e.value.info['clause'] == clause and e.value.message.startswith(msg)
    assert str(e.value) == e.value.message


def test_query_syntax_error():
    from plogic import check
    assert check('', 'X = f(1 2)').error == {'category': 'syntax_error', 'col': 9,
        'message': 'query `X = f(1 2)` has a syntax error at `2` (column 9): expected `,` or `)`'}


def test_deep_nesting_in_a_small_thread_stack():
    "Deep terms give answers or `resource_error`, never a crash, even on a 512 KiB thread stack (Windows threads get 1 MiB)."
    import threading
    from plogic import check
    out = []
    def run():
        for d in (3000, 30000):
            for t in ('f(' * d + 'a' + ')' * d, '(' * d + 'a' + ')' * d, '- ' * d + 'a', '[' * d + ']' * d):
                r = check('', f'X = {t}, Y = X, X == Y')
                out.append(r.status if r.status == 'ok' else r.error['category'])
    old = threading.stack_size(512 * 1024)
    try:
        th = threading.Thread(target=run); th.start(); th.join()
    finally: threading.stack_size(old)
    assert len(out) == 8 and set(out) <= {'ok', 'resource_error'}, out
    assert out[4:] == ['resource_error'] * 4, out  # 30000 levels is past both engines' limit
