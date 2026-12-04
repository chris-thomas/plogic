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
                                      ("p('abc).\n", 1), ('p("str").', 1)])
def test_syntax_error_lines(src, line):
    with pytest.raises(PlogicError) as e: read_program(src)
    assert e.value.category == 'syntax_error' and e.value.info['line'] == line
