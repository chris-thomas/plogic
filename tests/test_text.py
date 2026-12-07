"split_string/4, format/3 and the other text predicates. Strings are code lists, as `\"abc\"` is."
from plogic import check


def sol(q, prog=''):
    r = check(prog, q)
    assert r.status == 'ok', r.error
    return r.solutions


def err(q): return check('', q).error['category']


def test_split_string_fields_are_code_lists():
    assert sol('split_string("a,b,,c", ",", "", P)') == [{'P': '[[97],[98],[],[99]]'}]
    assert sol('split_string("/home//jan///nice/path", "/", "/", P), length(P, N)')[0]['N'] == '4'
    assert sol('split_string("  hi  ", "", " ", [P]), atom_codes(A, P)')[0]['A'] == 'hi'


def test_split_string_then_numbers():
    q = 'split_string("10 20 30", " ", "", Ps), findall(N, (member(P, Ps), number_codes(N, P)), Ns), sum_list(Ns, S)'
    assert sol(q)[0]['S'] == '60'


def test_split_string_errors():
    assert err('split_string(X, ",", "", P)') == 'instantiation_error'
    assert err('split_string(f(x), ",", "", P)') == 'type_error'


def test_format_atom():
    assert sol('format(atom(A), "~w-~a: ~d ~2f ~e ~q", [f(x), b, 42, 3.14159, 1.5, \'A b\'])')[0]['A'] == \
        "'f(x)-b: 42 3.14 1.500000e+00 \\'A b\\''"


def test_format_numbers_and_columns():
    assert sol('format(atom(A), "~2d|~D|~8r|~16R|~3c", [314, 1234567, 255, 255, 0\'x])')[0]['A'] == "'3.14|1,234,567|377|FF|xxx'"
    assert sol('format(atom(A), "~w~t~8|~w~t~5+|", [ab, cd])')[0]['A'] == "'ab      cd   |'"
    assert sol('format(atom(A), "~t~d~6|", [42])')[0]['A'] == "'    42'"


def test_format_sinks_and_single_argument():
    assert sol('format(codes(C), "x~w", 1)') == [{'C': '[120,49]'}]
    assert sol('format(chars(C), "x~w", [1])') == [{'C': "[x,'1']"}]
    assert sol('format(atom(A), abc, [])') == [{'A': 'abc'}]


def test_format_errors():
    assert err('format(atom(A), "~w ~w", [a])') == 'format'
    assert err('format(atom(A), "~w", [a, b])') == 'format'
    assert err('format(atom(A), "~d", [1.5])') == 'format_argument_type'
    assert err('format(atom(A), "~z", [a])') == 'existence_error'
    assert err('format(foo, "x", [])') == 'existence_error'


def test_atomic_list_concat():
    assert sol('atomic_list_concat([a, 1, b], A)') == [{'A': 'a1b'}]
    assert sol("atomic_list_concat([a, b], ', ', A)") == [{'A': "'a, b'"}]
    assert sol("atomic_list_concat(L, ',', 'a,,b')") == [{'L': "[a,'',b]"}]
    assert err("atomic_list_concat(L, '', abc)") == 'domain_error'


def test_sub_atom():
    assert [s['B'] for s in sol('sub_atom(abab, B, _, _, ab)')] == ['0', '2']
    assert len(sol('sub_atom(abc, B, L, A, S)')) == 10
    assert sol('sub_atom(hello, 1, 3, A, S)') == [{'A': '1', 'S': 'ell'}]


def test_string_predicates():
    assert sol('number_string(N, "42")') == [{'N': '42'}]
    assert sol('number_string(N, " 42")') == []  # as SWI-Prolog: no layout
    assert sol('atom_string(A, "xy")') == [{'A': 'xy'}]
    assert sol('string_chars("ab", C)') == [{'C': '[a,b]'}]
    assert sol('string_length(abc, N)') == [{'N': '3'}]


def test_writer_numbervars_and_unicode_symbols():
    assert sol("X = f('$VAR'(1), '$VAR'(27))") == [{'X': 'f(B,B1)'}]
    assert sol("X = '☺'") == [{'X': '☺'}]
    assert sol("X = '☺☺'") == [{'X': "'☺☺'"}]
