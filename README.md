# plogic

A small, dependency-free Prolog and Datalog engine for Python. It's built to be an exact verifier in LLM experiments, and it's pleasant enough for notebooks and Advent of Code.

- **Pure Python 3.11+**, with no runtime dependencies.
- **Never hangs:** every query runs under step and depth budgets. A runaway program returns `status = "limit"`; it doesn't loop or crash the host.
- **No Python recursion per proof step:** 100,000-deep recursion and 100,000-element lists are fine.
- **Safe by default:** there are no file, shell or network builtins, so model-written code can only compute.
- **Deterministic:** the same program and query always give the same JSON.
- **Conformance-tested:** 48 cases, with expectations checked against SWI-Prolog 9.

## Install

```bash
pip install plogic
```

## Quick start

```python
from plogic import check

prog = '''
parent(tom, bob).
parent(bob, ann).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
'''
r = check(prog, 'ancestor(tom, X)')
r.status, r.solutions    # ('ok', [{'X': 'bob'}, {'X': 'ann'}])
r.to_json()              # '{"status": "ok", "solutions": [...], "error": null, "steps": 12}'
```

`check()` never raises. A `Result` has these fields:

- `status` is `ok`, `error` or `limit`. `ok` with an empty `solutions` list means "no".
- `solutions` holds the canonical (`writeq`-style) text of each named query variable. When an error or limit stops the query, it holds the solutions found before that.
- `error` holds `category` and `message`, and `line`, `predicate` or `culprit` when they're known.
- `steps` is the inference count.

## Using it as a verifier

Error messages name the clause, so a model can learn from them:

```python
>>> check('num(1).\nnext(X, Y) :- num(X), Y is X + 1.', 'next(1, Y)', mode='datalog').error
{'category': 'unsupported_construct', 'message': 'line 2: `next(X, Y) :- num(X), Y is X + 1.` uses arithmetic (`is/2`), which Datalog mode does not support', 'line': 2}
>>> check('loop :- loop.', 'loop', max_steps=10_000).status
'limit'
```

| Category | When |
| --- | --- |
| `syntax_error` | parse failure, quoting the clause (with `line`, `col` and `clause`) |
| `existence_error` | unknown predicate (with `predicate`, e.g. `foo/1`) |
| `instantiation_error`, `type_error`, `evaluation_error` | ISO runtime errors, e.g. `X is Y + 1`, `X is foo + 1`, `X is 1 // 0` |
| `permission_error` | redefining a builtin, or `assert`/`retract` on a consulted (static) predicate; the message says to declare it `:- dynamic` |
| `uncaught_exception` | `throw/1` with a ball no `catch/3` matched (with `ball`). An uncaught `error(Formal, _)` ball takes the category of `Formal` instead |
| `unsupported_construct` | Datalog mode: compound terms, lists, cut, `is`, `;`, `->`, `findall`, ... Common Prolog habits (`not/1`, `@<`, `setof`, `length`, `once`, `forall`, negated conjunctions, ...) also get a hint saying what to write instead |
| `unsafe_rule` | Datalog mode: a head, negated or compared variable not bound by a positive literal |
| `unstratified_negation` | Datalog mode: negation through recursion |
| `python_error` | a registered Python predicate raised |
| `step_limit`, `depth_limit` | budget exceeded (`status = "limit"`) |

Inside a query, `catch/3` sees runtime errors as ISO terms, such as `error(type_error(evaluable, foo/0), _)`. Budgets can't be caught, so a model's `catch(Goal, _, true)` can't hide a runaway loop.

**Datalog mode** (`mode="datalog"`) evaluates bottom up, so left recursion and cyclic graphs terminate. It keeps the first derivation of every fact, so a reward can check each step of a model's reasoning, not just the answer:

```python
from plogic import Engine

eng = Engine('datalog')
eng.consult('''
put(marble, basket, 1).
move(marble, box, 3).
present(sally, 1).
present(anne, 1).
present(anne, 3).
saw(A, O, C, T) :- put(O, C, T), present(A, T).
saw(A, O, C, T) :- move(O, C, T), present(A, T).
superseded(A, O, T) :- saw(A, O, _, T), saw(A, O, _, T2), T2 > T.
believes(A, O, C) :- saw(A, O, C, T), \\+ superseded(A, O, T).
''')
eng.check('believes(A, marble, C)').solutions
# [{'A': 'anne', 'C': 'box'}, {'A': 'sally', 'C': 'basket'}]   (sorted, so deterministic)

eng.explain('believes(sally, marble, basket)')   # proof tree: rule, line, premises, absent facts
eng.follows('believes(anne, marble, box)', ['saw(anne, marble, box, 3)'])   # True: one valid step
```

`follows()` takes the given premises as true and checks negated literals against the model. To check a whole trace, check each line on its own.

**Traces:** `check(..., trace=True)` adds `Result.trace`. In Prolog mode it holds port events such as `{"port": "call", "depth": 2, "goal": "ancestor(bob,_)"}`, capped at `max_trace_events`. In Datalog mode it holds derivations in the order they were found.

**Command line:**

```bash
plogic check family.pl "ancestor(tom, X)" --mode prolog --max-steps 100000
```

It prints the `Result` JSON. The exit code is 0 for ok, 1 for an error and 2 for a limit.

## Notebooks

```python
%load_ext plogic
```

```
%%prolog
parent(tom, bob).
parent(tom, liz).
```

```
%prolog parent(tom, X)
```

The line magic shows solutions as a DataFrame if pandas is installed, and as an HTML table otherwise. It prints `true.` or `false.` for yes/no answers. The options are:

- `%%prolog -m datalog -n kb2 --reset` picks the mode, the engine name and whether to start fresh.
- `%%prolog --input data` makes the Python string `data` the fact `input(S)`, with `S` a string. `--lines data` makes facts `line(N, S)`, one per line, and `--grid data` makes facts `cell(R, C, Ch)`, one per character, with `Ch` a one-letter atom. Rows, columns and line numbers count from 0.
- `%prolog -o res --limit 5 --trace ...` stores the `Result` in `res`, caps the number of solutions and records a trace.
- `%prolog -v Xs=xs ...` binds the query variable `Xs` to the value of the Python expression `xs` before the query runs. A `str` becomes a string, a list a list and a dict a list of `Key-Value` pairs. Bound variables are left out of the answers. `-v` can be repeated.
- `--max-steps N` and `--max-depth N` set the budgets: on `%%prolog` for every later query on that engine, on `%prolog` for that query only. `--aoc` sets both very high (10¹⁰ steps, a depth of 10⁷), for puzzle-sized searches. Ctrl-C (interrupting the kernel) stops a running query on either backend.

## Advent of Code

Pass the puzzle input in with `--input`, and parse it with SWI-Prolog's string predicates and yall lambdas:

```python
data = open('input.txt').read()   # here "3   4\n4   3\n2   5\n1   3\n3   9\n3   3\n"
```

```
%%prolog --input data
% the numbers in the input, then its two columns
numbers(Ns) :- input(S), split_string(S, " \n", " \n", Ws), exclude(==(""), Ws, Ws1),
    maplist([W, N]>>number_string(N, W), Ws1, Ns).
columns([], [], []).
columns([L, R|T], [L|Ls], [R|Rs]) :- columns(T, Ls, Rs).

part1(T) :- numbers(Ns), columns(Ns, Ls, Rs), msort(Ls, L1), msort(Rs, R1),
    foldl([L, R, A0, A]>>(A is A0 + abs(L - R)), L1, R1, 0, T).
part2(T) :- numbers(Ns), columns(Ns, Ls, Rs), msort(Rs, R1), clumped(R1, Counts),
    aggregate_all(sum(L * C), (member(L, Ls), memberchk(L-C, Counts)), T).
```

```
%prolog part1(T)        % T = 11
%prolog part2(T)        % T = 31
```

For a grid, `%%prolog --grid data` gives facts `cell(Row, Col, Char)`, so `cell(R, C, '#')` finds every `#`. The same loaders are `Engine` methods: `set_input(text)`, `set_lines(text)`, `set_grid(text)`, and `set_facts(name, rows)` for any table of Python values. Each replaces the facts it made before. The facts are dynamic, so the program can also `assertz` and `retract` them. `assertz` memoises, and memo facts are indexed on their first argument, so lookups stay fast with hundreds of thousands of them:

```python
from plogic import Engine

eng = Engine(max_steps=10**8)
eng.set_input("steps: 1, 3, 5\nheight: 100\n")
eng.consult(r"""
:- dynamic memo/2.

% ways(+N, +Steps, -W): ways to climb N stairs taking any of Steps at a time (memoised)
ways(0, _, 1) :- !.
ways(N, _, 0) :- N < 0, !.
ways(N, _, W) :- memo(N, W), !.
ways(N, Steps, W) :- aggregate_all(sum(X), (member(S, Steps), M is N - S, ways(M, Steps, X)), W), assertz(memo(N, W)).

numbers(S, Ns) :- split_string(S, "\n:, ", "\n:, ", Ws),
    foldl([W, A0, A]>>(number_string(N, W) -> A = [N|A0] ; A = A0), Ws, [], R), reverse(R, Ns).
solve(W) :- input(S), numbers(S, Ns), append(Steps, [H], Ns), ways(H, Steps, W).
""")
eng.check('solve(W)').solutions   # [{'W': '20285172757012753619'}]
```

Asserted clauses last for the life of the `Engine`; `check()` starts a fresh one each time. For maps and priority queues there is `library(assoc)`: `list_to_assoc`, `put_assoc`, `get_assoc` and `del_min_assoc` work in O(log n).

You can also call Python from Prolog:

```python
eng.register('digits', 2, lambda n, ds: [(n, [int(c) for c in str(n)])])
eng.check('digits(1203, Ds), sum_list(Ds, S)').solutions   # [{'Ds': '[1,2,0,3]', 'S': '6'}]
```

A Python predicate receives atoms as `str`, numbers as numbers, proper lists as `list` and unbound variables as `Var`. It returns `True` or `False`, or yields tuples to unify with its arguments, one per solution.

## What's supported (v0.2)

- **Control:** `,` `;` `->` `\+` `!` `call/1..8` `true` `fail` `false` `catch/3` `throw/1`. Cut is local to its clause, and opaque in `\+`, `call/N`, `findall/3` and `catch/3`.
- **Dynamic database:** `assertz/1` `asserta/1` `assert/1` `retract/1` `retractall/1` `clause/2` `abolish/1`, with the ISO logical update view: a running call doesn't see clauses added or removed after it started. Predicates created by `assert*` or `retractall`, or declared with `:- dynamic f/1.`, are dynamic. Consulted predicates are static, as in SWI-Prolog.
- **Tabling:** `:- table path/2.` (or `:- table p/1, q/2.`) memoises a predicate's answers, so left recursion and cyclic graphs terminate and each subgoal is solved once. Tables last for one query, so they never go stale after `assertz` or `retract`. Answers come back in the order plogic finds them, which differs from SWI-Prolog's. Table modes (answer subsumption, such as `:- table path(_,_,min)`) and incremental tabling aren't supported. In Datalog mode, `:- table` is accepted and changes nothing, because every Datalog predicate is already evaluated to completion.
- **Text:** `"abc"` reads as a string, as in SWI-Prolog 7, and `` `abc` `` as a code list (`[97,98,99]`). `:- set_prolog_flag(double_quotes, codes)` (or `chars`, `atom`, `string`) changes how `"..."` reads in the rest of that program text. Strings sort after numbers and before atoms, and `writeq` writes them in double quotes.
- **Directives:** `:- table`, `:- dynamic`, `:- discontiguous` and `:- set_prolog_flag(double_quotes, V)`. Other directives are rejected, not run.
- **Terms and arithmetic:**
  - Comparison: `=` `\=` `==` `\==` `@<` `@>` `@=<` `@>=` `compare/3`.
  - Arithmetic: `is` `=:=` `=\=` `<` `>` `=<` `>=`, with `+ - * / // mod rem ^ ** abs min max sign gcd msb truncate float integer`. Integers are unbounded, and `//`, `mod` and `rem` follow SWI's rounding and sign rules.
  - Type checks: `var` `nonvar` `atom` `number` `integer` `float` `atomic` `compound` `callable` `string` `is_list` `ground`.
  - Inspecting and building terms: `functor/3` `arg/3` (`N` unbound enumerates) `=../2` `copy_term/2` `term_variables/2`. A list cell's name is `'[|]'`, as in SWI-Prolog 7.
- **Atoms:** `atom_chars` `atom_codes` `atom_length` `atom_number` `number_codes` `char_code` `atom_concat/3` (all modes) `sub_atom/5` `atomic_list_concat/2,3` (including split mode: `atomic_list_concat(L, ',', 'a,b')`).
- **Strings:** `split_string/4` `string_lines/2` `sub_string/5` `string_concat/3` `string_code/3` `string_chars/2` `string_codes/2` `string_length/2` `string_lower/2` `string_upper/2` `number_string/2` `atom_string/2` `string_to_atom/2` `text_to_string/2` `term_string/2` `term_to_atom/2` `upcase_atom/2` `downcase_atom/2`. They take any text (atom, string, number, code or char list) and return strings, as in SWI-Prolog. So `split_string("10 20", " ", "", Ps), maplist([P, N]>>number_string(N, P), Ps, Ns)` gives `Ns = [10,20]`.
- **format/3** writes to `atom(A)`, `string(S)`, `codes(C)`, `codes(C, Tail)`, `chars(C)` or `chars(C, Tail)`. It supports `~w ~p ~q ~a ~d ~D ~f ~e ~g ~s ~c ~r ~R ~i ~* ~n ~~` and column alignment with `~t ~| ~+`.
- **All-solutions and ranges:** `findall/3` `aggregate_all/3` `between/3` `numlist/3` `succ/2` `plus/3` `length/2`. `aggregate_all/3` takes `count`, `sum(E)`, `max(E)`, `min(E)`, `max(E, W)`, `min(E, W)`, `bag(T)`, `set(T)` or a compound of these such as `r(count, sum(E))`; `max` and `min` fail when there are no solutions.
- **Control:** `once/1` `ignore/1` `forall/2` `not/1`.
- **Lists:** `member` `memberchk` `append/3` `reverse` `nth0` `nth1` `last` `nextto` `select/3,4` `selectchk` `subtract` `intersection` `union` `delete` `exclude` `include` `partition/4,5` `sum_list` `sumlist` `max_list` `min_list` `max_member` `min_member` `list_to_set` `permutation` `flatten` `clumped` `maplist/2..4` `foldl/4..6`.
- **Sorting:** `msort/2` `sort/2` `sort/4` (on a key argument, ascending or descending, keeping or dropping duplicates) `predsort/3` `keysort/2`. All are stable.
- **Pairs and sets:** `pairs_keys_values/3` `pairs_keys/2` `pairs_values/2` `transpose_pairs/2` `map_list_to_pairs/3`, and ordered sets: `list_to_ord_set` `ord_union/3` `ord_subtract` `ord_intersection/3` `ord_memberchk` `ord_subset` `ord_add_element` `ord_del_element`.
- **library(assoc):** AVL trees with SWI-Prolog's layout: `empty_assoc` `put_assoc` `get_assoc` `list_to_assoc` `ord_list_to_assoc` `assoc_to_list` `assoc_to_keys` `assoc_to_values` `max_assoc` `min_assoc` `del_assoc` `del_min_assoc` `del_max_assoc` `map_assoc/2,3`.
- **yall lambdas:** `[X, Y]>>Goal`, `{Free}/[X]>>Goal` and `{Free}/Goal`, as in SWI-Prolog: each call copies the lambda, so a variable outside it is shared only if it is bound when the lambda runs or is listed in `{Free}`. `\X^Goal` (the older yall form, which SWI-Prolog 9 dropped) also works.
- **Not yet:** DCGs (`-->` and `phrase/2,3`), `bagof/3` and `setof/3`, dicts, `char_type/2`, global variables, `format/1,2` and other output, running directives such as `:- initialization(main)`, modules, `op/3` and I/O. See `PLAN.md`.

## Rust backend (optional)

`rust/` holds a Rust port of both modes, `plogic_rs`, for when the Python engine is too slow. It gives the same answers, error messages, traces, proofs and step counts, and is 13–29× faster on Prolog benchmarks and 5–12× on Datalog ones. Build it into your environment and switch it on with an environment variable; the Python API stays the same:

```bash
pip install maturin
(cd rust && maturin develop --release)
PLOGIC_BACKEND=rust python -c "import plogic; print(plogic.check('p(1). p(2).', 'p(X)'))"
```

`PLOGIC_BACKEND=rust pytest tests` runs the whole suite on it, and `tools/compare_rust.py` compares the two engines on random programs. See `rust/README.md`.

## Development

```bash
uv pip install -e '.[dev]'
ship-test        # conformance cases, unit tests and docstring examples
```

`tests/conformance/*.toml` is the specification. `tools/verify_swi.py` re-checks it against a local SWI-Prolog. `tools/difftest.py` runs random programs and queries through plogic and SWI-Prolog and reports every disagreement; with `--emit` it appends cases on which the two agree to `tests/conformance/generated.toml`.
