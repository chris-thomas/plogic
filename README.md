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
- `%prolog -o res --limit 5 --trace ...` stores the `Result` in `res`, caps the number of solutions and records a trace.

## Advent of Code

Double-quoted text is a list of character codes (ISO `double_quotes=codes`), so Prolog can parse the puzzle input itself, and `assertz` memoises:

```python
import json
from plogic import Engine

eng = Engine()
eng.consult(r'''
:- dynamic memo/2.

% numbers(+Codes, -Ns): the integers in a code list, skipping everything else
numbers([], []).
numbers([C|Cs], [N|Ns]) :- digit(C), !, digits(Cs, Ds, Rest), number_codes(N, [C|Ds]), numbers(Rest, Ns).
numbers([_|Cs], Ns) :- numbers(Cs, Ns).
digits([C|Cs], [C|Ds], Rest) :- digit(C), !, digits(Cs, Ds, Rest).
digits(Cs, [], Cs).
digit(C) :- C >= 0'0, C =< 0'9.

% ways(+N, +Steps, -W): ways to climb N stairs taking any of Steps at a time (memoised)
ways(0, _, 1) :- !.
ways(N, _, 0) :- N < 0, !.
ways(N, _, W) :- memo(N, W), !.
ways(N, Steps, W) :- findall(X, (member(S, Steps), M is N - S, ways(M, Steps, X)), Xs),
    sum_list(Xs, W), assertz(memo(N, W)).

solve(Text, W) :- numbers(Text, Ns), append(Steps, [H], Ns), ways(H, Steps, W).
''')
text = "steps: 1, 3, 5\nheight: 100\n"         # e.g. open('input.txt').read()
eng.check(f'solve({json.dumps(text)}, W)').solutions   # [{'W': '20285172757012753619'}]
```

`json.dumps` turns a Python string into a valid double-quoted Prolog string. Memo facts are indexed on their first argument, so lookups stay fast with hundreds of thousands of them. Asserted clauses last for the life of the `Engine`; `check()` starts a fresh one each time.

You can also parse the input in Python, then pass facts in or call Python from Prolog:

```python
from plogic import Engine

eng = Engine()
eng.consult('\n'.join(f'depth({i}, {d}).' for i, d in enumerate([199, 200, 208, 210, 200])))
eng.consult('inc(N) :- findall(I, (depth(I, D), J is I - 1, depth(J, P), D > P), L), length(L, N).')
next(eng.query('inc(N)'))['N']                  # 3

eng.register('digits', 2, lambda n, ds: [(n, [int(c) for c in str(n)])])
eng.check('digits(1203, Ds), sum_list(Ds, S)').solutions   # [{'Ds': '[1,2,0,3]', 'S': '6'}]
```

A Python predicate receives atoms as `str`, numbers as numbers, proper lists as `list` and unbound variables as `Var`. It returns `True` or `False`, or yields tuples to unify with its arguments, one per solution.

## What's supported (v0.2)

- **Control:** `,` `;` `->` `\+` `!` `call/1..8` `true` `fail` `false` `catch/3` `throw/1`. Cut is local to its clause, and opaque in `\+`, `call/N`, `findall/3` and `catch/3`.
- **Dynamic database:** `assertz/1` `asserta/1` `assert/1` `retract/1` `retractall/1` `clause/2` `abolish/1`, with the ISO logical update view: a running call doesn't see clauses added or removed after it started. Predicates created by `assert*` or `retractall`, or declared with `:- dynamic f/1.`, are dynamic. Consulted predicates are static, as in SWI-Prolog.
- **Tabling:** `:- table path/2.` (or `:- table p/1, q/2.`) memoises a predicate's answers, so left recursion and cyclic graphs terminate and each subgoal is solved once. Tables last for one query, so they never go stale after `assertz` or `retract`. Answers come back in the order plogic finds them, which differs from SWI-Prolog's. Table modes (answer subsumption, such as `:- table path(_,_,min)`) and incremental tabling aren't supported. In Datalog mode, `:- table` is accepted and changes nothing, because every Datalog predicate is already evaluated to completion.
- **Text:** `"abc"` and `` `abc` `` read as code lists (`[97,98,99]`), as in ISO and SWI-Prolog with `double_quotes=codes`.
- **Directives:** `:- table`, `:- dynamic`, `:- discontiguous` and `:- set_prolog_flag(double_quotes, codes)`. Other directives are rejected, not run.
- **Terms and arithmetic:**
  - Comparison: `=` `\=` `==` `\==` `@<` `@>` `@=<` `@>=` `compare/3`.
  - Arithmetic: `is` `=:=` `=\=` `<` `>` `=<` `>=`, with `+ - * / // mod rem ^ ** abs min max sign gcd msb truncate float integer`. Integers are unbounded, and `//`, `mod` and `rem` follow SWI's rounding and sign rules.
  - Type checks: `var` `nonvar` `atom` `number` `integer` `float` `atomic` `compound` `is_list` `ground`.
- **Atoms:** `atom_chars` `atom_codes` `atom_length` `atom_number` `number_codes` `char_code` `atom_concat/3` (all modes) `sub_atom/5` `atomic_list_concat/2,3` (including split mode: `atomic_list_concat(L, ',', 'a,b')`).
- **Parsing and building text:** `split_string/4`, `format/3` and `number_string/2` `atom_string/2` `string_codes/2` `string_chars/2` `string_length/2`. plogic has no string type: where SWI-Prolog returns a string, plogic returns a code list, the same representation as `"abc"`. So `split_string("10 20", " ", "", Ps), maplist(number_codes, Ns, Ps)` gives `Ns = [10,20]`. `format/3` writes to `atom(A)`, `codes(C)`, `codes(C, Tail)`, `chars(C)`, `chars(C, Tail)` or `string(S)` (a code list). It supports `~w ~p ~q ~a ~d ~D ~f ~e ~g ~s ~c ~r ~R ~i ~* ~n ~~` and column alignment with `~t ~| ~+`.
- **All-solutions and ranges:** `findall/3` `between/3` `succ/2` `length/2`.
- **Lists:** `member` `memberchk` `append/3` `reverse` `nth0` `nth1` `last` `sum_list` `max_list` `min_list` `msort` `sort/2` `include` `exclude` `maplist/2..4` `foldl/4..6`.
- **Not yet:** DCGs (`-->` and `phrase/2,3`), SWI's string type, `format/1,2` and other output, running directives such as `:- initialization(main)`, modules, `op/3` and I/O. See `PLAN.md`.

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
