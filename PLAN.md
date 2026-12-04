# plogic: implementation plan

*Working name `plogic`; check PyPI and rename before the first release.*

## 1. Goal

A small, dependency-free Prolog and Datalog engine for Python, pip-installable everywhere, built to be used from notebooks and as an **exact verifier** in LLM experiments.

It serves two research projects:

- **Kata cascades:** a teacher model practises writing Prolog/Datalog against this engine; its feedback must be precise enough to learn from.
- **Fine-tuning with GRPO (verifiable rewards):** the engine checks model-written reasoning (e.g. MSN-Lite theory-of-mind traces) and returns rewards, including per-step checks.

It should also be pleasant for Advent of Code.

Later, the core may be ported to Rust (PyO3 + maturin) as an optional accelerator. Every design choice below keeps that port straightforward.

## 2. Hard constraints

1. **Pure Python, no runtime dependencies.** Python ≥ 3.11. IPython and pandas are optional imports, used only by the notebook layer.
2. **Never hang and never crash the host.** Every query runs under step and depth limits. A runaway program returns `status = "limit"`; it does not raise or loop.
3. **No Python recursion per proof step.** The Prolog solver uses explicit stacks (goal stack, choicepoint stack, trail). `pl_deep_recursion` (100,000 nested calls) must pass in a few seconds. Do not build the core loop from nested generators.
4. **Safe by default.** No file, shell, network or `consult/1` builtins. Model-written code can only compute.
5. **Deterministic output.** The same program and query always give the same result and the same JSON.
6. **The conformance tests are the specification.** `tests/conformance/*.toml` was verified against SWI-Prolog 9. If an expectation looks wrong, stop and report it; never edit an expectation just to make it pass.
7. **Rust-portable core.** Plain data structures (tuples, lists, ints, interned strings), with no closures stored as data and no Python-object tricks in the solver.

## 3. Tooling

- Build with fastship (`uv pip install fastship`). Create the project with `ship-new`; check `ship-help` for current flags.
- Use plain `.py` modules with literate docstring examples. Notebooks (`--nb`) are fine for docs and exploration, but the core stays in `.py`.
- Day-to-day loop: `ship-test` after every change; `ship-preview` for docs.
- Release: `ship-release` (pure Python releases locally via `uv build` and `uv publish`).

## 4. Package layout

```
plogic/
  terms.py      # Atom, Int, Float, Var, Struct; interning; list helpers
  reader.py     # tokenizer + operator-precedence parser, with line/col for errors
  writer.py     # canonical writeq-style output (spec in section 7)
  store.py      # bindings + trail; unify(); deref()
  solver.py     # Prolog: SLD resolution with explicit stacks, cut barriers, limits
  builtins.py   # control, arithmetic, comparison, type checks, atoms, findall, between...
  library.pl    # list predicates written in Prolog: member, append, reverse, nth0, ...
  datalog.py    # Datalog: safety + stratification checks, semi-naive bottom-up
  trace.py      # Prolog port events; Datalog provenance and explain()
  engine.py     # Engine class, check(), Result (the public API)
  cli.py        # `plogic check prog.pl "query"` -> JSON on stdout
  magics.py     # IPython %prolog / %%prolog (optional import)
tests/
  conformance/datalog.toml
  conformance/prolog.toml
  test_conformance.py   # loads the TOML files and runs every case
  test_*.py             # unit tests per module
```

## 5. Public API

```python
from plogic import Engine, check

eng = Engine(mode="prolog")            # or "datalog"
r = eng.consult(text)                  # Result: status "ok" or "error" (syntax, safety, stratification)
for sol in eng.query("parent(tom, X)"):   # iterator of dict[str, Term]; raises on error/limit
    ...
r = eng.check("parent(tom, X)", max_solutions=None)   # never raises; returns a Result
eng.register("llm_says", 2, fn)        # Python predicate (section 10)

r = check(program, query, mode="prolog", max_steps=1_000_000, max_depth=100_000,
          max_solutions=None, trace=False)            # one-shot helper
r.to_json()                            # str; r.to_dict() also available
```

**`Result` fields**

| Field | Type | Meaning |
| --- | --- | --- |
| `status` | `"ok" \| "error" \| "limit"` | `ok` includes "no solutions" (empty list) |
| `solutions` | `list[dict[str, str]]` | canonical text of each named query variable; partial if status is error/limit |
| `error` | `dict \| None` | `category`, `message`, and when known: `line`, `col`, `predicate` (`"foo/1"`), `culprit` |
| `steps` | `int` | inference count (one per goal resolution) |
| `trace` | `list \| None` | present only when `trace=True` (section 9) |

**Solution rules:** variables starting with `_` are not reported. Query variables left unbound are omitted. Unbound variables inside a value print as `_`. A ground query that succeeds gives `[{}]`.

**Solution order:** in Prolog mode, standard depth-first order. In Datalog mode, sorted by canonical text, so output is deterministic.

**Defaults:** `max_steps=1_000_000`, `max_depth=100_000`, `max_trace_events=10_000`.

## 6. Error and limit categories

| Category | Status | When |
| --- | --- | --- |
| `syntax_error` | error | parse failure; must include `line` (1-based, within the program text) |
| `existence_error` | error | unknown predicate; include `predicate` |
| `instantiation_error` | error | unbound argument where a value is needed |
| `type_error` | error | e.g. `X is foo + 1` |
| `evaluation_error` | error | e.g. division by zero |
| `unsupported_construct` | error | Datalog mode: compound terms, lists, cut, `is`, if-then-else, disjunction, `findall` |
| `unsafe_rule` | error | Datalog: head var or negated-literal var not bound by a positive body literal |
| `unstratified_negation` | error | Datalog: negation through recursion |
| `step_limit` / `depth_limit` | limit | budget exceeded |

Datalog checks run at `consult` time, and `check()` reports them as the result. Error messages should name the clause (its line number and text): a teacher model learns from "line 3: `next(X, Y) :- num(X), Y is X + 1.` uses `is/2`, which Datalog mode does not support", not from "error".

## 7. Canonical output (writer)

Matches SWI-Prolog `writeq` for everything in the tests:

- No spaces around operators: `1+2*3`, `a-1`. Parentheses only where precedence or associativity needs them: `(1+2)*3`, `a-(b-c)`.
- Lists: `[1,2,3]`, `[a|_]`, `[]`.
- Atoms are quoted when they don't match `[a-z][A-Za-z0-9_]*`, aren't all symbol characters, and aren't `[]`, `!`, `;` or `{}`: `'Hello World'`, `'Abc'`.
- Integers are arbitrary precision; floats use Python `repr` (`3.5`).

## 8. Language coverage

**Syntax:** facts, rules, `%` and `/* */` comments, quoted atoms, variables, integers, floats, `0'c` character codes, lists with `|`, and the ISO operator table for the operators below. No user-defined operators (`op/3`) in v0.1.

**Control:** `,` `;` `->` `\+` `!` `call/1..8` `true` `fail` `false`.

Cut semantics: cut is local to the clause body it appears in. It is opaque in `\+`, `call/N` and `findall`, and transparent through `,` `;` `->`. Each call records a cut barrier (the choicepoint-stack height at call time).

**Term comparison and unification:** `=` `\=` `==` `\==` `@<` `@>` `@=<` `@>=` `compare/3`. No occurs check.

**Arithmetic:** `is` `=:=` `=\=` `<` `>` `=<` `>=`. Operations: `+ - * / // mod rem ^ ** abs min max sign`, unary `-`, `gcd`, `msb`, `truncate`, `float`, `integer`.

Arithmetic traps to match SWI exactly:
- `//` truncates toward zero (not Python's floor).
- `mod` has the sign of the divisor; `rem` has the sign of the dividend.
- `int / int` gives an int when exact, otherwise a float.
- `^` on ints stays an int.

**Type checks:** `var` `nonvar` `atom` `number` `integer` `float` `atomic` `compound` `is_list` `ground`.

**Atoms:** `atom_chars` `atom_codes` `atom_length` `atom_number` `number_codes` `char_code` `atom_concat/3` (deterministic mode only in v0.1).

**All-solutions and ranges:** `findall/3`, `between/3`, `succ/2`, `length/2`.

**Library (in `library.pl`):** `member` `memberchk` `append/3` `reverse` `nth0` `nth1` `last` `sum_list` `max_list` `min_list` `msort` `sort/2` `exclude` `include` `maplist/2..4` `foldl/4..6`. `sort` and `msort` may be Python builtins for speed.

**Datalog mode accepts:** facts and rules over atoms and integers; variables; stratified `\+`; comparisons `= \= == \== < > =< >=` on bound arguments. Anything else is rejected with a precise category (section 6).

**Not in v0.1:** `assert/retract` (planned for v0.2, useful for AoC memoisation), `catch/throw` (v0.2), strings, modules, DCGs, tabling in Prolog mode, `op/3`, I/O.

## 9. Tracing and provenance

This is the main research feature. Keep it cheap when off: one `if` per step.

**Prolog mode, `trace=True`:** a list of port events, capped at `max_trace_events` with `truncated: true` when cut off.

```json
{"port": "call", "depth": 2, "goal": "ancestor(bob,_)"}
```

Ports are `call`, `exit`, `fail` and `redo`; goals are printed with the canonical writer.

**Datalog mode:** every derived fact keeps its first derivation (rule index, rule line, and the premise facts).

- `eng.explain("believes(sally,marble,basket)")` returns a proof tree as nested dicts.
- `Result.trace` holds the derivations in the order they were found.

**Step-checking helper (for GRPO rewards):**

```python
eng.follows(fact, from_facts=[...])
```

Returns True if one rule application derives `fact` from `from_facts` plus the program's facts. This lets a reward check each line of a model's trace, not just the final answer.

## 10. Python predicates

```python
def llm_says(question, answer):      # args arrive as Python values: atom->str, int->int, list->list, unbound->Var
    yield (question, "paris")        # yield tuples of values to unify with the arguments; yield nothing = fail

eng.register("llm_says", 2, llm_says)
```

- A function may also return `True`/`False` for a plain test.
- Exceptions inside the function become `error` results with category `python_error`, plus the message.
- Prolog mode only in v0.1. In Datalog mode, registered predicates come later, as external relations with declared input arguments.

## 11. Conformance test format

`tests/conformance/*.toml` holds an array of `[[case]]` tables:

| Key | Meaning |
| --- | --- |
| `name` | unique id |
| `modes` | `["prolog"]`, `["datalog"]` or both. The case runs once per mode and must give the same result. |
| `program` | Prolog text; the first line of the literal string is line 1 |
| `query` | goal text, without the final `.` |
| `order` | `"exact"` (default) or `"set"` |
| `options` | passed to `check()` (e.g. `max_steps`) |
| `ignore_vars` | query variables to drop before comparing |
| `expect.status` | `ok`, `error` or `limit` |
| `expect.solutions` | list of `{Var = "canonical text"}`; for errors and limits, the solutions produced before it stopped |
| `expect.category`, `line`, `predicate` | checked only when present |

`tests/test_conformance.py` parametrises one pytest case per (case, mode), with ids like `pl_cut_commits[prolog]`.

## 12. Phases

Each phase ends with `ship-test` green for the listed cases, plus unit tests for new modules, and one commit. Cases not yet reached may fail; select by name with `pytest -k`.

| # | Phase | Done when |
| --- | --- | --- |
| 1 | Scaffold: fastship project, `Result`, `check()` stub, conformance runner | runner collects all 48 cases; package installs with no deps |
| 2 | Terms, reader, writer | round-trip unit tests; `syntax_error_line_number`; writer unit tests for every format in section 7 |
| 3 | Store/unify + Prolog solver core: control constructs, cut, limits, `existence_error` | `pl_unify_*`, `pl_member_order`*, `pl_append_split`*, `pl_user_recursion`, `pl_cut_*`, `pl_negation_as_failure`, `pl_if_then_else`, `pl_disjunction`, `pl_step_limit`, `pl_left_recursion_hits_limit`, `pl_existence_error`, `dl_facts_query`, `dl_ground_query_*` (prolog mode) |
| 4 | Arithmetic, builtins, `library.pl`, error categories | every `pl_*` case, including `pl_deep_recursion` and `pl_long_list` in under 5 s each |
| 5 | Datalog mode: checks, stratification, semi-naive evaluation | every `dl_*` case in datalog mode |
| 6 | Tracing, `explain()`, `follows()` | unit tests: ancestor trace has the expected ports; Sally–Anne `explain` returns a correct proof tree; `follows` accepts a valid step and rejects an invalid one |
| 7 | Python predicates | unit tests for nondeterministic yield, True/False, exceptions → `python_error` |
| 8 | CLI and notebook magics (section 13) | magic tests via `IPython.testing` (skipped if IPython is missing); CLI JSON matches `check()` |
| 9 | Docs and release 0.1 | README with quick start for notebooks, AoC and verifier use; `ship-release` |

\* `member` and `append` live in `library.pl`, so phase 3 needs the library loader. Add it early with just these two predicates.

## 13. Notebook layer

```python
%load_ext plogic
```

```
%%prolog [-m datalog] [--reset] [-n kb]
parent(tom, bob).
...
```

The cell magic consults the cell into a named engine (default `kb`, mode `prolog`). It shows errors with category, line and clause text.

```
%prolog [-n kb] [-o var] [--limit N] [--trace] parent(tom, X)
```

The line magic shows solutions as a pandas DataFrame if pandas is installed, otherwise as an HTML table. Empty results say `false.`

- `-o var` stores the `Result` in the notebook namespace.
- Engines are also reachable from Python as `plogic.magics.engines["kb"]`, so code can assert facts parsed in Python (AoC) and then query from Prolog.

## 14. Later: Rust core (not in v0.1)

- Separate package `rustylog` (maturin/PyO3; fastship supports maturin via `ship-rs-init` and `ship-rs-build`, released through tag-triggered CI).
- It implements `reader`, `store`, `solver` and `datalog`, behind the same `check()`/`Engine` interface.
- `plogic` tries `import plogic_core` and falls back to pure Python. `PLOGIC_BACKEND=python|rust` forces a choice.
- The conformance suite runs against both backends. Add a benchmark script (deep recursion, naive reverse, a Datalog transitive closure) to measure the speed-up.

## 15. Working rules for the coding agent

- Read the relevant conformance cases before each phase. Write unit tests alongside the code.
- Do not add runtime dependencies or features outside this plan; list ideas in `NOTES.md` instead.
- Never weaken a conformance expectation. If SWI-Prolog and this plan disagree, report it.
- Keep error messages specific: they are training signal for models.
- After each phase, give a short summary: cases passing, anything skipped, and decisions made.
