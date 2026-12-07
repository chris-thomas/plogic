# plogic-rs

A Rust port of plogic, built as the Python extension module `plogic_rs`. With
`PLOGIC_BACKEND=rust` set, `plogic.Engine` runs here instead of in Python: `consult`, `check`,
`query` and `register` in Prolog mode, and `consult`, `check`, `query`, `explain` and `follows` in
Datalog mode.

The port follows the Python engine step for step: the same answers, error dicts and messages,
traces, derivations and step counts, so `max_steps` budgets mean the same thing in both.

## Speed

Seconds, with identical step counts in both engines:

| Benchmark | Python | Rust | Speed-up |
|---|---|---|---|
| naive reverse | 0.567 | 0.027 | ×21 |
| a counting loop | 2.96 | 0.103 | ×29 |
| fib | 0.51 | 0.026 | ×20 |
| `between` + `findall` | 1.47 | 0.113 | ×13 |
| Datalog: transitive closure of a 200-edge chain (20,100 answers) | 0.272 | 0.053 | ×5 |
| Datalog: computing that model, then `explain` | 0.150 | 0.012 | ×12 |

The closure query's time is mostly spent building its 20,100 answers as Python dicts.

## Build and use

```sh
pip install maturin
cd rust && maturin develop --release   # into the active virtualenv
PLOGIC_BACKEND=rust python -c "import plogic; print(plogic.check('p(1). p(2).', 'p(X)'))"
```

On Windows, building needs Rust's MSVC toolchain and the Visual Studio C++ Build Tools; set the
variable with `$env:PLOGIC_BACKEND="rust"` (PowerShell) or `set PLOGIC_BACKEND=rust` (cmd). The
`Rust backend` GitHub workflow builds and tests the extension on Linux, Windows and macOS, and
builds wheels for all three, which it keeps as downloadable artifacts.

The parser, writer and Python conversions are recursive, but they move to a fresh heap-allocated
stack segment when the thread's stack runs low (the `stacker` crate), so deeply nested terms work
the same on small thread stacks (1 MiB on Windows) as on large ones, up to the nesting limit of
20,000 levels.

`plogic_rs.Engine` (Prolog) and `plogic_rs.Datalog` can also be used directly: `consult(text)`
returns `None` or an error dict, and `check(query, ...)` returns the dict that
`plogic.Result.to_dict()` gives.

## How it is checked

- `PLOGIC_BACKEND=rust pytest tests` runs the whole test suite, including the conformance cases,
  against the Rust engine.
- `python tools/compare_rust.py --part syntax` compares the reader and writer with Python's on
  every conformance query and program, random terms, and corrupted text (for syntax errors).
- `python tools/compare_rust.py --part engine [--trace]` compares whole `check()` results (status,
  solutions, error dicts, step counts and traces) on the conformance cases and random programs.
- `python tools/compare_rust.py --part datalog` compares Datalog mode: `check()` with derivation
  traces, `query()`, `explain`, `follows`, and a second consult, on the conformance cases and
  random rule sets (including unsafe, unstratified and unsupported ones).
- `python tools/difftest.py --engine rust [--mode datalog --kinds datalog]` checks random programs
  against SWI-Prolog.

## Layout

| File | Port of | Contents |
|---|---|---|
| `term.rs` | terms.py, store.py | terms, the variable store and trail, unification, standard order |
| `reader.rs`, `writer.rs` | reader.py, writer.py | tokenizer, operator-precedence parser, SWI-exact output |
| `arith.rs` | builtins.py | arithmetic with SWI-Prolog's edge cases and big integers |
| `solver.rs` | solver.py, errors.py | the machine: frames, choicepoints, control constructs, catch/throw |
| `builtins.rs`, `text.rs`, `database.rs`, `tabling.rs` | the modules of the same names | builtin predicates |
| `engine.rs` | engine.py | consult (directives, tabling declarations) and check |
| `datalog.rs` | datalog.py | Datalog mode: checks, stratification, semi-naive evaluation, provenance |
| `py.rs` | — | the Python bindings, and Python predicates (`register`) |

Terms are reference-counted trees; every walk over a term is iterative (or recursive only to a
fixed depth), so deep terms and long lists don't overflow the stack.
