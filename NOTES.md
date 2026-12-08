# Notes

Ideas kept out of v0.1 because PLAN.md doesn't list them:

- Bitwise arithmetic (`/\`, `\/`, `xor`, `<<`, `>>`, `\`): the reader parses them, but evaluating them gives `type_error(evaluable)`. Useful for Advent of Code.

Known differences from SWI-Prolog (checked against SWI-Prolog 11.0.1):

- SWI-Prolog 7+ distinguishes the reserved `[]` from the atom `'[]'`; plogic treats them as the same atom, as ISO does.
- plogic's list cells are `'.'/2` internally, but `functor/3`, `=../2` and standard order treat them as `'[|]'`, and `'[|]'(H, T)` reads as a list cell, as in SWI-Prolog 7. `'.'(H, T)` also reads as a list cell; in SWI-Prolog 7 it does not.
- `\X^Body` lambdas work as in the older yall and Logtalk. SWI-Prolog 9 and later dropped them, so `tools/difftest.py` doesn't check them.
- SWI-Prolog 11 can answer differently when a goal is inside a consulted clause and when it is run directly: `r(X) :- ((q(Z,Z) ; 2\=1) -> q(Z,Z) ; fail).` succeeds with no `q(Z,Z)` facts, while the same goal at the top level fails (its compiler warns "Test is always true"). plogic gives the top-level answer both ways. `tools/difftest.py` reports these as `control` mismatches (about 1 in 5,000).
- `catch/3` follows ISO: bindings made since the `catch/3` call are undone before the catcher is unified with the ball. SWI-Prolog (documented) tries the catcher first, so a catcher variable that an inner `catch/3` bound can stop it matching.
- `retract/1` on an unknown predicate fails, as in ISO. In SWI-Prolog it can instead succeed and make the predicate dynamic, if a compiled clause or query already mentions the predicate.
- Text builtins given a compound (`atom_length(f(a), N)`, `atom_concat(f(a), b, X)`) raise `type_error(atomic, f(a))`; SWI-Prolog says `type_error(string, f(a))`.
- The writer brackets a few terms SWI-Prolog leaves bare. These come from SWI 7's dict syntax, where `tag{...}` is a dict, so SWI writes `-dynamic{}` and `\\+{}< x` without brackets. plogic writes `-(dynamic{})` and `(\\+{})< x`, which read back the same in both. `tools/difftest.py` reports these as `terms` mismatches (about 2 in 1,000).
- Tabled predicates return their answers in the order plogic found them; SWI-Prolog returns them in its answer-trie order. `tools/difftest.py` compares tabled queries as sets.
- Tables last for one query. SWI-Prolog keeps them until `abolish_all_tables/0` and, without incremental tabling, can return answers that are stale after `assertz` or `retract`.
- Errors that `catch/3` sees have the ISO formal term that SWI uses, but the context is `context(Name/Arity, Message)` with plogic's message, so compare only the formal term.

`tools/verify_swi.py` checks the conformance expectations and `tools/compare_writer.py` checks the writer against a local `swipl`.
`tools/difftest.py` runs random programs and queries through both engines and reports every disagreement; `tests/conformance/generated.toml` holds cases it produced on which the two agree.
