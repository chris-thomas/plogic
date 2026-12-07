# Notes

Ideas kept out of v0.1 because PLAN.md doesn't list them:

- `functor/3`, `arg/3`, `=../2`, `copy_term/2`, `forall/2`, `callable/1`: standard, and models will reach for them.
- Bitwise arithmetic (`/\`, `\/`, `xor`, `<<`, `>>`, `\`): the reader parses them, but evaluating them gives `type_error(evaluable)`. Useful for Advent of Code.

Known differences from SWI-Prolog (checked against SWI-Prolog 11.0.1):

- SWI-Prolog 7+ distinguishes the reserved `[]` from the atom `'[]'`; plogic treats them as the same atom, as ISO does.
- `"abc"` is a code list, as in ISO. SWI-Prolog 7+ reads it as a string object unless `double_quotes` is set to `codes`; `tools/verify_swi.py` sets it.
- `catch/3` follows ISO: bindings made since the `catch/3` call are undone before the catcher is unified with the ball. SWI-Prolog (documented) tries the catcher first, so a catcher variable that an inner `catch/3` bound can stop it matching.
- `retract/1` on an unknown predicate fails, as in ISO. In SWI-Prolog it can instead succeed and make the predicate dynamic, if a compiled clause or query already mentions the predicate.
- Text builtins given a compound (`atom_length(f(a), N)`, `atom_concat(f(a), b, X)`) raise `type_error(atomic, f(a))`; SWI-Prolog says `type_error(string, f(a))`.
- The writer brackets a few terms SWI-Prolog leaves bare. These come from SWI 7's dict syntax, where `tag{...}` is a dict, so SWI writes `-dynamic{}` and `\\+{}< x` without brackets. plogic writes `-(dynamic{})` and `(\\+{})< x`, which read back the same in both. `tools/difftest.py` reports these as `terms` mismatches (about 2 in 1,000).
- Tabled predicates return their answers in the order plogic found them; SWI-Prolog returns them in its answer-trie order. `tools/difftest.py` compares tabled queries as sets.
- Tables last for one query. SWI-Prolog keeps them until `abolish_all_tables/0` and, without incremental tabling, can return answers that are stale after `assertz` or `retract`.
- There is no string type. `split_string/4`, `atom_string/2`, `number_string/2` (second argument unbound), `string_codes/2` and `format(string(S), ...)` give code lists where SWI-Prolog gives strings. `tools/difftest.py` compares them after `atom_codes/2`.
- Errors that `catch/3` sees have the ISO formal term that SWI uses, but the context is `context(Name/Arity, Message)` with plogic's message, so compare only the formal term.

`tools/verify_swi.py` checks the conformance expectations and `tools/compare_writer.py` checks the writer against a local `swipl`.
`tools/difftest.py` runs random programs and queries through both engines and reports every disagreement; `tests/conformance/generated.toml` holds cases it produced on which the two agree.
