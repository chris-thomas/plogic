# Notes

Ideas kept out of v0.1 because PLAN.md doesn't list them:

- `functor/3`, `arg/3`, `=../2`, `copy_term/2`, `forall/2`, `callable/1`: standard, and models will reach for them.
- Bitwise arithmetic (`/\`, `\/`, `xor`, `<<`, `>>`, `\`): the reader parses them, but evaluating them gives `type_error(evaluable)`. Useful for Advent of Code.

Known differences from SWI-Prolog (checked against SWI-Prolog 11.0.1):

- SWI-Prolog 7+ distinguishes the reserved `[]` from the atom `'[]'`; plogic treats them as the same atom, as ISO does.
- The reader doesn't accept SWI's special float syntax (`1.0Inf`, `1.5NaN`), although the writer produces it.
- `"abc"` is a code list, as in ISO. SWI-Prolog 7+ reads it as a string object unless `double_quotes` is set to `codes`; `tools/verify_swi.py` sets it.
- Errors that `catch/3` sees have the ISO formal term that SWI uses, but the context is `context(Name/Arity, Message)` with plogic's message, so compare only the formal term.

`tools/verify_swi.py` checks the conformance expectations and `tools/compare_writer.py` checks the writer against a local `swipl`.
