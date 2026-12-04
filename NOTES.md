# Notes

Ideas kept out of v0.1 because PLAN.md doesn't list them:

- `functor/3`, `arg/3`, `=../2`, `copy_term/2`, `forall/2`, `callable/1`: standard, and models will reach for them.
- Bitwise arithmetic (`/\`, `\/`, `xor`, `<<`, `>>`, `\`): the reader parses them, but evaluating them gives `type_error(evaluable)`. Useful for Advent of Code.
- The writer puts operators above 999 inside arguments in ISO parentheses (`f((a;b))`). SWI may print `f(a;b)`; check this with `tools/verify_swi.py` once SWI-Prolog is available.
