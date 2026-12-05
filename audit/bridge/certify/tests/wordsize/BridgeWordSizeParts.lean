/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Values at the opaque platform word size through the kernel's operations on numbers

`audit/bridge/certify/tests/run.sh` (check `wordsize-parts`) runs
`certify --bridge` on two functions whose value at the point `natValue`'s first search does not
find. `parts` is
`LeanCodegenTest.Corpus.RandomSeed9.sample25`: `(4294967295 - 7) &&& 1` in `USize`, `0`; Lean's
`whnf` unfolds the subtraction and the conjunction of bits over `2 ^ numBits` into their recursion,
so the word size's cases are split at `2 ^ numBits`, whose values differ (`4294967296` and
`18446744073709551616`). `nested` is `RandomSeed9.sample66`: `200 - ((if x0 < 7 then 1 else 0) *
1)` in `UInt64` at the `USize` point `(0, 0)`, `199`; the first search's cases recurse past the
recursion depth. The second search (`arithValue?`) keeps the kernel's operations on numbers as
operations, computes them on numerals, and splits the cases at the term that is left; both values
are found with an equation. Like the corpus, the module imports only `Init`; `certify` states the
certificates.
-/

set_option linter.unusedVariables false

namespace BridgeWordSizeParts

/-- `RandomSeed9.sample25`: a `USize` result computed from `USize` literals, `0` at the point `0`. -/
def parts (x0 : UInt16) : USize :=
  ((4294967295 - 7) &&& 1)

/-- `RandomSeed9.sample66`: a `UInt64` result that compares a `USize` argument, `199` at the point
`(0, 0)`. -/
def nested (x0 : USize) (x1 : USize) : UInt64 :=
  (200 - ((if x0 < 7 then 1 else 0) * (let y28 : USize := x1; 1)))

end BridgeWordSizeParts
