/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Values at the opaque platform word size for `certify --bridge`

`audit/bridge/certify/tests/run.sh` (check `wordsize`) runs `certify --bridge`
on two functions whose value at the point Lean's kernel does not reduce to a numeral, because
`System.Platform.numBits` is opaque (`(getNumBits ()).val`; Init states only `numBits_eq :
numBits = 32 ∨ numBits = 64`). `ret` is `LeanCodegenTest.Corpus.Random.sample05`: its `USize`
result `200` has the `toNat` `200 % 2 ^ numBits`, which stops at `decide (2 ^ numBits ≤ 200)`.
`arg` is `Random.sample29` over `pick`, `Random.sample00`: it compares a `USize` argument with
`4294967295`, which stops at the projection `.toBitVec.toFin.1` of that literal. The bridge's
`natValue` gives the value at both points with an equation, by the cases of `numBits_eq` where the
two cases agree, and `entryAtPoint` proves the entry at the point along it. The solver's refusals
(a value that differs between 32 and 64 bits) are tested in `WordSizeUnit.lean`. Like the corpus,
the module imports only `Init`; `certify` states the certificates.
-/

set_option linter.unusedVariables false

namespace BridgeWordSize

/-- `Random.sample05`: a `USize` result, `200` at the point `(0, false)`. -/
def ret (x0 : UInt32) (x1 : Bool) : USize :=
  (if x0 < (if x0 == 1 then x0 else x0) then (200 - 0) else (if x1 then 0 else 200))

/-- `Random.sample00`: a `UInt64` result, one value above `2 ^ 63`. -/
def pick (x0 : Bool) : UInt64 :=
  (if x0 then 18446744073709551615 else 1)

/-- `Random.sample29`: a `USize` argument compared with `2 ^ 32 - 1`, `1` at the point `(0, 0)`. -/
def arg (x0 : USize) (x1 : USize) : UInt64 :=
  (pick ((x0 == 4294967295 : Bool)))

end BridgeWordSize
