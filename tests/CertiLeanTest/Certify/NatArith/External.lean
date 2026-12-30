/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the route of the calls of the exported `Nat` runtime functions

`shlOf` (`x <<< y`), `powOf` (`x ^ y`), `gcdOf` (`x.gcd y`), `log2Of` (`x.log2`), `powModOf`
(`x.powMod y m`) and `predOf` (`x.pred`) call `Nat.shiftLeft`, `Nat.pow`, `Nat.gcd`, `Nat.log2`,
`Nat.powMod` and `Nat.pred`, which are no kinds of the table of the Nat arithmetic: their C
functions `lean_nat_shiftl`, `lean_nat_pow`, `lean_nat_gcd`, `lean_nat_log2`, `lean_nat_powmod` and
`lean_nat_pred` have no header row, and the bodies are certified on the route of the calls of these
functions (`NatCallRefines`, `shlOf_natCallRefines`, `powOf_natCallRefines`,
`gcdOf_natCallRefines`, `log2Of_natCallRefines`, `powModOf_natCallRefines`,
`predOf_natCallRefines`). They are examples of that route: one contract family
(`Contract.NatCall.family`) for every operation of the table.
-/

namespace CertiLeanTest.Certify.NatArith

/-- The left shift of two naturals: its compiled body is the call of `Nat.shiftLeft`. -/
def shlOf (x y : Nat) : Nat := x <<< y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shlOf

/-- The claim of `shlOf`: at the source model with the calls of the table of the exported `Nat`
runtime functions, under the MPZ tie at every ghost of the route, in the generated program, whose
definitions at the C names of the table are none or the externals of their contracts
(`NatExternal.Externals`). -/
theorem shlOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines shlOf.certified.program shlOf.certified.function
      shlOf.certified.declaration shlOf.certified.code :=
  shlOf.certified.refines

/-- The power of two naturals: its compiled body is the call of `Nat.pow`. -/
def powOf (x y : Nat) : Nat := x ^ y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powOf

/-- The claim of `powOf`, on the route of `shlOf`. -/
theorem powOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines powOf.certified.program powOf.certified.function
      powOf.certified.declaration powOf.certified.code :=
  powOf.certified.refines

/-- The greatest common divisor of two naturals: its compiled body is the call of `Nat.gcd`. -/
def gcdOf (x y : Nat) : Nat := x.gcd y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcdOf

/-- The claim of `gcdOf`, on the route of `shlOf`. -/
theorem gcdOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines gcdOf.certified.program gcdOf.certified.function
      gcdOf.certified.declaration gcdOf.certified.code :=
  gcdOf.certified.refines

/-- The binary logarithm of a natural: its compiled body is the call of `Nat.log2`, an operation of
the table with one argument. -/
def log2Of (x : Nat) : Nat := x.log2

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean log2Of

/-- The claim of `log2Of`, on the route of `shlOf`. -/
theorem log2Of_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines log2Of.certified.program log2Of.certified.function
      log2Of.certified.declaration log2Of.certified.code :=
  log2Of.certified.refines

/-- The modular power of three naturals: its compiled body is the call of `Nat.powMod`, the one
operation of the table with three arguments. -/
def powModOf (x y m : Nat) : Nat := x.powMod y m

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powModOf

/-- The claim of `powModOf`, on the route of `shlOf`. -/
theorem powModOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines powModOf.certified.program powModOf.certified.function
      powModOf.certified.declaration powModOf.certified.code :=
  powModOf.certified.refines

/-- The predecessor of a natural: its compiled body is the call of `Nat.pred`. -/
def predOf (x : Nat) : Nat := x.pred

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean predOf

/-- The claim of `predOf`, on the route of `shlOf`. -/
theorem predOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines predOf.certified.program predOf.certified.function
      predOf.certified.declaration predOf.certified.code :=
  predOf.certified.refines

end CertiLeanTest.Certify.NatArith
