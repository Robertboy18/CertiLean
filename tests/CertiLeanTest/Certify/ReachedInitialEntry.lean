/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The claims at reached memories from the initial memory at scalar parameters

When every parameter of a certified function has a scalar type, certify adds, after each claim
`n_reached` at the reached memories (`EndToEnd.CountedReachedRuns`), the claim
`n_reached_initial`: `EndToEnd.ScalarEntry` of the declaration and
`EndToEnd.CountedReachedInitialRuns`, the same runs from the initial memory of the program with
the reached fact proved (`EndToEnd.CountedReachedRuns.initialRuns`,
`ShapedReached.addInitial?`). The array literals `singleByte` (a `UInt8`) and `pairWord` (two
`UInt32`) on the array route are examples; `singleNat`, whose `Nat` parameter is an object, keeps
only its claim at the reached memories.
-/

namespace CertiLeanTest.Certify.ReachedInitialEntry

open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (MpzGhost)

/-- The literal `#[a]` at a byte. -/
def singleByte (a : UInt8) : Array UInt8 := #[a]

/-- The literal `#[a, b]` at two words. -/
def pairWord (a b : UInt32) : Array UInt32 := #[a, b]

/-- The literal `#[a]` at a natural number, an object parameter. -/
def singleNat (a : Nat) : Array Nat := #[a]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean singleByte

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean singleNat

/-- The claim of `singleByte` from the initial memory, at every ghost. -/
example := (singleByte.certified.refines_reached_initial : ∀ _ : MpzGhost,
  ScalarEntry singleByte.certified.declaration
    (CountedReachedInitialRuns singleByte.certified.program _ _ _ _ singleByte.certified.function
      singleByte.certified.declaration singleByte.certified.code))

/-- The claim of `pairWord` from the initial memory, at every ghost. -/
example := (pairWord.certified.refines_reached_initial : ∀ _ : MpzGhost,
  ScalarEntry pairWord.certified.declaration
    (CountedReachedInitialRuns pairWord.certified.program _ _ _ _ pairWord.certified.function
      pairWord.certified.declaration pairWord.certified.code))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms singleByte.certified.refines_reached_initial pairWord.certified.refines_reached_initial

/-- `singleNat` has its claim at the reached memories and none from the initial memory. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    unless env.contains ``singleNat.certified.refines_reached do
      throwError "no claim at the reached memories"
    if env.contains
        `CertiLeanTest.Certify.ReachedInitialEntry.singleNat.certified.refines_reached_initial then
      throwError "a claim from the initial memory at an object parameter"
  trivial

end CertiLeanTest.Certify.ReachedInitialEntry
