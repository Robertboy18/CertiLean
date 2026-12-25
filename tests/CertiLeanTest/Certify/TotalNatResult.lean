/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` of the callee route at a `Nat` result

`certilean` states `f.certified.total` in every runtime interface for a function of the callee
route whose parameters are `Nat` values and scalars and whose result is a `Nat`
(`Tactic.Certify.calleeNatTotalTheorem?`,
`EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates`): every execution
of a call of the Clight function on the tagged words of `Nat` values below `2 ^ 63` and the words
of the scalars ends, and every outcome is the tagged word `lean_box(n)`
(`Source.Claim.MemRep.nat`) of the value `n` of the function. The proof runs the call in the
silent runtime interface (`Concrete.Runtime.Interface.silent`, no external call), so the literals
that the body builds with the header's `lean_unsigned_to_nat` take its small branch, and the
external `lean_big_usize_to_nat` of its large branch is not called.

* `fiveOfNat : Nat → Nat` (a straight-line constant at a `Nat` parameter).

The `cases` blocks with a `Nat` result on scalar parameters (`Tone.ctorIdx`) are the tests of
`TotalNat.lean`.
-/

namespace CertiLeanTest.Certify.TotalNatResult

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-- The natural number `5`, ignoring a natural number. -/
def fiveOfNat (_ : Nat) : Nat := 5

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fiveOfNat

/-- Lean source → C correctness for `fiveOfNat`, in every runtime interface: every execution of a call of
its Clight function on the tagged word of a natural number below `2 ^ 63` ends, and every outcome
is the tagged word of `5`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem fiveOfNat.certified.program runtime fiveOfNat.certified.function)
      (clightCallInputs fiveOfNat.certified.program runtime fun x : Fin (2 ^ 63) =>
        List.map Immediate.clight [Immediate.tagged x.val])
      (clightValueOutputs fiveOfNat.certified.program runtime
        (MemRep.nat.holds CompCert.V318.Concrete.Memory.empty)
        (MemRep.nat.functional CompCert.V318.Concrete.Memory.empty))
      (fun x => fiveOfNat x.val) :=
  fiveOfNat.certified.total runtime

#check @fiveOfNat.certified.total

/--
info: 'CertiLeanTest.Certify.TotalNatResult.fiveOfNat.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fiveOfNat.certified.total

end CertiLeanTest.Certify.TotalNatResult
