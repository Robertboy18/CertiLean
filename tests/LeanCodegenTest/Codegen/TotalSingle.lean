/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `f.codegen.total` of the callee route at a result type with one value

`certify_codegen` states `f.codegen.total` in every runtime interface for a function of the callee
route whose result type has one value (`Tactic.Codegen.singleValued?`) and whose Clight body
returns `lean_box(0)` (`Tactic.Codegen.calleeNatTotalTheorem?`,
`EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates` at the tagged
index `0`): every execution of a call of the Clight function on the words of the arguments ends,
and every outcome is the tagged word `lean_box(0)` (`Source.Claim.MemRep.nat` at `0`).
`Nullary.lean` has `Unit`, a structure without fields and `Inhabited Unit` at a byte parameter or
none; these are one example each of the other parameters and result types:

* `unitOfNat : Nat → Unit`, a `Nat` parameter passed tagged below `2 ^ 63`: a `total`, and no
  `returnsValue`, which certify states only when every parameter is a scalar;
* `unitOfMixed : Nat → UInt32 → Unit`, a `Nat` parameter beside a scalar one: a `total`;
* `unitSub : UInt8 → {u : Unit // True}`, a subtype of `Unit`, which Lean represents by its value:
  a `total` and a `returnsValue`;
* `proofOf : UInt8 → Proof`, a structure in `Type` whose only field is a proof: a `total` and a
  `returnsValue`;
* `unitOfChar : Char → PUnit`, a `Char` parameter: a `total` and a `returnsValue`;
* `pairOf : UInt8 → Unit × Token`: its type has one value too, but Lean represents it by a
  constructor object with two fields, not by `lean_box(0)`, so it has no `total`.
-/

namespace LeanCodegenTest.Codegen.TotalSingle

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd

/-- The unit, ignoring a natural number. -/
def unitOfNat (_ : Nat) : Unit := ()

/-- The unit, ignoring a natural number and a word. -/
def unitOfMixed (_ : Nat) (_ : UInt32) : Unit := ()

/-- The unit as an element of a subtype of `Unit`, ignoring a byte. -/
def unitSub (_ : UInt8) : {_u : Unit // True} := ⟨(), trivial⟩

/-- A structure in `Type` whose only field is a proof, so it has one value. -/
structure Proof : Type where
  /-- The proof. -/
  holds : 1 = 1

/-- The proof structure, ignoring a byte. -/
def proofOf (_ : UInt8) : Proof := ⟨rfl⟩

/-- The unit of `PUnit`, ignoring a character. -/
def unitOfChar (_ : Char) : PUnit.{1} := ⟨⟩

/-- A structure without fields. -/
structure Token where

/-- The pair of the unit and the token, ignoring a byte. -/
def pairOf (_ : UInt8) : Unit × Token := ((), {})

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen unitOfNat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen unitOfMixed

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen unitSub

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen proofOf

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen unitOfChar

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pairOf

/-- Level 3 at Clight for `unitOfNat`, in every runtime interface: every execution of a call of
its Clight function on the tagged word of a natural number below `2 ^ 63` ends, and every outcome
is `lean_box(0)`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem unitOfNat.codegen.program runtime unitOfNat.codegen.function)
      (clightCallInputs unitOfNat.codegen.program runtime fun x : Fin (2 ^ 63) =>
        List.map Immediate.clight [Immediate.tagged x.val])
      (clightValueOutputs unitOfNat.codegen.program runtime
        (fun _ => MemRep.nat.holds CompCert.V318.Concrete.Memory.empty 0) fun _ _ _ _ _ => rfl)
      (fun x => unitOfNat x.val) :=
  unitOfNat.codegen.total runtime

/-- The call of the Clight function of `unitSub` on a byte returns the scalar of `lean_box(0)`. -/
example (x : UInt8) :
    Returns unitSub.codegen.program unitSub.codegen.function [Runtime.Scalar.uint8 x]
      (Runtime.Scalar.uint64 (CompCert.V318.Concrete.Runtime.taggedWord 0)) :=
  unitSub.codegen.returnsValue x

/-- The call of the Clight function of `unitOfChar` on a character returns the scalar of
`lean_box(0)`. -/
example (c : Char) :
    Returns unitOfChar.codegen.program unitOfChar.codegen.function [Runtime.Scalar.uint32 c.val]
      (Runtime.Scalar.uint64 (CompCert.V318.Concrete.Runtime.taggedWord 0)) :=
  unitOfChar.codegen.returnsValue c

/--
info: 'LeanCodegenTest.Codegen.TotalSingle.unitOfMixed.codegen.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitOfMixed.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalSingle.proofOf.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proofOf.codegen.total

/-- error: Unknown constant `LeanCodegenTest.Codegen.TotalSingle.unitOfNat.codegen.returnsValue` -/
#guard_msgs in
#check unitOfNat.codegen.returnsValue

/-- error: Unknown constant `LeanCodegenTest.Codegen.TotalSingle.pairOf.codegen.total` -/
#guard_msgs in
#check pairOf.codegen.total

end LeanCodegenTest.Codegen.TotalSingle
