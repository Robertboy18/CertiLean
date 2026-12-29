/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Field reads and defaults that release the argument -/

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.DataValue.getBoolEx

example := Lean.DataValue.getBoolEx.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.ReducibilityHints.getHeightEx

example := Lean.ReducibilityHints.getHeightEx.certified.total

open Lean Compiler.LCNF CertiLean.EndToEnd.Field

/-- An unchecked decrement is invalid for an immediate constructor,
even when the subsequent literal would give the correct result. -/
example (x : FVarId) (tail : Code .impure) :
    ownedLiteral? x ⟨0, 0, 0, 0⟩ (.dec x 1 false false none tail) = none := by
  simp [ownedLiteral?, guard]

/-- A known count must agree with the checked constructor layout. -/
example (info : CtorInfo) (value : CertiLean.Runtime.Scalar) (offset : Nat)
    (x : FVarId) (l : LetDecl .impure) (check : Bool) :
    ¬ CheckedDrop true value info offset x
      (.let l (.dec x 1 check false (some (info.size + 1)) (.return l.fvarId))) := by
  simp [CheckedDrop, beq_iff_eq]
