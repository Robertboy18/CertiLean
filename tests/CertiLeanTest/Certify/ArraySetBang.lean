/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Owned

/-! # Successful checked stores and the two failure checks in lean_array_set -/

open CertiLean.Runtime
open CertiLean.Source.Model (ArrayOp OwnedOp)
open CertiLean.Tactic.Certify

namespace CertiLeanTest.Certify.ArraySetBang

/-- Erasing any proof of the bounds gives exactly the checked store. This
covers both the in-place update and copying a shared array. -/
theorem erase {α x proof r : Value} {a : Address} {i : Nat} {s t : State} :
    ArrayOp.CountedStep .set [α, .heap a, .tagged i, x, proof] s t r ↔
      OwnedOp.SetBang [α, .heap a, .tagged i, x] s t r := by
  constructor
  · intro step
    exact ⟨_, _, _, _, rfl, ArrayOp.countedSet_iff.mpr (ArrayOp.countedSet_iff.mp step)⟩
  · rintro ⟨_, _, _, _, same, step⟩
    cases same
    exact ArrayOp.countedSet_iff.mpr (ArrayOp.countedSet_iff.mp step)

/-- A non-scalar index cannot be passed off as a successful checked store. -/
theorem heapIndex {α x r : Value} {a b : Address} {s t : State} :
    ¬ OwnedOp.SetBang [α, .heap a, .heap b, x] s t r := by
  rintro ⟨_, _, _, _, same, -⟩
  cases same

/-- Copying a shared array cannot make an out-of-bounds index admissible. -/
theorem outOfBounds {α x r : Value} {a : Address} {s t : State} {i n c : Nat} {o xs}
    (read : s.heap a = some o) (payload : o.payload = .array n c xs) (past : n ≤ i) :
    ¬ OwnedOp.SetBang [α, .heap a, .tagged i, x] s t r := by
  intro step
  obtain ⟨_, _, _, _, found, held, below⟩ := step.below
  cases Option.some.inj (read.symm.trans found)
  cases payload.symm.trans held
  exact Nat.not_lt_of_ge past below

#assert_axioms erase heapIndex outOfBounds OwnedOp.preserves OwnedOp.call_iff
  OwnedOp.extension_iff OwnedOp.unchanged OwnedOp.setBang_iff OwnedOp.lookup_setBang
  OwnedOp.lookup_unchanged OwnedOp.Step.unique
#assert_axioms OwnedCall.within OwnedCall.refines CertiLean.EndToEnd.ownedTables
  CertiLean.EndToEnd.Closing.Input.checkedArrayModuleCallRefinesOver
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySetBangEntry_below
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.arraySetBangEntry_of_inPlace

/-- The second store uses the array produced by the first. -/
def twice (xs : Array Nat) (i j x y : Nat) := (xs.set! i x).set! j y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twice

end CertiLeanTest.Certify.ArraySetBang
