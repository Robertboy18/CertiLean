/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Ownership.Reuse
import LeanCodegenTest.Ownership.Invariant

/-!
# Instances of the two arms of the `isShared` switch and the reuse switch

On `twoCell` (`tests/LeanCodegenTest/Ownership/Invariant.lean`): `outerCell` at address 0 with
the field `.heap 1` and count 1, `cell` at address 1 with count 1, and the token `.heap 0`.

* `twoCell_reuseOutcome_fast`: the fast paths of `State.CoversExcept.isShared_reuse`, keeping the
  field, with a `setTag` into the reuse cell 0.
* `twoCell_exclusiveArm_release`: `State.CoversExcept.exclusiveArm` dropping the field; the
  decrement frees cell 1 while the reuse cell 0 still has an edge to it.
* `twoCell_reuseOutcome_slow`: the slow paths of `State.CoversExcept.isShared_reuse`; the
  decrement of `.heap 0` frees cell 0, whose field is released after its increment, and the
  allocation of `ctorC` takes the field.
-/

namespace LeanCodegenTest.Ownership.Reuse

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Runtime
open LeanCodegenTest.Ownership.Invariant

/-- A constructor with one object field. -/
def ctorC : CtorInfo := { name := `C, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- `twoCell` covers the token `.heap 0` with no reuse cells. -/
theorem twoCell_coversExcept_token : twoCell.CoversExcept [] [.heap 0] [] :=
  twoCell_entry.covers.coversExcept []

/-- No reuse cells: the roots own all of them. -/
theorem cellsOwnedBy_nil (state : Runtime.State) (roots : List Runtime.Value) :
    state.CellsOwnedBy [] roots := fun _ hmem => by cases hmem

/-- The fast paths on `twoCell` keeping the field `.heap 1` of cell 0, with tag 1 set: the state
after the stores is a `State.ReuseOutcome` for `.heap 0` with the arguments `[.heap 1]`. -/
theorem twoCell_reuseOutcome_fast :
    (twoCell.replaceObject 0 (outerCell.withTag 1)).ReuseOutcome [] [.heap 1] [] 0 :=
  (State.CoversExcept.isShared_reuse (info := ctorC) (dropped := []) (stored := [])
    twoCell_coversExcept_token twoCell_entry.below (cellsOwnedBy_nil _ _) rfl rfl
    (List.Perm.refl _) List.not_mem_nil (List.Perm.refl _) (List.Perm.refl _)).1 rfl
    (Decrements.nil _) (CellStores.setTag (SetTag.constructor rfl rfl) (CellStores.nil _))
    (Heap.insert_self twoCell.heap 0 _) rfl

/-- The fast arm of the `isShared` switch on `twoCell` dropping the field `.heap 1`: its
decrement frees cell 1, and the state covers the token `.heap 0` with the reuse cell 0. -/
theorem twoCell_exclusiveArm_release :
    (twoCell.eraseObject 1).CoversExcept [0] [.heap 0] [] ∧
      (twoCell.eraseObject 1).heap 0 = some outerCell :=
  have h := State.CoversExcept.exclusiveArm (kept := []) twoCell_coversExcept_token
    twoCell_entry.below (cellsOwnedBy_nil _ _) rfl rfl rfl (List.Perm.refl _) List.not_mem_nil
    (Decrements.cons (ReferenceDecrement.genericHeap rfl
      (.tail (SynchronousReleaseStep.final rfl .singleThreaded rfl) (.refl _ _)))
      (Decrements.nil _))
  ⟨h.1, h.2.2.1⟩

/-- `twoCell` after the increment of `.heap 1`: cell 1 has count 2. -/
def slowMiddle : Runtime.State := twoCell.replaceObject 1 (cell.withReferences (.singleThreaded 2))

/-- `slowMiddle` after the decrement of `.heap 0`: cell 0 is freed and cell 1 has count 1. -/
def slowFinal : Runtime.State :=
  (slowMiddle.eraseObject 0).replaceObject 1 (cell.withReferences (.singleThreaded 1))

/-- The slow paths on `twoCell`: the increment of `.heap 1`, the decrement of `.heap 0`, which
frees cell 0 and releases its field, and the allocation of `ctorC` with `[.heap 1]` end in a
`State.ReuseOutcome` for the new cell 2 with the same arguments as `twoCell_reuseOutcome_fast`. -/
theorem twoCell_reuseOutcome_slow :
    (slowFinal.allocateConstructor ctorC [.heap 1]).1.ReuseOutcome [] [.heap 1] [] 2 :=
  (State.CoversExcept.isShared_reuse (info := ctorC) (dropped := []) (stored := [])
    twoCell_coversExcept_token twoCell_entry.below (cellsOwnedBy_nil _ _) rfl rfl
    (List.Perm.refl _) List.not_mem_nil (List.Perm.refl _) (List.Perm.refl _)).2
    (middle := slowMiddle) (final := slowFinal)
    (Increments.cons (Increment.heap rfl) (Increments.nil _))
    (ReferenceDecrement.genericHeap rfl
      (.tail (SynchronousReleaseStep.final rfl .singleThreaded rfl)
        (.tail (SynchronousReleaseStep.nonfinal rfl rfl) (.refl _ _))))
    List.not_mem_nil (by decide) (by decide)

end LeanCodegenTest.Ownership.Reuse
