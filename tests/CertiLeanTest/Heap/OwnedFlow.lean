/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.OwnedFlowCheck
import CertiLeanTest.Heap.ResetCell

/-!
# Instances of the owned locals along the code

The state is `twoCell` (`CertiLeanTest.Ownership.Invariant`): the local `p` reads `.heap 0`, the
object `outerCell` at 0 has count 1 and the one field `.heap 1`, and the object `cell` at 1 has
count 1 and no field.

* `projectThenDec_ownedFlow`: the body `let z := oproj[0] p; inc z; dec[ref] p; return z` has an
  `OwnedFlow` from the owned local `p` with headroom 1, from `ownedFlowCheck`: the projection keeps
  `[p]`, `inc z` owns `z` and `dec p` drops `p`.
* `twoCell_boxed`: the owned local `p` of `twoCell` holds no unboxed scalar, in every context.
* `twoCell_holds`: `OwnedFlow.Holds` of that body at `twoCell`, in every context.
* `dropThenUnreach_holds` and `dropP_decrementReady`: at `dec[ref] p; unreach` from `twoCell`, `p`
  is `DecrementReady` (`OwnedFlow.Holds.decrementReady`): its `dec` frees `outerCell` and, through
  its field, `cell`.
* `moveThenDec_holds`: `inc p; let z := C[p]; dec[ref] p; return z` has `OwnedFlow.Holds` at
  `twoCell`: `inc p` owns a second copy of `p`, the constructor moves one into the field of `z`,
  and `dec p` drops the other. After the move `p` still reads an object whose one reference is a
  field, so no fact of the state alone makes this `dec` ready; the fact indexed by the code does.
  Its `OwnedFlow` comes from `ownedFlowCheck`.
* `dropP_unowned`, `dropTwice_rejected` and `dropP_rejected`: `ownedFlowCheck` rejects `dec[ref] p`
  without an owned copy of `p`, a second `dec[ref] p` after the only copy is dropped, and
  `dec[ref] p; return p`, whose `return` passes a reference that the `dec` dropped.

Each instance is one code and one state; the lemmas hold for every program, code and state.
-/

namespace CertiLeanTest.Heap.OwnedFlow

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLeanTest.Ownership.Invariant
open CertiLean.CompCert.V318.Concrete.Runtime
  (OwnedFlow CountsFit DecrementReady ObjectLocalsBoxed ownedFlowCheck ownedFlowCheck_sound)

open CertiLean.CompCert.V318.Concrete.Runtime.OwnedFlow (Holds)

/-- `let z := oproj[0] p; inc z; dec[ref] p; return z` has an ownership flow from `[p]` with
headroom 1, from `ownedFlowCheck`. -/
theorem projectThenDec_ownedFlow : OwnedFlow (fun _ => none) 1 [uniqFVarId 1] projectThenDec :=
  ownedFlowCheck_sound (fuel := 4) (by decide)

/-- The counts of `twoCell` have room for one increment. -/
theorem twoCell_countsFit : CountsFit 1 twoCell := by
  intro address object lookup
  simp only [twoCell] at lookup
  split at lookup
  · cases lookup
    simp [outerCell, RefCount.IncrementFits]
  · split at lookup
    · cases lookup
      simp [cell, RefCount.IncrementFits]
    · cases lookup

/-- The owned local `p` of `twoCell` reads `.heap 0`, no unboxed scalar, so `ObjectLocalsBoxed`
holds at `[p]` in every context. -/
theorem twoCell_boxed (context : EmitC.Direct.Context) :
    ObjectLocalsBoxed context [uniqFVarId 1] twoCell := by
  intro id scalar type member read _
  rw [List.mem_singleton] at member
  subst member
  have pRead : twoCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  rw [pRead] at read
  cases read

/-- **`OwnedFlow.Holds` at `twoCell`.** The body `projectThenDec` from the owned local `p`, in
every context. -/
theorem twoCell_holds (context : EmitC.Direct.Context) :
    Holds (fun _ => none) context [] projectThenDec twoCell :=
  ⟨1, [uniqFVarId 1], projectThenDec_ownedFlow, CertiLeanTest.Heap.ResetCell.twoCell_coveredFact,
    twoCell_boxed context, twoCell_countsFit, by decide⟩

/-- `dec[ref] p; return p`. -/
def dropP : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 1))

/-- `dec[ref] p; unreach`. -/
def dropThenUnreach : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none (.unreach (.const ``Unit []))

/-- `OwnedFlow.Holds` of `dropThenUnreach` at `twoCell`, from the owned local `p`, in every
context. -/
theorem dropThenUnreach_holds (context : EmitC.Direct.Context) :
    Holds (fun _ => none) context [] dropThenUnreach twoCell :=
  ⟨0, [uniqFVarId 1], .dec (List.Perm.refl _) (.unreach _),
    CertiLeanTest.Heap.ResetCell.twoCell_coveredFact, twoCell_boxed context,
    twoCell_countsFit.mono (by decide), by decide⟩

/-- **`OwnedFlow.Holds.decrementReady` at `twoCell`.** `p` is ready for its final `dec`, which
frees `outerCell` and `cell` (from `Holds` in any context `context`). -/
theorem dropP_decrementReady (context : EmitC.Direct.Context) :
    DecrementReady (uniqFVarId 1) twoCell :=
  (dropThenUnreach_holds context).decrementReady

/-- `inc p; let z := C[p]; dec[ref] p; return z`. -/
def moveThenDec : Code .impure :=
  .inc (uniqFVarId 1) 1 true false
    (.let wrapP (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 2))))

/-- `moveThenDec` has an ownership flow from `[p]` with headroom 1, from `ownedFlowCheck`: `inc p`
gives `[p, p]`, the constructor consumes one `p` and owns `z`, and `dec p` drops the other `p`. -/
theorem moveThenDec_ownedFlow : OwnedFlow (fun _ => none) 1 [uniqFVarId 1] moveThenDec :=
  ownedFlowCheck_sound (fuel := 4) (by decide)

/-- **`OwnedFlow.Holds` of `moveThenDec` at `twoCell`**, from the owned local `p`, in every
context. -/
theorem moveThenDec_holds (context : EmitC.Direct.Context) :
    Holds (fun _ => none) context [] moveThenDec twoCell :=
  ⟨1, [uniqFVarId 1], moveThenDec_ownedFlow, CertiLeanTest.Heap.ResetCell.twoCell_coveredFact,
    twoCell_boxed context, twoCell_countsFit, by decide⟩

/-- `ownedFlowCheck` rejects `dropP` when `p` is not owned. -/
theorem dropP_unowned : ownedFlowCheck (fun _ => none) 4 [] dropP = none := by decide

/-- `ownedFlowCheck` rejects `dec[ref] p; dec[ref] p; return p` from one owned copy of `p`. -/
theorem dropTwice_rejected :
    ownedFlowCheck (fun _ => none) 4 [uniqFVarId 1]
      (.dec (uniqFVarId 1) 1 false false none dropP) = none := by decide

/-- `ownedFlowCheck` rejects `dropP` from the owned local `p`: after `dec[ref] p` drops the only
copy, `return p` returns no owned reference. -/
theorem dropP_rejected : ownedFlowCheck (fun _ => none) 4 [uniqFVarId 1] dropP = none := by
  decide

end CertiLeanTest.Heap.OwnedFlow
