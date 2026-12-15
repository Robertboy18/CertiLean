/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.FactsOff
import CertiLeanTest.Ownership.RenameLaws
import CertiLeanTest.Ownership.ResetReuse

/-!
# Tests of the checker state without the facts about a reused cell

`cellState` is a checker state at a reuse switch on the flag of the token `t`, whose origin `x`
holds no token and is known to be `C` (a constructor with one field); `y` is the field `0` of
`x`, and `z`, also known to be `C`, is the origin of a second token `u`. Every record but `z` may
read the cell of `t` (`State.mayReadCell`), so `State.forgetCell` at `t` drops the constructor of
`x` and the field fact of `y` and keeps the constructor of `z` (`PendingOrigin`: `z` is the origin
of `u`). These are evaluations of the checker on one state.

The laws of `CertiLean.Source.Ownership.ForgetCell` and `CertiLean.Source.Ownership.FactsOff`
are instantiated at `movedOrigin` of `CertiLeanTest.Ownership.RenameLaws` (`x` reads the cell
0 with no token, the frame holds the token of the cell, at the count 1, and no variable is the
origin of a token): `Tracks.forgetCell`, `Backed.forgetCell`, `Tracks.forgetCell_not_cell` and
`Tracks.factsOff_slow` for the allocation `let a := ctor C[◾]` of
`CertiLeanTest.Ownership.ResetReuse` at the address 2. These are examples; the laws hold for
every program.
-/

namespace CertiLeanTest.Ownership.ForgetCell

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.RenameLaws

/-- The checker state at the reuse switch of `t`: `x` is the origin of `t`, `y` the field 0 of
`x`, and `z` the origin of `u`. -/
def cellState : Source.Ownership.State :=
  [(⟨`t⟩, { kind := .token (some ⟨`f⟩) ⟨`x⟩ 1 }),
    (⟨`x⟩, { kind := .owned 0, definite := true, ctor? := some ReuseCheck.oldCtor }),
    (⟨`y⟩, { kind := .borrowed [⟨`x⟩] 0, field? := some (⟨`x⟩, 0) }),
    (⟨`u⟩, { kind := .token none ⟨`z⟩ 1 }),
    (⟨`z⟩, { kind := .owned 0, definite := true, ctor? := some ReuseCheck.oldCtor })]

/-- Every record but `z`, the origin of `u`, may read the cell of `t`. -/
example : (cellState.map fun entry => cellState.mayReadCell ⟨`t⟩ entry.1 entry.2) =
    [true, true, true, true, false] := by
  decide +kernel

/-- Before the forget, `x` and `z` claim a constructor and `y` a field fact. -/
example : (cellState.map fun entry => (entry.2.ctor?.isSome, entry.2.field?.isSome)) =
    [(false, false), (true, false), (false, true), (false, false), (true, false)] := by
  decide +kernel

/-- The forget drops the constructor of `x` and the field fact of `y`, and keeps the constructor
of `z`. -/
example : ((cellState.forgetCell ⟨`t⟩).map fun entry =>
      (entry.2.ctor?.isSome, entry.2.field?.isSome)) =
    [(false, false), (false, false), (false, false), (false, false), (true, false)] := by
  decide +kernel

/-- The forget keeps every kind. -/
example : ((cellState.forgetCell ⟨`t⟩).map (·.2.kind) == cellState.map (·.2.kind)) = true := by
  decide +kernel

/-- `z` is the origin of a token other than `t`. -/
example : PendingOrigin cellState ⟨`t⟩ ⟨`z⟩ :=
  ⟨(⟨`u⟩, { kind := .token none ⟨`z⟩ 1 }), by simp [cellState], by simp, none, 1, rfl⟩

/-- `mayReadCell_of_kind` at `x`: no token, not a scalar or a constant, and the origin of no
token but `t`. -/
example : cellState.mayReadCell ⟨`t⟩ ⟨`x⟩
    { kind := .owned 0, definite := true, ctor? := some ReuseCheck.oldCtor } = true := by
  refine mayReadCell_of_kind rfl (fun h => by cases h) (fun h => by cases h) ?_
  rintro ⟨entry, hmem, hne, flag, size, hkind⟩
  simp only [cellState, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact hne rfl
  all_goals simp at hkind

/-- No variable of `movedOrigin` holds a `resetjp` token, so none is the origin of one. -/
theorem movedOrigin_pending (t x : FVarId) : ¬ PendingOrigin movedOrigin t x := by
  rintro ⟨entry, hmem, -, flag, size, hkind⟩
  simp only [movedOrigin, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> simp at hkind

/-- `Tracks` at `movedLeft` for `movedOrigin`, with the token of the cell 0 in the frame. -/
theorem movedOrigin_tracks : Tracks .little movedOrigin [.heap 0] [0] movedLeft movedLeft :=
  ⟨moved_origin_holds, moved_origin_values⟩

/-- `Tracks.forgetCell` at `movedOrigin`. -/
example : Tracks .little (movedOrigin.forgetCell movedR) [.heap 0] [0] movedLeft movedLeft :=
  movedOrigin_tracks.forgetCell movedR

/-- `Backed` at `movedLeft` for `movedOrigin`: both records own their values. -/
theorem movedOrigin_backed : Backed movedOrigin [.heap 0] movedLeft movedLeft := by
  intro entry hmem _ _
  simp only [movedOrigin, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> trivial

/-- `Backed.forgetCell` at `movedOrigin`. -/
example : Backed (movedOrigin.forgetCell movedR) [.heap 0] movedLeft movedLeft :=
  movedOrigin_backed.forgetCell movedR

/-- `Tracks.forgetCell_not_cell` at `movedOrigin`: the cell 0 has the count 1 and no variable is
the origin of a token. -/
example : ∀ entry ∈ movedOrigin.forgetCell movedR, ∀ value, movedLeft.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap 0) ∧
      (∀ source index, entry.2.field? = some (source, index) →
        movedLeft.read source ≠ some (.heap 0)) ∧
      (∀ source slot, entry.2.slot? = some (source, slot) →
        movedLeft.read source ≠ some (.heap 0)) :=
  movedOrigin_tracks.forgetCell_not_cell (object := movedOld) (by simp [movedLeft]) rfl
    fun x h => (movedOrigin_pending movedR x h).elim

/-- The checker state after `let a := ctor C[◾]` in the slow arm at `movedOrigin`. -/
def slowState : Source.Ownership.State :=
  (ResetReuse.allocLet.fvarId,
      { (freshVar ResetReuse.allocLet.type) with
        definite := true, ctor? := some ReuseCheck.oldCtor }) ::
    (movedOrigin.forgetCell movedR).set movedR { kind := .owned 0 }

/-- The checker accepts the allocation from the state without the facts about the cell. -/
theorem slowState_letValue (ctx : Ctx) :
    letValue ctx ((movedOrigin.forgetCell movedR).set movedR { kind := .owned 0 })
      ResetReuse.allocLet = .ok slowState :=
  rfl

/-- `Tracks.factsOff_slow` at `movedOrigin` for the allocation at the address 2: no record of the
state after the allocation claims a fact about the cell 0. -/
example (ctx : Ctx) (fields : List Runtime.Value) :
    FactsOff slowState ((movedLeft.allocateConstructor ReuseCheck.oldCtor fields).1.write
      ResetReuse.allocLet.fvarId (.heap 2)) 0 :=
  movedOrigin_tracks.factsOff_slow (object := movedOld) (by simp [movedLeft]) rfl
    (fun x h => (movedOrigin_pending movedR x h).elim) rfl (slowState_letValue ctx)
    (by simp [movedOrigin, movedR, movedX, ResetReuse.allocLet]) (by decide) fields

end CertiLeanTest.Ownership.ForgetCell
