/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Ownership.ReuseRun
import LeanCodegenTest.Ownership.Invariant

/-!
# Instances of the counted runs of the reset switch

`resetCode` is `let c := isShared p; cases c of | 0 => jmp j p c | 1 => dec p; jmp j ◾ c` with the
join point `resetJoin` (parameters `t`, `f`), run from `twoCell`
(`tests/LeanCodegenTest/Ownership/Invariant.lean`), where `p` is `.heap 0` and `outerCell` at
address 0 has count 1 and the field `.heap 1`.

* `resetSwitchOf?_resetCode`: `resetSwitchOf?` parses `resetCode` with no released and no masked
  fields.
* `resetCode_exec`: the counted run of `resetCode` from `twoCell` takes the exclusive arm and jumps
  to `resetJoin` with `[.heap 0, .scalar (.uint8 0)]`.
* `resetCode_exclusive`: `Exec.resetSwitch_exclusive` on `resetCode_exec`, keeping the field
  `.heap 1`: the state at the jump covers `[.heap 1, .heap 0]` with the reuse cell 0.
* `resetCode_jump`: `Exec.resetSwitch_jump` on `resetCode_exec`.
* `twoCell_relRenamed`: `Rel.relRenamed` on `twoCell_entry.rel`.
* `twoCell_not_shared_reuse`: `RelRenamed.not_shared_reuse` with the reuse cell 0, the allocation
  at 2 and `p` reading `.heap 0`.

`tests/LeanCodegenTest/Ownership/ReuseArms.lean` runs `resetCode` in the logical model.
-/

namespace LeanCodegenTest.Ownership.ReuseRun

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Runtime LeanCodegen.Source.Ownership
open LeanCodegen.EndToEnd
open LeanCodegenTest.Ownership.Invariant

/-- The join point `j`. -/
def joinId : FVarId := ⟨.num `_uniq 30⟩

/-- The token parameter `t` of `j`. -/
def tokenId : FVarId := ⟨.num `_uniq 31⟩

/-- The flag parameter `f` of `j`. -/
def flagId : FVarId := ⟨.num `_uniq 32⟩

/-- The result `c` of `isShared p`. -/
def checkId : FVarId := ⟨.num `_uniq 33⟩

/-- The parameter `t : obj`. -/
def tokenParam : Param .impure :=
  { fvarId := tokenId, binderName := `t, type := .const `obj [], borrow := false }

/-- The parameter `f : UInt8`. -/
def flagParam : Param .impure :=
  { fvarId := flagId, binderName := `f, type := .const `UInt8 [], borrow := false }

/-- The join point `j t f` with the body `unreach`. -/
def resetJoin : FunDecl .impure :=
  .mk joinId `j #[tokenParam, flagParam] (.const `obj []) (.unreach (.const `obj []))

/-- The constructor of `Bool` with index `index`. -/
def boolInfo (index : Nat) : CtorInfo :=
  { name := `Bool, cidx := index, size := 0, usize := 0, ssize := 0 }

/-- `let c := isShared p; cases c of | 0 => jmp j p c | 1 => dec p; jmp j ◾ c`. -/
def resetCode : Code .impure :=
  .let (.mk checkId `c (.const `UInt8 []) (.isShared (uniqFVarId 1)))
    (.cases (.mk ``Bool (.const `obj []) checkId
      #[.ctorAlt (boolInfo 0) (.jmp joinId #[.fvar (uniqFVarId 1), .fvar checkId]),
        .ctorAlt (boolInfo 1)
          (.dec (uniqFVarId 1) 1 true false none (.jmp joinId #[.erased, .fvar checkId]))]))

/-- The reset switch of `resetCode`: origin `p`, check `c`, no released and no masked fields. -/
def resetSwitch : ResetSwitch :=
  { token := tokenId, flag := flagId, check := checkId, origin := uniqFVarId 1, released := [],
    masked := [] }

/-- `resetSwitchOf?` parses `resetCode` as `resetSwitch`. -/
theorem resetSwitchOf?_resetCode : resetSwitchOf? 1 resetJoin resetCode = some resetSwitch := by
  rfl

/-- `twoCell` with `c` bound to `.scalar (.uint8 0)`. -/
def twoCellChecked : Runtime.State := twoCell.write checkId (.scalar (.uint8 0))

/-- `twoCellChecked` with `t` bound to `.heap 0` and `f` to `.scalar (.uint8 0)`. -/
def twoCellEntry : Runtime.State :=
  (twoCellChecked.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))

/-- The counted run of `resetCode` from `twoCell` takes the exclusive arm and enters `resetJoin`
with `[.heap 0, .scalar (.uint8 0)]`. -/
theorem resetCode_exec (primitives : Primitives) (joins : JoinEnv) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin) twoCell
      resetCode (.unreachable twoCellEntry) := by
  have hread : twoCell.read (uniqFVarId 1) = some (.heap 0) := by simp [twoCell, State.read]
  have hshared : IsShared (.heap 0) twoCell twoCell (.scalar (.uint8 0)) :=
    IsShared.heap (object := outerCell) rfl
  have hcheck : twoCellChecked.read checkId = some (.scalar (.uint8 0)) := by
    simp [twoCellChecked, State.read, State.write]
  have hp : twoCellChecked.read (uniqFVarId 1) = some (.heap 0) :=
    (State.read_write_of_name_ne _ _ _ _ (by decide)).trans hread
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨twoCell, .scalar (.uint8 0), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr ⟨.heap 0, hread, hshared⟩
  · refine (Exec.cases_iff _ _ _ _ _).mpr ⟨.scalar (.uint8 0), 0, _, hcheck, rfl, rfl, ?_⟩
    exact (Exec.jump_iff _ _ _ _ _ _).mpr
      ⟨resetJoin, [.heap 0, .scalar (.uint8 0)], twoCellEntry, rfl,
        .cons (.fvar hp) (.cons (.fvar hcheck) .nil), rfl, .unreachable⟩


/-- `p` is `.heap 0` in `twoCell`. -/
theorem twoCell_read_p : twoCell.read (uniqFVarId 1) = some (.heap 0) := by
  simp [twoCell, State.read]

/-- `Exec.resetSwitch_exclusive` on `resetCode_exec` with the kept field `.heap 1`: no
decrements, the state at the jump covers `[.heap 1, .heap 0]` with the reuse cell 0 owned by these
roots, holds `outerCell` at 0, keeps `next = 2` and `p`, and enters `resetJoin` with
`[.heap 0, .scalar (.uint8 0)]`. -/
theorem resetCode_exclusive (primitives : Primitives) (joins : JoinEnv) :
    ∃ atJump : Runtime.State, Decrements [] twoCell { atJump with locals := twoCell.locals } ∧
      atJump.CoversExcept [0] [.heap 1, .heap 0] [] ∧
      atJump.CellsOwnedBy [0] [.heap 1, .heap 0] ∧
      atJump.heap 0 = some outerCell ∧ atJump.HeapBelowNext ∧ atJump.next = 2 ∧
      atJump.read (uniqFVarId 1) = some (.heap 0) ∧
      ∃ atEntry : Runtime.State,
        bindParams (Runtime.model primitives.withConcreteReferenceEffects) [tokenParam, flagParam]
          [.heap 0, .scalar (.uint8 0)] atJump = some atEntry ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
          atEntry (.unreach (.const `obj [])) (.unreachable twoCellEntry) := by
  obtain ⟨atJump, hdecrements, hcovers, hcells, hlookup, hbelow, hnext, hreads, atEntry, hbind,
    hbody⟩ :=
    Exec.resetSwitch_exclusive (cells := []) (roots := []) (kept := [.heap 1]) (dropped := [])
      resetSwitchOf?_resetCode (resetCode_exec primitives joins) (fun _ h => nomatch h)
      twoCell_read_p (twoCell_entry.covers.coversExcept []) twoCell_entry.below
      (State.cellsOwnedBy_nil _ _) rfl rfl rfl rfl (List.Perm.refl _) List.not_mem_nil
  exact ⟨atJump, hdecrements, hcovers, hcells, hlookup, hbelow, hnext,
    (hreads (uniqFVarId 1) (by decide) (fun _ h => nomatch h)).trans twoCell_read_p, atEntry, hbind,
    hbody⟩

/-- `Exec.resetSwitch_jump` on `resetCode_exec`: the arguments of the jump are
`[.heap 0, .scalar (.uint8 0)]` since `outerCell` has count 1, and `p` is unchanged. -/
theorem resetCode_jump (primitives : Primitives) (joins : JoinEnv) :
    ∃ atJump atEntry : Runtime.State,
      bindParams (Runtime.model primitives.withConcreteReferenceEffects) [tokenParam, flagParam]
        [.heap 0, .scalar (.uint8 0)] atJump = some atEntry ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        atEntry (.unreach (.const `obj [])) (.unreachable twoCellEntry) ∧
      atJump.read (uniqFVarId 1) = some (.heap 0) := by
  obtain ⟨atJump, atEntry, hbind, hbody, hreads⟩ :=
    Exec.resetSwitch_jump (object := outerCell) resetSwitchOf?_resetCode
      (resetCode_exec primitives joins) (fun _ h => nomatch h) twoCell_read_p rfl
  exact ⟨atJump, atEntry, hbind, hbody,
    (hreads (uniqFVarId 1) (by decide) (fun _ h => nomatch h)).trans twoCell_read_p⟩

/-- `Rel twoCell twoCell` as `RelRenamed` for the identity renaming. -/
theorem twoCell_relRenamed : Invariant.RelRenamed id twoCell twoCell :=
  twoCell_entry.rel.relRenamed

/-- After the write of `.heap 0` to `c` in the logical state and of `.heap 2` in the counted
state, with `p` reading `.heap 0` in both, no renaming relates the states. -/
theorem twoCell_not_shared_reuse (rename : Address → Address) :
    ¬ Invariant.RelRenamed rename (twoCell.write checkId (.heap 0))
      (twoCell.write checkId (.heap 2)) :=
  Invariant.RelRenamed.not_shared_reuse (y := uniqFVarId 1) (by decide) (by decide) twoCell_read_p
    twoCell_read_p

end LeanCodegenTest.Ownership.ReuseRun
