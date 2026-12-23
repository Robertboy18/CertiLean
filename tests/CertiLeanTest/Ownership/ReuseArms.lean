/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.ReuseArms
import CertiLeanTest.Ownership.ReuseRun

/-!
# Instances of the two arms of the reset switch in the logical and the counted run

`resetCode` and `resetJoin` are those of `tests/CertiLeanTest/Ownership/ReuseRun.lean`, run from
`twoCell` (`tests/CertiLeanTest/Ownership/Invariant.lean`), where `p` reads `.heap 0` and
`outerCell` at address 0 has count 1.

Positive instances:

* `twoCell_holds`, `twoCell_sole_owner`: `Holds` for `ownedP` on `twoCell`, and
  `Holds.sole_owner` on it: `p` is the only owner of cell 0.
* `resetCode_logical_exec`, `resetCode_logical`: the logical run of `resetCode` from `twoCell`
  takes the slow arm, and `Exec.resetSwitch_logical` recovers its entry state.
* `resetCode_mixed`: `Exec.resetSwitch_mixed` on the counted run `resetCode_exec` (fast arm) and
  the logical run (slow arm): the entry states are related outside `f`, `t` and `c`.
* `twoOwners_holds`, `twoOwners_not_exclusive`: `Holds` for two variables `p q` with one token
  each on cell 0, with the logical count 1 and the counted count 2, and
  `Holds.isExclusive_eq_false` on it.
* `resetCode_counted_shared`, `resetCode_logical_shared`, `resetCode_lockstep`: from
  `twoOwners_holds`, the counted run (count 2) and the logical run in `logicalModel` both take the
  shared arm, and `Exec.resetSwitch_lockstep` relates the entry states of `resetJoin` by `Rel`.
* `oneToken_holds_nil`, `oneToken_holds`, `oneToken_surplus`, `oneToken_cellsOwnedBy_surplus`:
  `Holds` for `ownedP` (one token on cell 0, counted count 2) without and with the reuse cell 0;
  the surplus reference is one more `.heap 0`, and `Holds.cellsOwnedBy_surplus` gives
  `State.CellsOwnedBy [0] [.heap 0, .heap 0]`.
* `twoOwners_resetSlow`: `Holds.resetSlow` on `twoOwners_holds` with `x = p`, after the counted
  decrement of cell 0 from count 2 to 1.
* `twoCellProj_holds`, `twoCellProj_maskedSlow`, `twoCellProj_maskedSlow_get?`: a projection `z`
  of field 0 of `p` with no token; `Holds.maskedSlow` after the counted increment of its value
  `.heap 1`, where `z` gets one borrowed token.
* `twoOwnersDefinite_holds`, `resetSwitch_ownedPQDefinite`: `Holds` for `ownedPQ` with `p`
  definite, and `resetSwitch` accepts the switch of `resetCode` there (in search mode, with `p`
  and `q` in scope at `resetJoin`).
* `resetCode_lockstep_of_holds`: `Exec.resetSwitch_lockstep_of_holds` on that check, from `Holds`
  with no reuse cells.
* `twoCellDefinite_holds`, `resetSwitch_ownedPDefinite`, `resetCode_mixed_of_check`: the same
  for `ownedP` with `p` definite on `twoCell` (count 1), and `Exec.resetSwitch_mixed_of_check`
  on that check.
* `twoOwners_resetSlow_of_check`, `twoOwners_resetSlow_site`: `Holds.resetSlow_of_check` and
  `Holds.resetSlow_site_of_check` on that check.

Negative instances:

* `resetCode_mixed_not_relRenamed`: after the mixed arms, `f` reads `1` and `0`, so no renaming
  relates the entry states over all locals.
* `twoOwners_isShared`: in the frozen model `ghostRC (Runtime.model primitives)`, `isShared p`
  answers `0` in the logical state and `1` in the counted state of `twoOwners_holds`: `Holds` does
  not make the frozen logical run and the counted run take the same arm. `IsSharedLogical`
  answers `1`, as the counted state does.
* `oneToken_not_cellsOwnedBy`: `oneToken_holds` holds, but the token of `p` alone does not own
  the reuse cell 0 of count 2: `Holds` does not give `State.CellsOwnedBy` beyond count 1.
-/

namespace CertiLeanTest.Ownership.ReuseArms

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLean.EndToEnd
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.ReuseRun

/-- `Holds` for `ownedP` on `twoCell` with no frame and no reuse cells: the token of `p` is
`.heap 0`. -/
theorem twoCell_holds : Holds ownedP [] [] twoCell twoCell := by
  have htokens : tokensOf twoCell ownedP ++ [] = [.heap 0] := by
    simp [ownedP, tokensOf, varTokens, twoCell, State.read,
      CertiLean.Source.Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ twoCell_entry) (by simp [ownedP])

/-- `Holds.sole_owner` on `twoCell_holds`: the tokens are `.heap 0` and others with no reference
to cell 0, and no edge points to cell 0. -/
theorem twoCell_sole_owner :
    ∃ others : List Runtime.Value, (tokensOf twoCell ownedP ++ []).Perm (.heap 0 :: others) ∧
      ownedAddressCount 0 others = 0 ∧ twoCell.heapOwnedCountExcept [] 0 = 0 :=
  twoCell_holds.sole_owner (x := uniqFVarId 1) (var := { kind := .owned 1 })
    (object := outerCell) (by simp [ownedP, CertiLean.Source.Ownership.State.get?]) rfl
    twoCell_read_p rfl rfl

/-- `twoCell` with `c` bound to `1`, `t` to `◾` and `f` to `1`. -/
def twoCellLogicalEntry : Runtime.State :=
  ((twoCell.write checkId (.scalar (.uint8 1))).write tokenId .erased).write flagId
    (.scalar (.uint8 1))

/-- The logical run of `resetCode` from `twoCell` takes the slow arm and enters `resetJoin` with
`[◾, .scalar (.uint8 1)]`. -/
theorem resetCode_logical_exec (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert resetJoin) twoCell resetCode
      (.unreachable twoCellLogicalEntry) := by
  have hcheck : (twoCell.write checkId (.scalar (.uint8 1))).read checkId =
      some (.scalar (.uint8 1)) := by
    simp [State.read, State.write]
  have hp : (twoCell.write checkId (.scalar (.uint8 1))).read (uniqFVarId 1) = some (.heap 0) :=
    (State.read_write_of_name_ne _ _ _ _ (by decide)).trans twoCell_read_p
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨twoCell, .scalar (.uint8 1), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, twoCell_read_p, IsSharedLogical.heap (object := outerCell) rfl⟩
  · refine (Exec.cases_iff _ _ _ _ _).mpr
      ⟨.scalar (.uint8 1), 1, _, hcheck, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
    refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨.heap 0, _, hp, rfl, ?_⟩
    exact (Exec.jump_iff _ _ _ _ _ _).mpr
      ⟨resetJoin, [.erased, .scalar (.uint8 1)], twoCellLogicalEntry, rfl,
        .cons .erased (.cons (.fvar hcheck) .nil), rfl, .unreachable⟩

/-- `Exec.resetSwitch_logical` on `resetCode_logical_exec`: the body of `resetJoin` runs from
`twoCellLogicalEntry`. -/
theorem resetCode_logical (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert resetJoin) twoCellLogicalEntry
      (.unreach (.const `obj [])) (.unreachable twoCellLogicalEntry) :=
  Exec.resetSwitch_logical resetSwitchOf?_resetCode (resetCode_logical_exec primitives joins)

/-- `Exec.resetSwitch_mixed` on `resetCode_exec` and `resetCode_logical_exec` from
`Rel twoCell twoCell`, keeping the field `.heap 1`: the counted run enters `resetJoin` with
`t f` bound to `.heap 0` and `0`, and its entry state is related to `twoCellLogicalEntry` outside
`f`, `t` and `c`. -/
theorem resetCode_mixed (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ atJump : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0)))
        (.unreach (.const `obj [])) (.unreachable twoCellEntry) ∧
      RelOutside [flagId.name, tokenId.name, checkId.name] twoCellLogicalEntry
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) := by
  obtain ⟨atJump, -, -, -, -, -, hbody, -, hrel⟩ :=
    Exec.resetSwitch_mixed (cells := []) (roots := []) (kept := [.heap 1]) (dropped := [])
      resetSwitchOf?_resetCode twoCell_entry.rel (resetCode_exec primitives joins)
      (resetCode_logical_exec primitives joins) (fun _ h => nomatch h) twoCell_read_p
      (twoCell_entry.covers.coversExcept []) twoCell_entry.below (State.cellsOwnedBy_nil _ _) rfl
      rfl rfl rfl (List.Perm.refl _) List.not_mem_nil
  exact ⟨atJump, hbody, hrel⟩

/-- No renaming relates `twoCellLogicalEntry`, where `f` reads `1`, to a state where `f` reads
`0`, such as the counted entry of `resetCode_mixed`. -/
theorem resetCode_mixed_not_relRenamed (atJump : Runtime.State) (rename : Address → Address) :
    ¬ RelRenamed rename twoCellLogicalEntry
      ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) :=
  RelRenamed.not_of_read_scalar_ne (y := flagId) (a := .uint8 1) (b := .uint8 0) (by decide)
    (by simp [twoCellLogicalEntry, State.read, State.write])
    (by simp [State.read, State.write])

/-- `outerCell` with count 2. -/
def sharedOuterCell : HeapObject where
  header := { references := .singleThreaded 2, tag := 0, other := 0 }
  payload := .constructor [.heap 1] [] []

/-- A second variable `q`. -/
def qId : FVarId := ⟨.num `_uniq 34⟩

/-- `p` and `q` read `.heap 0`, `outer` at address 0 and `cell` at address 1. -/
def twoOwners (outer : HeapObject) : Runtime.State where
  locals := fun fvarId =>
    if fvarId.name = (uniqFVarId 1).name then some (.heap 0)
    else if fvarId.name = qId.name then some (.heap 0) else none
  heap := fun address => if address = 0 then some outer else
    if address = 1 then some cell else none
  next := 2

/-- `p` and `q` are distinct variables. -/
theorem pId_ne_qId : uniqFVarId 1 ≠ qId := by
  simp [qId]

/-- `p` and `q` hold one token each. -/
def ownedPQ : CertiLean.Source.Ownership.State :=
  [(uniqFVarId 1, { kind := .owned 1 }), (qId, { kind := .owned 1 })]

/-- `twoOwners outerCell` (logical count 1) and `twoOwners sharedOuterCell` (counted count 2) are
related, and the counted state covers the tokens `[.heap 0, .heap 0]`. -/
theorem twoOwners_entry :
    Entry [.heap 0, .heap 0] (twoOwners outerCell) (twoOwners sharedOuterCell) := by
  refine ⟨⟨⟨rfl, fun address object hlookup => ?_⟩, rfl⟩, fun address object hlookup => ?_,
    fun address object references hlookup hreferences => ?_, fun address hmem => ?_⟩
  · by_cases h0 : address = 0
    · subst h0
      simp only [twoOwners, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      exact ⟨.singleThreaded 1, rfl⟩
    · by_cases h1 : address = 1
      · subst h1
        simp only [twoOwners, h0, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        exact ⟨cell.header.references, rfl⟩
      · simp [twoOwners, h0, h1] at hlookup
  · by_cases h0 : address = 0
    · subst h0; decide
    · by_cases h1 : address = 1
      · subst h1; decide
      · simp [twoOwners, h0, h1] at hlookup
  · by_cases h0 : address = 0
    · subst h0
      simp only [twoOwners, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      cases hreferences
      decide
    · by_cases h1 : address = 1
      · subst h1
        simp only [twoOwners, h0, ↓reduceIte, Option.some.injEq] at hlookup
        subst hlookup
        cases hreferences
        decide
      · simp [twoOwners, h0, h1] at hlookup
  · simp only [List.mem_cons, Runtime.Value.heap.injEq, List.not_mem_nil, or_false,
      or_self] at hmem
    subst hmem
    decide

/-- `Holds` for `ownedPQ` on the logical `twoOwners outerCell` and the counted
`twoOwners sharedOuterCell`. -/
theorem twoOwners_holds :
    Holds ownedPQ [] [] (twoOwners outerCell) (twoOwners sharedOuterCell) := by
  have htokens : tokensOf (twoOwners outerCell) ownedPQ ++ [] = [.heap 0, .heap 0] := by
    simp [ownedPQ, tokensOf, varTokens, twoOwners, State.read, qId,
      CertiLean.Source.Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ twoOwners_entry) (by simp [-uniqFVarId, ownedPQ, pId_ne_qId])

/-- `Holds.isExclusive_eq_false` on `twoOwners_holds`: two tokens on cell 0 make the counted
object not exclusive. -/
theorem twoOwners_not_exclusive : sharedOuterCell.header.references.isExclusive = false :=
  twoOwners_holds.isExclusive_eq_false (x := uniqFVarId 1) (y := qId)
    (varX := { kind := .owned 1 }) (varY := { kind := .owned 1 }) (cell := 0) pId_ne_qId
    (by simp [ownedPQ, CertiLean.Source.Ownership.State.get?])
    (by simp [-uniqFVarId, ownedPQ, CertiLean.Source.Ownership.State.get?, pId_ne_qId])
    (by decide) (by decide) (by simp [twoOwners, State.read])
    (by simp [twoOwners, State.read, qId]) rfl

/-- In the frozen model, `isShared p` answers `0` in the logical state of `twoOwners_holds` and
`1` in the counted state; `IsSharedLogical` answers `1` in the logical state. -/
theorem twoOwners_isShared :
    IsShared (.heap 0) (twoOwners outerCell) (twoOwners outerCell) (.scalar (.uint8 0)) ∧
      IsShared (.heap 0) (twoOwners sharedOuterCell) (twoOwners sharedOuterCell)
        (.scalar (.uint8 1)) ∧
      IsSharedLogical (.heap 0) (twoOwners outerCell) (twoOwners outerCell)
        (.scalar (.uint8 1)) :=
  ⟨IsShared.heap (object := outerCell) rfl, IsShared.heap (object := sharedOuterCell) rfl,
    IsSharedLogical.heap (object := outerCell) rfl⟩

/-- `twoOwners sharedOuterCell` with `c` bound to `1`. -/
def twoOwnersChecked : Runtime.State :=
  (twoOwners sharedOuterCell).write checkId (.scalar (.uint8 1))

/-- `twoOwnersChecked` after the counted `dec p`: cell 0 holds `sharedOuterCell` with count 1. -/
def twoOwnersReleased : Runtime.State :=
  twoOwnersChecked.replaceObject 0 (sharedOuterCell.withReferences (.singleThreaded 1))

/-- `twoOwnersReleased` with `t` bound to `◾` and `f` to `1`. -/
def twoOwnersCountedEntry : Runtime.State :=
  (twoOwnersReleased.write tokenId .erased).write flagId (.scalar (.uint8 1))

/-- `twoOwners outerCell` with `c` bound to `1`, `t` to `◾` and `f` to `1`. -/
def twoOwnersLogicalEntry : Runtime.State :=
  (((twoOwners outerCell).write checkId (.scalar (.uint8 1))).write tokenId .erased).write flagId
    (.scalar (.uint8 1))

/-- The counted run of `resetCode` from `twoOwners sharedOuterCell`, where cell 0 has count 2,
takes the shared arm: `dec p` brings the count to 1, and the run enters `resetJoin` with
`[◾, .scalar (.uint8 1)]`. -/
theorem resetCode_counted_shared (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
      (twoOwners sharedOuterCell) resetCode (.unreachable twoOwnersCountedEntry) := by
  have hread : (twoOwners sharedOuterCell).read (uniqFVarId 1) = some (.heap 0) := by
    simp [twoOwners, State.read]
  have hcheck : twoOwnersChecked.read checkId = some (.scalar (.uint8 1)) := by
    simp [twoOwnersChecked, State.read, State.write]
  have hp : twoOwnersChecked.read (uniqFVarId 1) = some (.heap 0) :=
    (State.read_write_of_name_ne _ _ _ _ (by decide)).trans hread
  have hcheck' : twoOwnersReleased.read checkId = some (.scalar (.uint8 1)) := hcheck
  have hdecrement : ReferenceDecrement (.heap 0) 1 true false none twoOwnersChecked
      twoOwnersReleased :=
    .genericHeap rfl (.tail (.nonfinal (object := sharedOuterCell) rfl rfl) (.refl _ _))
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨twoOwners sharedOuterCell, .scalar (.uint8 1), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, hread, IsShared.heap (object := sharedOuterCell) rfl⟩
  · refine (Exec.cases_iff _ _ _ _ _).mpr ⟨.scalar (.uint8 1), 1, _, hcheck, rfl, rfl, ?_⟩
    refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨.heap 0, _, hp, hdecrement, ?_⟩
    exact (Exec.jump_iff _ _ _ _ _ _).mpr
      ⟨resetJoin, [.erased, .scalar (.uint8 1)], twoOwnersCountedEntry, rfl,
        .cons .erased (.cons (.fvar hcheck') .nil), rfl, .unreachable⟩

/-- The logical run of `resetCode` from `twoOwners outerCell` takes the shared arm as well
(`IsSharedLogical` answers `1`) and enters `resetJoin` with `[◾, .scalar (.uint8 1)]`. -/
theorem resetCode_logical_shared (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert resetJoin) (twoOwners outerCell) resetCode
      (.unreachable twoOwnersLogicalEntry) := by
  have hread : (twoOwners outerCell).read (uniqFVarId 1) = some (.heap 0) := by
    simp [twoOwners, State.read]
  have hcheck : ((twoOwners outerCell).write checkId (.scalar (.uint8 1))).read checkId =
      some (.scalar (.uint8 1)) := by
    simp [State.read, State.write]
  have hp : ((twoOwners outerCell).write checkId (.scalar (.uint8 1))).read (uniqFVarId 1) =
      some (.heap 0) :=
    (State.read_write_of_name_ne _ _ _ _ (by decide)).trans hread
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨twoOwners outerCell, .scalar (.uint8 1), ?_, ?_⟩
  · exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr
      ⟨.heap 0, hread, IsSharedLogical.heap (object := outerCell) rfl⟩
  · refine (Exec.cases_iff _ _ _ _ _).mpr
      ⟨.scalar (.uint8 1), 1, _, hcheck, Runtime.Value.readTag?_uint8 _ _ _, rfl, ?_⟩
    refine (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨.heap 0, _, hp, rfl, ?_⟩
    exact (Exec.jump_iff _ _ _ _ _ _).mpr
      ⟨resetJoin, [.erased, .scalar (.uint8 1)], twoOwnersLogicalEntry, rfl,
        .cons .erased (.cons (.fvar hcheck) .nil), rfl, .unreachable⟩

/-- `Exec.resetSwitch_lockstep` on `resetCode_counted_shared` and `resetCode_logical_shared`
from `twoOwners_entry`, with the other token `.heap 0` of `q`: both runs take the shared arm, the
state at the counted jump covers `[.heap 0]` and has its objects below `next`, and the entry
states of `resetJoin` are related by `Rel`, the logical one being `twoOwnersLogicalEntry`. -/
theorem resetCode_lockstep (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ final : Runtime.State,
      final.CoversExcept [] [.heap 0] [] ∧ final.HeapBelowNext ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1)))
        (.unreach (.const `obj [])) (.unreachable twoOwnersCountedEntry) ∧
      Rel twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) := by
  obtain ⟨kept, final, hkept, hcovers, -, hbelow, -, hbody, -, hrel⟩ :=
    Exec.resetSwitch_lockstep (cells := []) (roots := [.heap 0]) (object := sharedOuterCell)
      resetSwitchOf?_resetCode twoOwners_entry.rel (resetCode_counted_shared primitives joins)
      (resetCode_logical_shared primitives joins) (fun _ h => nomatch h)
      (by simp [ReuseRun.resetSwitch, twoOwners, State.read])
      (twoOwners_entry.covers.coversExcept []) twoOwners_entry.below (State.cellsOwnedBy_nil _ _)
      rfl twoOwners_not_exclusive
  obtain rfl : kept = [] := by
    cases kept with
    | nil => rfl
    | cons _ _ => cases hkept
  exact ⟨final, hcovers, hbelow, hbody, hrel⟩

section CellsOwned

/-- `ownedP` holds the one token `.heap 0` in `twoOwners outerCell`. -/
theorem oneToken_tokens : tokensOf (twoOwners outerCell) ownedP ++ [] = [.heap 0] := by
  simp [ownedP, tokensOf, varTokens, twoOwners, State.read,
    CertiLean.Source.Ownership.Kind.tokens]

/-- `Holds` for `ownedP` (one token on cell 0) on the logical `twoOwners outerCell` and the
counted `twoOwners sharedOuterCell`, where cell 0 has count 2, with no reuse cells. -/
theorem oneToken_holds_nil :
    Holds ownedP [] [] (twoOwners outerCell) (twoOwners sharedOuterCell) := by
  refine ⟨twoOwners_entry.rel, twoOwners_entry.below, ?_, ?_, by simp [ownedP]⟩
  · rw [oneToken_tokens]
    exact (twoOwners_entry.covers.coversExcept []).dropFront (front := [.heap 0])
  · rw [oneToken_tokens]
    exact fun address hmem => twoOwners_entry.live address (List.mem_cons_of_mem _ hmem)

/-- `Holds.of_cells_nil` on `oneToken_holds_nil`: the same states with the reuse cell 0. -/
theorem oneToken_holds :
    Holds ownedP [] [0] (twoOwners outerCell) (twoOwners sharedOuterCell) :=
  oneToken_holds_nil.of_cells_nil [0]

/-- `Holds` does not give `State.CellsOwnedBy` beyond count 1: in `oneToken_holds` the reuse
cell 0 has the counted count 2 and one token. -/
theorem oneToken_not_cellsOwnedBy :
    ¬ (twoOwners sharedOuterCell).CellsOwnedBy [0]
      (tokensOf (twoOwners outerCell) ownedP ++ []) := by
  rw [oneToken_tokens]
  intro h
  obtain ⟨object, hlookup, hle⟩ := h 0 (List.mem_singleton_self 0)
  simp only [twoOwners, ↓reduceIte, Option.some.injEq] at hlookup
  subst hlookup
  exact absurd (hle 2 rfl) (by decide)

/-- The surplus references of `twoOwners sharedOuterCell` over the token of `p` are one more
`.heap 0`. -/
theorem oneToken_surplus :
    (twoOwners sharedOuterCell).surplusUpTo (tokensOf (twoOwners outerCell) ownedP ++ []) []
      (twoOwners sharedOuterCell).next = [.heap 0] := by
  rw [oneToken_tokens]
  decide

/-- `Holds.cellsOwnedBy_surplus` on `oneToken_holds_nil`: cell 0, with count 2 and no heap edge
to it, is owned by the token of `p` and the surplus reference `.heap 0`. -/
theorem oneToken_cellsOwnedBy_surplus :
    (twoOwners sharedOuterCell).CellsOwnedBy [0] [.heap 0, .heap 0] := by
  have h := oneToken_holds_nil.cellsOwnedBy_surplus (cells := [0]) fun cell hmem => by
    rw [List.mem_singleton] at hmem
    subst hmem
    exact ⟨rfl, by decide⟩
  rwa [oneToken_surplus, oneToken_tokens] at h

end CellsOwned

section SlowArm

/-- The counted state `twoOwners sharedOuterCell` after the decrement of cell 0, whose count
drops from 2 to 1. -/
def twoOwnersDecremented : Runtime.State :=
  (twoOwners sharedOuterCell).replaceObject 0 (sharedOuterCell.withReferences (.singleThreaded 1))

/-- `Holds.resetSlow` on `twoOwners_holds` with `x = p`, no masked projection and `c = checkId`:
after the counted decrement of cell 0 (count 2 to 1), `Holds` holds for the checker state of the
slow arm, where `p` has no token, `q` keeps its token and `c` is known to be `1`. -/
theorem twoOwners_resetSlow :
    Holds ((checkId, { kind := .scalar, known? := some 1 }) ::
        (maskedSlow ownedPQ []).set (uniqFVarId 1) { kind := .owned 0 }) [] []
      ((twoOwners outerCell).write checkId (.scalar (.uint8 1)))
      (twoOwnersDecremented.write checkId (.scalar (.uint8 1))) :=
  twoOwners_holds.resetSlow (var := { kind := .owned 1 }) (cell := 0) (kept := [])
    (by simp [ownedPQ, CertiLean.Source.Ownership.State.get?]) rfl
    (by simp [twoOwners, State.read]) List.nodup_nil (fun _ h => nomatch h)
    (fun _ h => nomatch h) rfl (by decide) (.nil _)
    (.genericHeap rfl (.tail (.nonfinal (object := sharedOuterCell) rfl rfl) (.refl _ _)))

/-- A projection `z` of field 0 of `p`. -/
def projId : FVarId := ⟨.num `_uniq 35⟩

/-- `p` with its token and the projection `z` of its field 0, borrowed from `p` with no token. -/
def ownedProj : CertiLean.Source.Ownership.State :=
  [(projId, { kind := .borrowed [uniqFVarId 1] 0, field? := some (uniqFVarId 1, 0) }),
    (uniqFVarId 1, { kind := .owned 1 })]

/-- `twoCell` with `z` reading the field `.heap 1` of cell 0. -/
def twoCellProj : Runtime.State := twoCell.write projId (.heap 1)

/-- `Holds` for `ownedProj` on `twoCellProj`: `Holds.push` of `z`, which holds no token, on
`twoCell_holds`. -/
theorem twoCellProj_holds : Holds ownedProj [] [] twoCellProj twoCellProj :=
  twoCell_holds.push (x := projId) (by decide) rfl (.heap 1)

/-- `twoCellProj` after the counted increment of cell 1, whose count goes from 1 to 2. -/
def twoCellProjIncremented : Runtime.State :=
  twoCellProj.replaceObject 1 (cell.withReferences (cell.header.references.increment 1))

/-- `Holds.maskedSlow` on `twoCellProj_holds` with the masked projection `z`: after the counted
increment of its value `.heap 1`, `Holds` holds for `maskedSlow`, where `z` has one borrowed
token. -/
theorem twoCellProj_maskedSlow :
    Holds (maskedSlow ownedProj [(projId, [uniqFVarId 1], 0, 0)]) [] [] twoCellProj
      twoCellProjIncremented :=
  twoCellProj_holds.maskedSlow (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (fun entry hentry => by
      rw [List.mem_singleton] at hentry
      subst hentry
      exact ⟨{ kind := .borrowed [uniqFVarId 1] 0, field? := some (uniqFVarId 1, 0) },
        by simp [ownedProj, CertiLean.Source.Ownership.State.get?], rfl⟩)
    (by simp [twoCellProj, State.read, State.write]) (.cons (.heap rfl) (.nil _))

/-- In `twoCellProj_maskedSlow`, `z` holds one borrowed token. -/
theorem twoCellProj_maskedSlow_get? :
    (maskedSlow ownedProj [(projId, [uniqFVarId 1], 0, 0)]).get? projId =
      some { kind := .borrowed [uniqFVarId 1] 1, field? := some (uniqFVarId 1, 0) } :=
  rfl

end SlowArm

section Checked

/-- `ownedPQ` with `p` definite, as `resetSwitch` requires of `x`. -/
def ownedPQDefinite : CertiLean.Source.Ownership.State :=
  [(uniqFVarId 1, { kind := .owned 1, definite := true }), (qId, { kind := .owned 1 })]

/-- `Holds` for `ownedPQDefinite` on the logical `twoOwners outerCell` and the counted
`twoOwners sharedOuterCell`. -/
theorem twoOwnersDefinite_holds :
    Holds ownedPQDefinite [] [] (twoOwners outerCell) (twoOwners sharedOuterCell) := by
  have htokens : tokensOf (twoOwners outerCell) ownedPQDefinite ++ [] = [.heap 0, .heap 0] := by
    simp [ownedPQDefinite, tokensOf, varTokens, twoOwners, State.read, qId,
      CertiLean.Source.Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ twoOwners_entry)
    (by simp [-uniqFVarId, ownedPQDefinite, pId_ne_qId])

/-- A search-mode checker context with no declarations. -/
def resetCtx : Ctx :=
  { program := { decls := [], prims := [] }, witness := {}, entries := [], search := true }

/-- The join point `resetJoin` with `p` and `q` in scope. -/
def resetJoinInfo : Join :=
  { params := resetJoin.params.toList, domain := [uniqFVarId 1, qId], entry := [] }

/-- `resetSwitch` accepts the switch of `resetCode` in `ownedPQDefinite`. -/
theorem resetSwitch_ownedPQDefinite :
    ∃ out, CertiLean.Source.Ownership.resetSwitch resetCtx ownedPQDefinite joinId resetJoinInfo
      ReuseRun.resetSwitch = .ok out := ⟨_, rfl⟩

/-- `Exec.resetSwitch_lockstep_of_holds` on `twoOwnersDefinite_holds`, the check
`resetSwitch_ownedPQDefinite` and the runs `resetCode_counted_shared` and
`resetCode_logical_shared`: the tokens are `.heap 0` and others, the state at the counted jump
covers the others and has its objects below `next`, and the entry states of `resetJoin` are
related by `Rel`. -/
theorem resetCode_lockstep_of_holds (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ (others : List Runtime.Value) (final : Runtime.State),
      (tokensOf (twoOwners outerCell) ownedPQDefinite ++ []).Perm (.heap 0 :: others) ∧
      final.CoversExcept [] others [] ∧ final.HeapBelowNext ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1)))
        (.unreach (.const `obj [])) (.unreachable twoOwnersCountedEntry) ∧
      Rel twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) := by
  obtain ⟨out, hcheck⟩ := resetSwitch_ownedPQDefinite
  obtain ⟨others, kept, final, hperm, hkept, hcovers, -, hbelow, -, hbody, -, hrel⟩ :=
    Exec.resetSwitch_lockstep_of_holds (cell := 0) (object := sharedOuterCell)
      resetSwitchOf?_resetCode twoOwnersDefinite_holds (State.cellsOwnedBy_nil _ _)
      (resetCode_counted_shared primitives joins) (resetCode_logical_shared primitives joins)
      hcheck (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl twoOwners_not_exclusive
      List.not_mem_nil
  obtain rfl : kept = [] := by
    cases kept with
    | nil => rfl
    | cons _ _ => cases hkept
  exact ⟨others, final, hperm, hcovers, hbelow, hbody, hrel⟩

/-- `Holds.resetSlow_of_check` on `twoOwnersDefinite_holds` and the check
`resetSwitch_ownedPQDefinite`, after the counted decrement of cell 0 from count 2 to 1: the check
accepts the jump of the slow arm from a state in which `Holds` holds. -/
theorem twoOwners_resetSlow_of_check :
    ∃ (slow : CertiLean.Source.Ownership.State) (slowOut : Out),
      jump resetCtx slow joinId resetJoinInfo [.erased, .fvar checkId]
          (some [{ kind := .token (some flagId) (uniqFVarId 1) ReuseRun.resetSwitch.size },
            { kind := .flag }]) = .ok slowOut ∧
      Holds slow [] [] ((twoOwners outerCell).write checkId (.scalar (.uint8 1)))
        (twoOwnersDecremented.write checkId (.scalar (.uint8 1))) := by
  obtain ⟨out, hcheck⟩ := resetSwitch_ownedPQDefinite
  exact twoOwnersDefinite_holds.resetSlow_of_check hcheck (cell := 0) (kept := [])
    (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl (.nil _)
    (.genericHeap rfl (.tail (.nonfinal (object := sharedOuterCell) rfl rfl) (.refl _ _)))

/-- `Holds.resetSlow_site_of_check` on the same check and decrement: `Holds` also holds at the
site of the jump of the slow arm, for the variables `p q` in the domain of `resetJoinInfo`. -/
theorem twoOwners_resetSlow_site :
    ∃ (slow : CertiLean.Source.Ownership.State) (slowOut : Out),
      jump resetCtx slow joinId resetJoinInfo [.erased, .fvar checkId]
          (some [{ kind := .token (some flagId) (uniqFVarId 1) ReuseRun.resetSwitch.size },
            { kind := .flag }]) = .ok slowOut ∧
      Holds slow [] [] ((twoOwners outerCell).write checkId (.scalar (.uint8 1)))
        (twoOwnersDecremented.write checkId (.scalar (.uint8 1))) ∧
      Holds ((CertiLean.Source.Ownership.normalize slow).filter fun entry =>
          resetJoinInfo.domain.contains entry.1) [] []
        ((twoOwners outerCell).write checkId (.scalar (.uint8 1)))
        (twoOwnersDecremented.write checkId (.scalar (.uint8 1))) := by
  obtain ⟨out, hcheck⟩ := resetSwitch_ownedPQDefinite
  exact twoOwnersDefinite_holds.resetSlow_site_of_check hcheck (cell := 0) (kept := [])
    (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl (.nil _)
    (.genericHeap rfl (.tail (.nonfinal (object := sharedOuterCell) rfl rfl) (.refl _ _)))

/-- `ownedP` with `p` definite. -/
def ownedPDefinite : CertiLean.Source.Ownership.State :=
  [(uniqFVarId 1, { kind := .owned 1, definite := true })]

/-- `Holds` for `ownedPDefinite` on `twoCell`. -/
theorem twoCellDefinite_holds : Holds ownedPDefinite [] [] twoCell twoCell := by
  have htokens : tokensOf twoCell ownedPDefinite ++ [] = [.heap 0] := by
    simp [ownedPDefinite, tokensOf, varTokens, twoCell, State.read,
      CertiLean.Source.Ownership.Kind.tokens]
  exact Holds.of_entry (htokens ▸ twoCell_entry) (by simp [ownedPDefinite])

/-- The join point `resetJoin` with `p` in scope. -/
def resetJoinP : Join :=
  { params := resetJoin.params.toList, domain := [uniqFVarId 1], entry := [] }

/-- `resetSwitch` accepts the switch of `resetCode` in `ownedPDefinite`. -/
theorem resetSwitch_ownedPDefinite :
    ∃ out, CertiLean.Source.Ownership.resetSwitch resetCtx ownedPDefinite joinId resetJoinP
      ReuseRun.resetSwitch = .ok out := ⟨_, rfl⟩

/-- `Exec.resetSwitch_mixed_of_check` on `twoCellDefinite_holds`, the check
`resetSwitch_ownedPDefinite`, the counted run `resetCode_exec` (fast arm) and the logical run
`resetCode_logical_exec` (slow arm), keeping the field `.heap 1`: the entry states of `resetJoin`
are related outside `f`, `t` and `c`. -/
theorem resetCode_mixed_of_check (primitives : Runtime.Primitives) (joins : JoinEnv) :
    ∃ atJump : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0)))
        (.unreach (.const `obj [])) (.unreachable twoCellEntry) ∧
      RelOutside [flagId.name, tokenId.name, checkId.name] twoCellLogicalEntry
        ((atJump.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))) := by
  obtain ⟨out, hcheck⟩ := resetSwitch_ownedPDefinite
  obtain ⟨-, atJump, -, -, -, -, -, -, -, -, hbody, -, hrel⟩ :=
    Exec.resetSwitch_mixed_of_check (kept := [.heap 1]) (dropped := []) resetSwitchOf?_resetCode
      twoCellDefinite_holds (resetCode_exec primitives joins)
      (resetCode_logical_exec primitives joins) hcheck twoCell_read_p rfl rfl rfl rfl
      (List.Perm.refl _)
  exact ⟨atJump, hbody, hrel⟩

end Checked

end CertiLeanTest.Ownership.ReuseArms
