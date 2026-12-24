/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Ownership.ResetDelete
import CertiLeanTest.Ownership.ResetReuse

/-!
# The deletion of the token in the body of a `resetjp`, from the `isShared` switch

`deleteDecl p := cases p | C => jp j (t f) := del t; unreach; releaseCode`, with the constructor
`C` and the switch `releaseCode` of `tests/CertiLeanTest/Ownership/ResetReuse.lean`. The checker
accepts `deleteDecl` (`deleteDecl_accepted`).

`deleteDecl_delete` applies `Exec.resetSwitch_mixed_delete` in full at the join point `j`, from the
checker's state `ctorChecked` on `taggedCell` (cell 0 of count 1): the counted run
`releaseCode_delete_exec` takes the fast arm, enters `j` with `t` bound to `.heap 0` and frees cell
0; the logical run `releaseCode_delete_logical_exec` takes the slow arm, enters `j` with `t` bound
to `◾`, and its deletion is ghost. At `unreach` the checker accepts with `t` owned, `Values` holds
at the two states, and they are related outside `f t c u`. `deleteDecl_join` is the checker's
acceptance of the block and the entry state of `j` that both use.

`deleteDecl_delete_logical` applies `Exec.resetSwitch_mixed_delete_logical` at `j` with the
logical run only: the same checker facts, `Values` and relation hold at the counted state after
the deletion, and the counted run of `releaseCode` that frees cell 0 follows from the run of
`unreach` from that state. It is one instance of the general theorem, which holds for every
program.

`sharedDeleteDecl q p := jp j (t f) := del t; unreach; resetCode`, with the switch `resetCode` of
`tests/CertiLeanTest/Ownership/ReuseRun.lean` (`sharedDeleteDecl_accepted`).
`sharedDeleteDecl_delete` applies `Exec.resetSwitch_lockstep_delete` in full at `j`, from
`sharedChecked` on `twoOwners`, where `q` and `p` share cell 0 (count 2): both runs take the slow
arm (`resetCode_delete_shared`, `resetCode_delete_logical_shared`), enter `j` with `t` bound to
`◾` and delete it without a change of state. At `unreach` the checker accepts with `t` owned and
`Tracks` holds at the two states.
-/

namespace CertiLeanTest.Ownership.ResetDelete

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership CertiLean.Tactic.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership CertiLeanTest.Ownership.ReuseRun
open CertiLeanTest.Ownership.ResetEntry CertiLeanTest.Ownership.ResetReuse

/-- `jp j (t f) := del t; unreach`. -/
def deleteJoin : FunDecl .impure := resetJoin (.del tokenId (.unreach obj))

/-- `deleteDecl p := cases p | C => jp j (t f) := del t; unreach; releaseCode`. -/
def deleteDecl : Decl .impure :=
  decl `deleteDecl [pParam] (underCases ReuseCheck.oldCtor (.jp deleteJoin releaseCode))

/-- The checker accepts `deleteDecl` with the searched witness. -/
theorem deleteDecl_accepted : ruleOfDecl deleteDecl = none := by decide +kernel

/-- The program of `deleteDecl`. -/
def deleteProgram : Source.Program := { decls := [deleteDecl], prims := [] }

/-- The check-mode context of `deleteDecl` with the searched witness. -/
def deleteDeclCtx : Ctx :=
  { program := deleteProgram, witness := search deleteProgram [] [],
    entries := ((search deleteProgram [] []).joins.lookup `deleteDecl).getD [] }

/-- The counted run of `releaseCode` under `deleteJoin` enters `j` at `taggedEntry`
(`releaseCode_fast`), frees cell 0 and stops at `unreach`. -/
theorem releaseCode_delete_exec (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert deleteJoin)
      taggedCell releaseCode (.unreachable (taggedEntry.eraseObject 0)) :=
  releaseCode_fast primitives joins ((Exec.delete_iff _ _ _ _ _ _).mpr
    ⟨.heap 0, _, rfl, DeleteObject.heap (object := ReuseBody.oldCell) rfl, .unreachable⟩)

/-- The logical run of `releaseCode` under `deleteJoin` enters `j` at `taggedLogicalEntry`
(`releaseCode_slow`), deletes `◾` (ghost) and stops at `unreach`. -/
theorem releaseCode_delete_logical_exec (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert deleteJoin) taggedCell releaseCode
      (.unreachable taggedLogicalEntry) :=
  releaseCode_slow primitives joins ((Exec.delete_iff _ _ _ _ _ _).mpr
    ⟨.erased, _, rfl, rfl, .unreachable⟩)

/-- The checker accepts the block `jp j (t f) := del t; unreach; releaseCode` of `deleteDecl` from
`ctorChecked`, and the entry state of `j` in the witness has the origins of `ctorChecked`. -/
theorem deleteDecl_join : ∃ (out : Out) (entry : Source.Ownership.Entry),
    checkCodeWithFuel 5 deleteDeclCtx ctorChecked (.jp deleteJoin releaseCode) = .ok out ∧
    deleteDeclCtx.entries.lookup joinId = some entry ∧
    entry.all (fun pair =>
      (pair.2.field?.all fun field => (ctorChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (ctorChecked.map (·.1)).contains slot.1) = true := by
  obtain ⟨out, hcheck⟩ :
      ∃ out, checkCodeWithFuel 5 deleteDeclCtx ctorChecked (.jp deleteJoin releaseCode) =
        .ok out := by
    cases h : checkCodeWithFuel 5 deleteDeclCtx ctorChecked (.jp deleteJoin releaseCode) with
    | ok out => exact ⟨out, rfl⟩
    | error r =>
      have : (checkCodeWithFuel 5 deleteDeclCtx ctorChecked
          (.jp deleteJoin releaseCode)).toBool = true := by
        decide +kernel
      rw [h] at this
      cases this
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (deleteDeclCtx.entries.lookup joinId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (ctorChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (ctorChecked.map (·.1)).contains slot.1) = true := by
    have : (deleteDeclCtx.entries.lookup joinId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (ctorChecked.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (ctorChecked.map (·.1)).contains slot.1)) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  exact ⟨out, entry, hcheck, hentry, horigins⟩

/-- `Exec.resetSwitch_mixed_delete` at the join point `j` of `deleteDecl` from `ctorChecked` on
`taggedCell`, with the counted run `releaseCode_delete_exec` and the logical run
`releaseCode_delete_logical_exec`: the checker accepts `unreach` from the entry state of `j` with
`t` owned, `Values` holds for that state at the two states after the deletion, they are related
outside `f t c u`, and both runs stop at `unreach`. -/
theorem deleteDecl_delete {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.Entry) (var : Var) (outBody : Out) (counted' : Runtime.State),
      deleteDeclCtx.entries.lookup joinId = some entry ∧
      Source.Ownership.State.get? entry tokenId = some var ∧
      checkCodeWithFuel 3 deleteDeclCtx
        (Source.Ownership.State.set entry tokenId { var with kind := .owned 0 }) (.unreach obj) =
          .ok outBody ∧
      Values byteOrder (Source.Ownership.State.set entry tokenId { var with kind := .owned 0 })
        taggedLogicalEntry counted' ∧
      RelOutside [flagId.name, tokenId.name, checkId.name, releaseId.name] taggedLogicalEntry
        counted' ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert deleteJoin)
        counted' (.unreach obj) (.unreachable (taggedEntry.eraseObject 0)) ∧
      Exec (logicalModel primitives) (joins.insert deleteJoin) taggedLogicalEntry (.unreach obj)
        (.unreachable taggedLogicalEntry) := by
  obtain ⟨out, entry, hcheck, hentry, horigins⟩ := deleteDecl_join
  obtain ⟨var, outBody, counted', hget, hnext, hvalues, hrel, hrun, hlogicalRun⟩ :=
    Exec.resetSwitch_mixed_delete (byteOrder := byteOrder) (fuel := 3)
      (sw := ResetReuse.releaseSwitch) (body := .unreach obj) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0])
      (logicalJoins := joins) (logicalPrimitives := primitives)
      hcheck rfl rfl hentry taggedCell_tracks
      (releaseCode_delete_exec primitives joins) (releaseCode_delete_logical_exec primitives joins)
      rfl rfl rfl rfl rfl (List.Perm.refl _) (by simp [ctorChecked]) (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl
  exact ⟨entry, var, outBody, counted', hentry, hget, hnext, hvalues, hrel, hrun, hlogicalRun⟩

/-- `Exec.resetSwitch_mixed_delete_logical` at the join point `j` of `deleteDecl` from
`ctorChecked` on `taggedCell`, with the logical run `releaseCode_delete_logical_exec` and no
counted run: the checker accepts `unreach` from the entry state of `j` with `t` owned, `Values`
holds for that state at the logical state and the counted state after the deletion, they are
related outside `f t c u`, and the counted run of `releaseCode` that frees cell 0 follows from the
run of `unreach`. -/
theorem deleteDecl_delete_logical {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.Entry) (var : Var) (outBody : Out) (counted' : Runtime.State),
      deleteDeclCtx.entries.lookup joinId = some entry ∧
      Source.Ownership.State.get? entry tokenId = some var ∧
      checkCodeWithFuel 3 deleteDeclCtx
        (Source.Ownership.State.set entry tokenId { var with kind := .owned 0 }) (.unreach obj) =
          .ok outBody ∧
      Values byteOrder (Source.Ownership.State.set entry tokenId { var with kind := .owned 0 })
        taggedLogicalEntry counted' ∧
      RelOutside [flagId.name, tokenId.name, checkId.name, releaseId.name] taggedLogicalEntry
        counted' ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert deleteJoin)
        taggedCell releaseCode (.unreachable counted') := by
  obtain ⟨out, entry, hcheck, hentry, horigins⟩ := deleteDecl_join
  obtain ⟨var, outBody, counted', hget, hnext, hvalues, hrel, -, hrun⟩ :=
    Exec.resetSwitch_mixed_delete_logical (byteOrder := byteOrder) (fuel := 3)
      (sw := ResetReuse.releaseSwitch) (body := .unreach obj) (object := ReuseBody.oldCell)
      (kept := []) (dropped := [.tagged 0]) (primitives := primitives) (joins := joins)
      (logicalJoins := joins) (logicalPrimitives := primitives)
      hcheck rfl rfl hentry taggedCell_tracks taggedCell_children
      (releaseCode_delete_logical_exec primitives joins)
      rfl rfl rfl rfl rfl (List.Perm.refl _) (by decide) (by decide)
      (entryOrigins_of_all horigins) rfl
  exact ⟨entry, var, outBody, counted', hentry, hget, hnext, hvalues, hrel, hrun .unreachable⟩

section Shared

open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.ReuseArms

/-- `sharedDeleteDecl q p := jp j (t f) := del t; unreach; resetCode`. -/
def sharedDeleteDecl : Decl .impure :=
  decl `sharedDeleteDecl [qParam, pParam] (.jp deleteJoin resetCode)

/-- The checker accepts `sharedDeleteDecl` with the searched witness. -/
theorem sharedDeleteDecl_accepted : ruleOfDecl sharedDeleteDecl = none := by decide +kernel

/-- The program of `sharedDeleteDecl`. -/
def sharedDeleteProgram : Source.Program := { decls := [sharedDeleteDecl], prims := [] }

/-- The check-mode context of `sharedDeleteDecl` with the searched witness. -/
def sharedDeleteCtx : Ctx :=
  { program := sharedDeleteProgram, witness := search sharedDeleteProgram [] [],
    entries := ((search sharedDeleteProgram [] []).joins.lookup `sharedDeleteDecl).getD [] }

/-- The counted run of `resetCode` under `deleteJoin` from `twoOwners sharedOuterCell`, where
cell 0 has count 2, takes the shared arm: `dec p` brings the count to 1, the run enters `j` at
`twoOwnersCountedEntry` with `t` bound to `◾`, deletes it without a change of state and stops at
`unreach`. -/
theorem resetCode_delete_shared (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert deleteJoin)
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
      ⟨deleteJoin, [.erased, .scalar (.uint8 1)], twoOwnersCountedEntry, rfl,
        .cons .erased (.cons (.fvar hcheck') .nil), rfl,
        (Exec.delete_iff _ _ _ _ _ _).mpr ⟨.erased, _, rfl, DeleteObject.tagged 0 _, .unreachable⟩⟩

/-- The logical run of `resetCode` under `deleteJoin` from `twoOwners outerCell` takes the shared
arm as well, enters `j` at `twoOwnersLogicalEntry`, deletes `◾` (ghost) and stops at
`unreach`. -/
theorem resetCode_delete_logical_shared (primitives : Runtime.Primitives) (joins : JoinEnv) :
    Exec (logicalModel primitives) (joins.insert deleteJoin) (twoOwners outerCell) resetCode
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
      ⟨deleteJoin, [.erased, .scalar (.uint8 1)], twoOwnersLogicalEntry, rfl,
        .cons .erased (.cons (.fvar hcheck) .nil), rfl,
        (Exec.delete_iff _ _ _ _ _ _).mpr ⟨.erased, _, rfl, rfl, .unreachable⟩⟩

/-- `Exec.resetSwitch_lockstep_delete` at the join point `j` of `sharedDeleteDecl` from
`sharedChecked` on `twoOwners` (`Tracks` from `sharedChecked_holds` and `sharedChecked_values`),
where cell 0 has count 2, with the runs `resetCode_delete_shared` and
`resetCode_delete_logical_shared`: the checker accepts `unreach` from the entry state of `j` with
`t` owned, `Tracks` holds for that state at the two states, and both runs stop at `unreach`. -/
theorem sharedDeleteDecl_delete {byteOrder : ByteOrder} (primitives : Runtime.Primitives)
    (joins : JoinEnv) :
    ∃ (entry : Source.Ownership.Entry) (final : Runtime.State) (var : Var) (outBody : Out),
      sharedDeleteCtx.entries.lookup joinId = some entry ∧
      Source.Ownership.State.get? entry tokenId = some var ∧
      checkCodeWithFuel 1 sharedDeleteCtx
        (Source.Ownership.State.set entry tokenId { var with kind := .owned 0 }) (.unreach obj) =
          .ok outBody ∧
      Tracks byteOrder (Source.Ownership.State.set entry tokenId { var with kind := .owned 0 })
        [] [] twoOwnersLogicalEntry
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert deleteJoin)
        ((final.write tokenId .erased).write flagId (.scalar (.uint8 1))) (.unreach obj)
        (.unreachable twoOwnersCountedEntry) ∧
      Exec (logicalModel primitives) (joins.insert deleteJoin) twoOwnersLogicalEntry
        (.unreach obj) (.unreachable twoOwnersLogicalEntry) := by
  obtain ⟨out, hcheck⟩ :
      ∃ out, checkCodeWithFuel 3 sharedDeleteCtx sharedChecked (.jp deleteJoin resetCode) =
        .ok out := by
    cases h : checkCodeWithFuel 3 sharedDeleteCtx sharedChecked (.jp deleteJoin resetCode) with
    | ok out => exact ⟨out, rfl⟩
    | error r =>
      have : (checkCodeWithFuel 3 sharedDeleteCtx sharedChecked
          (.jp deleteJoin resetCode)).toBool = true := by
        decide +kernel
      rw [h] at this
      cases this
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp
    (show (sharedDeleteCtx.entries.lookup joinId).isSome = true by decide +kernel)
  have horigins : entry.all (fun pair =>
      (pair.2.field?.all fun field => (sharedChecked.map (·.1)).contains field.1) &&
        pair.2.slot?.all fun slot => (sharedChecked.map (·.1)).contains slot.1) = true := by
    have : (sharedDeleteCtx.entries.lookup joinId).map (fun entry => entry.all (fun pair =>
        (pair.2.field?.all fun field => (sharedChecked.map (·.1)).contains field.1) &&
          pair.2.slot?.all fun slot => (sharedChecked.map (·.1)).contains slot.1)) =
        some true := by
      decide +kernel
    rw [hentry] at this
    exact Option.some.inj this
  obtain ⟨final, var, outBody, hget, hnext, htracks, hrun, hlogicalRun⟩ :=
    Exec.resetSwitch_lockstep_delete (byteOrder := byteOrder) (fuel := 1)
      (sw := ReuseRun.resetSwitch) (body := .unreach obj) (object := sharedOuterCell) (cell := 0)
      (logicalJoins := joins) (logicalPrimitives := primitives)
      hcheck rfl rfl hentry ⟨sharedChecked_holds, sharedChecked_values⟩
      (resetCode_delete_shared primitives joins) (resetCode_delete_logical_shared primitives joins)
      (by simp [ReuseRun.resetSwitch, twoOwners, State.read]) rfl twoOwners_not_exclusive
      (by decide) (by decide) (entryOrigins_of_all horigins) rfl
  exact ⟨entry, final, var, outBody, hentry, hget, hnext, htracks, hrun, hlogicalRun⟩

end Shared

end CertiLeanTest.Ownership.ResetDelete
