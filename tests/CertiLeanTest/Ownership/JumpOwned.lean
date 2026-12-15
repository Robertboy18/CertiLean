/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.JumpOwned
import CertiLeanTest.Ownership.Generated
import CertiLeanTest.Ownership.JumpBacked

/-!
# Instances of the owned lift through a join point

* `retJump_liftedOwned`: `Tracks.lift_joinPointOwned` at `jp k (q) := return q; jmp k p` from
  `ownedP` on `oneCell`: the counted run returns `.heap 0` with its token (`LiftedOwned true`)
  and grows `oneCell` (`GrowsTo`, from `FieldSetsFresh [] (return q)`).
-/

namespace CertiLeanTest.Ownership.JumpOwned

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Backed

/-- The join point `k (q) := return q` with the parameter `q` of `oneJoin`. -/
def retJoin : FunDecl .impure :=
  .mk (uniqFVarId 6) `k #[joinParam] EndToEnd.obj (.return (uniqFVarId 5))

@[simp] theorem retJoin_params : retJoin.params = #[joinParam] := rfl

/-- `jp k (q) := return q; jmp k p`. -/
def retJump : Code .impure :=
  .jp retJoin (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])

/-- The check-mode context whose witness gives `k` the entry state of `oneJoin`. -/
def retCtx : Ctx :=
  { CertiLeanTest.Ownership.emptyCtx with entries := [(uniqFVarId 6, oneJoin.entry)] }

/-- `Tracks.lift_joinPointOwned` at `retJump` from `oneCell_tracks` and `ownedP_backed`: the
checker accepts `retJump` in check mode, and its logical run, which jumps to `k` with
`q := .heap 0` and returns `q`, lifts to a counted run that returns `.heap 0` with the token of
`q` and grows `oneCell` with present children (`GrowsTo`), for every two primitive sets. -/
theorem retJump_liftedOwned (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        oneCell retJump resultC ∧
      LiftedOwned (primitives := primitives) true []
        (.returned (.heap 0) (oneCell.write (uniqFVarId 5) (.heap 0))) resultC ∧
      GrowsTo oneCell resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, Runtime.State.read]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty oneCell retJump
      (.returned (.heap 0) (oneCell.write (uniqFVarId 5) (.heap 0))) :=
    .joinPoint (.jump (show JoinEnv.empty.insert retJoin (uniqFVarId 6) = some retJoin from rfl)
      (.cons (.fvar hread) .nil) rfl
      (.return (show (oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [Runtime.State.read, Runtime.State.write])))
  refine (Tracks.lift_joinPointOwned (grows := true)
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name])
    (entry := oneJoin.entry) (vars := []) (fuel := 2) (ctx := retCtx) (out := {})
    (jumps := fun _ _ _ => True) oneCell_tracks (ownedP_backed [] oneCell oneCell) hexec
    (by simp [retJoin, CasesFit, FunCasesFit]) rfl rfl rfl rfl
    (.final (.return [] _) fun x hx => hx) trivial
    (by simp [ownedP, joinParam, uniqFVarId]) (by simp)
    (by simp [EntryOrigins, oneJoin]) rfl (fun param arg hmem hkind => ?_)
    (by simp [oneJoin, uniqFVarId]) (by simp [oneJoin]; exact ⟨rfl, rfl⟩) (fun x hx => nomatch hx)
    (fun _ _ _ _ x hx => nomatch hx) (fun _ => .return) oneCell_children).imp
    fun _ hout => ⟨hout.1, hout.2.1, hout.2.2 rfl⟩
  simp at hmem
  obtain ⟨rfl, -⟩ := hmem
  simp [oneJoin, joinParam, uniqFVarId] at hkind

end CertiLeanTest.Ownership.JumpOwned
