/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.JoinTree
import CertiLeanTest.Ownership.JumpOwned

/-!
# Instances of the lift of a join point with a jumping continuation

* `letJump_lifted`: `JoinsLift.lift_joinPointTree` at `jp k (q) := return q; let x := ◾; jmp k p`
  from `ownedP` on `oneCell`: the jump comes after a `let` of the continuation.
* `outerJump_readyLifts`, `outerJump_liftedOwned`: `ReadyLifts.joinPoint` twice after
  `FinalTree.readyLifts` at `jp k (q) := return q; jp k₂ (q) := return q; jmp k p`, from `ownedP`
  on every two states with `Tracks`, `Backed` and present children, and its instance at
  `oneCell`: the jump goes to the older join point past the newer one, and the counted run keeps
  the token of the returned value and grows its start state (`grows = true`), without
  `ObjectsPresent`.
-/

namespace CertiLeanTest.Ownership.JoinTree

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Backed
open CertiLeanTest.Ownership.JumpOwned

/-- `let x : UInt8 := ◾`, binding `x` (`uniqFVarId 2`). -/
def erasedDecl : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `x, type := .const ``UInt8 [], value := .erased }

/-- `jp k (q) := return q; let x : UInt8 := ◾; jmp k p`: the jump comes after a `let`. -/
def letJump : Code .impure :=
  .jp retJoin (.let erasedDecl (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]))

/-- The state after `let x := ◾` and the binding of `q := .heap 0` on `oneCell`. -/
def letJumpEnd : Runtime.State :=
  ((oneCell.write (uniqFVarId 2) .erased).write (uniqFVarId 5) (.heap 0))

/-- `JoinsLift.lift_joinPointTree` at `letJump` from `oneCell_tracks` and `ownedP_backed`, for
every two primitive sets: the continuation `let x := ◾; jmp k p` is a `FinalTree` with jumps, and
the logical run, which jumps to `k` with `q := .heap 0` and returns `q`, lifts to a counted run
(`Lifted`). -/
theorem letJump_lifted (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        oneCell letJump resultC ∧
      Lifted (primitives := primitives) [] (.returned (.heap 0) letJumpEnd) resultC := by
  have hread : (oneCell.write (uniqFVarId 2) .erased).read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, Runtime.State.read, Runtime.State.write, uniqFVarId]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty oneCell letJump
      (.returned (.heap 0) letJumpEnd) :=
    .joinPoint (.letStep .erased
      (.jump (show JoinEnv.empty.insert retJoin (uniqFVarId 6) = some retJoin from rfl)
        (.cons (.fvar hread) .nil) rfl
        (.return (show letJumpEnd.read (uniqFVarId 5) = some (.heap 0) by
          simp [letJumpEnd, Runtime.State.read, Runtime.State.write]))))
  refine JoinsLift.lift_joinPointTree (objects := fun _ => [])
    (bodyNames := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (names := [(uniqFVarId 5).name,
      (uniqFVarId 1).name])
    (entry := oneJoin.entry) (vars := []) (fuel := 2) (ctx := retCtx) (out := {})
    (jumps := fun _ _ _ => True)
    ⟨rfl, fun _ => trivial, fun _ _ hjoin => (nomatch hjoin), fun h => nomatch h⟩
    oneCell_tracks
    (ownedP_backed [] oneCell oneCell) hexec rfl rfl rfl
    (by simp [retCtx, CertiLeanTest.Ownership.emptyCtx])
    (by simp [ownedP, joinParam, uniqFVarId]) (by simp)
    (.final (.return [] _) fun x hx => hx) (by simp [EntryOrigins, oneJoin])
    (by simp [oneJoin, uniqFVarId]) (by simp [oneJoin]; exact ⟨rfl, rfl⟩) (fun x hx => nomatch hx)
    (by simp [joinParam, uniqFVarId])
    (fun _ _ _ => ⟨fun _ _ _ _ x hx => by simp at hx, ?_⟩)
    (.letScalar .erased rfl (by decide) (.jump rfl))
    (by simp [LetsHold, LetTyped, erasedDecl]) (fun _ _ _ => trivial)
    (by simp [ownedP, uniqFVarId]) (by simp [ownedP]; rfl) (fun x hx => nomatch hx)
    (fun x hx => nomatch hx) oneCell_present.objectsPresent oneCell_children
  intro param arg hmem htype
  have hparam := (List.of_mem_zip hmem).1
  simp only [retJoin_params, List.mem_singleton] at hparam
  subst hparam
  simp [joinParam, ownedParam, EndToEnd.KeepOpt.parameter, EndToEnd.tobj, refType] at htype

/-- The join point `k₂ (q) := return q`, a second join point with the parameter `q`. -/
def retJoin₂ : FunDecl .impure :=
  .mk (uniqFVarId 7) `k₂ #[joinParam] EndToEnd.obj (.return (uniqFVarId 5))

@[simp] theorem retJoin₂_params : retJoin₂.params = #[joinParam] := rfl

@[simp] theorem retJoin₂_fvarId : retJoin₂.fvarId = uniqFVarId 7 := rfl

/-- `jp k (q) := return q; jp k₂ (q) := return q; jmp k p`: the jump goes to `k` past `k₂`. -/
def outerJump : Code .impure :=
  .jp retJoin (.jp retJoin₂ (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]))

/-- The check-mode context whose witness gives `k` and `k₂` the entry state of `oneJoin`. -/
def twoCtx : Ctx :=
  { CertiLeanTest.Ownership.emptyCtx with
    entries := [(uniqFVarId 6, oneJoin.entry), (uniqFVarId 7, oneJoin.entry)] }

/-- The argument of the parameter `q` of `k` and `k₂` is never one of scalar type. -/
theorem joinParam_object {args : List (Arg .impure)} {param : Param .impure} {arg : Arg .impure}
    (hmem : (param, arg) ∈ (#[joinParam] : Array (Param .impure)).toList.zip args)
    (htype : refType param.type = none) : False := by
  have hparam := (List.of_mem_zip hmem).1
  simp only [List.mem_singleton] at hparam
  subst hparam
  simp [joinParam, ownedParam, EndToEnd.KeepOpt.parameter, EndToEnd.tobj, refType] at htype

/-- `ReadyLifts.joinPoint` for `k` and for `k₂` after `FinalTree.readyLifts` of `jmp k p`, at
`outerJump` from `ownedP` with every frame on every two states with `Tracks`, `Backed` and present
children, for every two primitive sets: under the empty join environment and the entries of
`twoCtx` in a context of every program and witness, with every fuel from 2, every run of
`outerJump` that the checker accepts lifts to a counted run that keeps the token of a returned
value (`owned = true`) and grows the counted state (`grows = true`: the tree and the join bodies
have no field sets). `ObjectsPresent` is not used. -/
theorem outerJump_readyLifts (primitives primitives' : Runtime.Primitives)
    (program : Source.Program) (witness : Witness) (fuel : Nat)
    {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Tracks primitives.byteOrder ownedP frame [] logical counted)
    (hbacked : Backed ownedP frame logical counted) (hchildren : ChildrenPresent counted) :
    ReadyLifts true primitives primitives' (fun _ => []) [(uniqFVarId 5).name, (uniqFVarId 1).name]
      ownedP frame logical counted (fun _ _ _ => True) (fuel + 2) JoinEnv.empty
      { twoCtx with program, witness } outerJump true := by
  have hjump : ∀ (args : List (Arg .impure)) (logical : Runtime.State), True →
      (∀ values bound, EvalArgs (Source.ghostRC (Runtime.model primitives)) logical args values →
        CertiLean.bindParams (Source.ghostRC (Runtime.model primitives))
          (#[joinParam] : Array (Param .impure)).toList values logical = some bound →
        ∀ x ∈ ([] : List FVarId), ∃ address, bound.read x = some (.heap address)) ∧
      ∀ param arg, (param, arg) ∈ (#[joinParam] : Array (Param .impure)).toList.zip args →
        refType param.type = none →
        ∀ value, EvalArg (Source.ghostRC (Runtime.model primitives)) logical arg value →
          ∀ address, value ≠ .heap address :=
    fun _ _ _ => ⟨fun _ _ _ _ x hx => (nomatch hx),
      fun _ _ hmem htype => (joinParam_object hmem htype).elim⟩
  have hbase := FinalTree.readyLifts (owned := true) (grows := true) (primitives := primitives)
    (primitives' := primitives')
    (objects := fun _ => []) (signs := fun _ => none) (fuel := fuel) (frame := frame)
    (joins := (JoinEnv.empty.insert retJoin).insert retJoin₂)
    (ctx := { twoCtx with program, witness, joins :=
      (uniqFVarId 7, ⟨#[joinParam].toList, [uniqFVarId 1], oneJoin.entry⟩) ::
        (uniqFVarId 6, ⟨#[joinParam].toList, [uniqFVarId 1], oneJoin.entry⟩) :: [] })
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (vars := [])
    (code := .jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) (jumps := fun _ _ _ => True)
    (.jump rfl) (fun h => nomatch h) (fun _ _ h => nomatch h) (by simp [LetsHold])
    trivial h (by simp [ownedP, uniqFVarId]) (by simp [ownedP]; rfl)
    (fun x hx => nomatch hx) (fun x hx => nomatch hx) (fun h => Bool.noConfusion h)
    hbacked hchildren fun _ => .jmp
  have howned : ∀ decl : FunDecl .impure, decl.value = .return (uniqFVarId 5) → true = true →
      LetsHold LetTyped decl.value ∧
      entryBackers ⟨decl.params.toList, ownedP.map (·.1), oneJoin.entry⟩ = true ∧
      (∀ (args : List (Arg .impure)) (logical : Runtime.State), True →
        ∀ values bound, EvalArgs (Source.ghostRC (Runtime.model primitives)) logical args values →
          CertiLean.bindParams (Source.ghostRC (Runtime.model primitives)) decl.params.toList
            values logical = some bound →
          ∃ jumps', CasesFit (Source.ghostRC (Runtime.model primitives)) AltValue jumps' bound
            decl.value) ∧
      (true = true → FieldSetsFresh [] decl.value) := fun decl hvalue _ => by
    rw [hvalue]
    exact ⟨by simp [LetsHold], rfl, fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => True, by simp [CasesFit]⟩,
      fun _ => .return⟩
  exact (hbase.joinPoint (decl := retJoin₂)
    (entry := oneJoin.entry) (fuel := fuel) (signs := fun _ => none)
    (joins := JoinEnv.empty.insert retJoin) (ctx := { twoCtx with program, witness, joins :=
      (uniqFVarId 6, ⟨#[joinParam].toList, [uniqFVarId 1], oneJoin.entry⟩) :: [] })
    (bodyNames := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (by simp [ownedP]) rfl rfl
    (by simp [uniqFVarId]) (by simp [ownedP, joinParam, uniqFVarId])
    (by simp)
    (.final (.return [] _) fun x hx => hx) (fun h => nomatch h) (fun _ _ h => nomatch h)
    (by simp [EntryOrigins, oneJoin])
    (by simp [oneJoin, uniqFVarId]) (by simp [oneJoin]; exact ⟨rfl, rfl⟩) (fun x hx => nomatch hx)
    (by simp [joinParam, uniqFVarId]) hjump (howned retJoin₂ rfl)).joinPoint (decl := retJoin)
    (entry := oneJoin.entry) (signs := fun _ => none)
    (fuel := fuel + 1) (joins := JoinEnv.empty) (ctx := { twoCtx with program, witness })
    (bodyNames := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (by simp [ownedP]) rfl rfl
    (by simp [twoCtx, CertiLeanTest.Ownership.emptyCtx]) (by simp [ownedP, joinParam, uniqFVarId])
    (by simp) (.final (.return [] _) fun x hx => hx) (fun h => nomatch h)
    (fun _ _ h => nomatch h) (by simp [EntryOrigins, oneJoin])
    (by simp [oneJoin, uniqFVarId]) (by simp [oneJoin]; exact ⟨rfl, rfl⟩) (fun x hx => nomatch hx)
    (by simp [joinParam, uniqFVarId]) hjump (howned retJoin rfl)

/-- `outerJump_readyLifts` at `oneCell_tracks` and `ownedP_backed`, for every two primitive sets:
the checker accepts `outerJump`, and its logical run, which jumps past `k₂` to `k` with
`q := .heap 0` and returns `q`, lifts to a counted run that returns `.heap 0` with the token of
`q` (`LiftedOwned true`) and grows `oneCell` (`GrowsTo`). -/
theorem outerJump_liftedOwned (primitives primitives' : Runtime.Primitives) :
    ∃ resultC, Exec (Runtime.model primitives'.withConcreteReferenceEffects) JoinEnv.empty
        oneCell outerJump resultC ∧
      LiftedOwned (primitives := primitives) true []
        (.returned (.heap 0) (oneCell.write (uniqFVarId 5) (.heap 0))) resultC ∧
      GrowsTo oneCell resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, Runtime.State.read, uniqFVarId]
  have hexec : Exec (Source.ghostRC (Runtime.model primitives)) JoinEnv.empty oneCell outerJump
      (.returned (.heap 0) (oneCell.write (uniqFVarId 5) (.heap 0))) :=
    .joinPoint (.joinPoint (.jump (show (JoinEnv.empty.insert retJoin).insert retJoin₂
        (uniqFVarId 6) = some retJoin from rfl) (.cons (.fvar hread) .nil) rfl
      (.return (show (oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) =
        some (.heap 0) by simp [Runtime.State.read, Runtime.State.write]))))
  obtain ⟨resultC, hrun, hlifted, hgrow⟩ := outerJump_readyLifts primitives primitives'
    twoCtx.program twoCtx.witness 1 oneCell_tracks (ownedP_backed [] oneCell oneCell)
    oneCell_children
    ⟨rfl, fun _ => trivial, fun _ _ hjoin => (nomatch hjoin), fun _ _ _ hjoin => (nomatch hjoin)⟩
    {}
    _ rfl hexec
  exact ⟨resultC, hrun, hlifted, hgrow ⟨rfl, rfl⟩⟩

end CertiLeanTest.Ownership.JoinTree
