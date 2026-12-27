/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.JumpBacked
public import CertiLean.Source.Ownership.TreeValues

import all Lean.Compiler.LCNF.Basic

/-!
# Owned lifts through join points

`BodyLifts` gives `Lifted`, which forgets the token of a returned value. `BodyLiftsOwned`
(`Ownership/TreeFacts.lean`) asks for `LiftedOwned true`, so the counted run returns an owned
value, from `Tracks` and `Backed` at the entry state. `FinalTree.bodyLiftsOwned` proves it for a
`FinalTree` body without jumps (`Tracks.lift_finalTree`), and, when its field sets store into
fresh variables (`FieldSetsFresh []`), also its growth (`GrowsTo`). `Tracks.lift_jumpOwned`
(`Ownership/TreeFacts.lean`) lifts a checked jump to such a body with `LiftedOwned true`, and
with the growth of the body also the growth of the jump. `Tracks.lift_joinPointOwned` is the case
`jp decl (jmp decl.fvarId args)`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- A `FinalTree` body without jumps whose `let`s are typed, whose calls under `OwningCall` the
checker signs (`signature`), that the checker accepts from `entry`, whose names are among `names`,
without `flag` kinds, in which the variables `vars` take tokens, lifts with the token of a
returned value (`BodyLiftsOwned`, by `Tracks.lift_finalTree`); with `grows = true`, when its
field sets store into fresh variables (`FieldSetsFresh []`), its counted run also grows its start
state (`GrowsTo`). -/
theorem FinalTree.bodyLiftsOwned {primitives primitives' : Primitives} {joins : JoinEnv}
    {entry : Ownership.State} {names : List Name} {vars : List FVarId} {body : Code .impure}
    {fuel : Nat} {ctx : Ctx} {out : Out} {grows : Bool} {signs : Name → Option (List Bool)}
    (htree : FinalTree primitives primitives' signs (fun _ => []) false names vars body)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped body)
    (hbody : checkCodeWithFuel fuel ctx entry body = .ok out)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt entry x = true)
    (hsets : grows = true → FieldSetsFresh [] body) :
    BodyLiftsOwned primitives primitives' joins entry vars body grows := by
  intro logical counted frame result jumps h hbacked hvars hfit hchildren hrun
  obtain ⟨resultC, hrunC, hlifted, hgrows⟩ := Tracks.lift_finalTree (objects := fun _ => [])
    (owned := false) (grows := false) htree (fun h => nomatch h.1) hsigns
    (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun hj => Bool.noConfusion hj) hrun htyped
    hfit h hbody hnames (NoSwitch.of_noFlags hflags) htakes
    (fun x hx => (hvars x hx).elim fun address hread =>
      ⟨_, hread, trivial, fun _ heq => Value.noConfusion heq⟩)
    (fun hj => Bool.noConfusion hj.1) hbacked hchildren
  exact ⟨resultC, hrunC, hlifted, fun hg =>
    hgrows (.inl rfl) (hsets hg) h.below (.refl counted) fun _ hx => nomatch hx⟩

/-- `CasesFit` of the code of a join point from the state that binds its parameters. -/
theorem FunCasesFit.bind {rt : RuntimeModel} {fit : rt.State → Alt .impure → rt.Value → Prop}
    {jumps : FVarId → List (Arg .impure) → rt.State → Prop} {values : List rt.Value}
    {state state' : rt.State} {decl : FunDecl .impure}
    (h : FunCasesFit rt fit jumps values state decl)
    (hbind : CertiLean.bindParams rt decl.params.toList values state = some state') :
    CasesFit rt fit jumps state' decl.value := by
  cases decl
  exact h _ hbind

/-- For `jp decl (jmp decl.fvarId args)` that the checker accepts in check mode from a state with
`Tracks`, `Backed` and no reuse cells, that meets `AltValue` at its `cases`, whose body is a
`FinalTree` without jumps with typed `let`s, with the entry state `entry` of the witness whose
borrowed records have backers in the scope of the `jp` (`entryBackers`): under the premises of
`Tracks.lift_joinPoint` without `ObjectsPresent`, every logical run lifts to a counted run with
the concrete `dec` and the same outcome, with the token of a returned value
(`LiftedOwned true`); with `grows = true`, when the field sets of the body store into fresh
variables (`FieldSetsFresh []`), the counted run, when it returns, also grows `counted` and ends
with present children (`GrowsTo`). -/
theorem Tracks.lift_joinPointOwned {primitives primitives' : Primitives} {joins : JoinEnv}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {decl : FunDecl .impure} {args : Array (Arg .impure)}
    {out : Out} {entry : Ownership.Entry} {names : List Name} {vars : List FVarId} {grows : Bool}
    {result : ExecResult (ghostRC (model primitives))}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hbacked : Backed state frame logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jp decl (.jmp decl.fvarId args))
      result)
    (hfit : CasesFit (ghostRC (model primitives)) AltValue jumps logical
      (.jp decl (.jmp decl.fvarId args)))
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jp decl (.jmp decl.fvarId args)) = .ok out)
    (hsearch : ctx.search = false)
    (hswitch : resetSwitchOf? fuel decl (.jmp decl.fvarId args) = none)
    (hwitness : ctx.entries.lookup decl.fvarId = some entry)
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false names vars
      decl.value)
    (htyped : LetsHold LetTyped decl.value)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList, x.name ≠ param.fvarId.name)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (horigins : EntryOrigins ⟨decl.params.toList, state.map (·.1), entry⟩)
    (hbackers : entryBackers ⟨decl.params.toList, state.map (·.1), entry⟩ = true)
    (hpersistent : ∀ param arg, (param, arg) ∈ decl.params.toList.zip args.toList →
      ((entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hnames : ∀ pair ∈ entry, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt entry x = true)
    (hvars : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values logical =
        some bound →
      ∀ x ∈ vars, ∃ address, bound.read x = some (.heap address))
    (hsets : grows = true → FieldSetsFresh [] decl.value)
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jp decl (.jmp decl.fvarId args)) resultC ∧ LiftedOwned true frame result resultC ∧
          (grows = true → GrowsTo counted resultC) := by
  obtain ⟨entry', hwitness', hdomain, hkinds, ⟨outBody, hbody⟩, hnext⟩ :=
    checkCodeWithFuel_joinPoint_entry hswitch hsearch hcheck
  rw [hwitness] at hwitness'
  cases hwitness'
  simp only [CasesFit, BEq.rfl, ↓reduceIte] at hfit
  cases fuel with
  | zero => simp [checkCodeWithFuel] at hnext
  | succ fuel =>
    obtain ⟨resultC, hrun, hlifted⟩ := h.lift_jumpOwned (joins := joins.insert decl)
      (join := ⟨decl.params.toList, state.map (·.1), entry⟩) hbacked
      ((Exec.joinPoint_iff _ _ _ _ _ _).1 hexec) hnext hsearch (by simp [List.lookup])
      (by simp [JoinEnv.insert]) rfl
      (htree.bodyLiftsOwned (fun _ _ hs => nomatch hs) htyped hbody hnames hflags htakes hsets)
      ⟨hkinds, hnodup, nodup_of_entryDomain hdomain h.nodup hnodup hfresh,
        mem_of_entryDomain hdomain h.nodup hnodup hfresh, horigins⟩ hfresh
      (fun x hx => (entryDomain_required hdomain h.nodup hnodup hfresh).2.1
        (List.mem_append_left _ hx))
      (fun x hx => hx) hbackers hpersistent hvars
      (fun values bound hargs hbind => ⟨jumps, (hfit values hargs).bind hbind⟩) hchildren
    exact ⟨resultC, .joinPoint hrun, hlifted⟩

end CertiLean.Source.Ownership.Invariant
