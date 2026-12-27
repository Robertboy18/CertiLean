/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.JumpOwned

/-!
# A join point whose continuation is a tree with jumps

`JoinsLift.lift_joinPoint` covers `jp decl (jmp target args)` only. `JoinsLift.lift_joinPointTree`
covers `jp decl next` for every continuation `next` that is a `FinalTree` with jumps: `let`s,
`cases` and the other nodes of `FinalTree`, with jumps to `decl` or to older join points at its
leaves. `JoinsLift.joinPoint` gives the check of `next` in the extended context and `JoinsLift`
of that context, `JumpsReady.joinPoint` carries `JumpsReady` there, and `Tracks.lift_finalTree`
lifts `next` under it. `ReadyLifts.joinPoint` composes such steps over a sequence of join points;
with `owned = true` the lift keeps the token of a returned value without `ObjectsPresent`, also
through the calls under `OwningCall` of the tree (`FinalTree.owningCall`), and with
`grows = true`, when the field sets of the tree and of the join bodies store into fresh variables
(`FieldSetsFresh []`), the counted run also grows its start state (`GrowsTo`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `JumpsReady` passes from the context of `jp decl next` to the extended context of `next`,
under the extended join environment, whose join points lift when `owned = false` (`JoinsLift`,
which `JoinsLift.joinPoint` gives), when the parameter names of `decl` are among `names` and differ
from the names of the variables of `state`, and each jump to `decl` that `jumps` admits binds the
variables `objects` of the new join point to objects and gives the parameters of scalar type no
address; with `owned = true`, when the new join point has `JoinLiftsOwned` (with the same
`grows`). -/
theorem JumpsReady.joinPoint {owned : Bool} {primitives primitives' : Primitives}
    {objects : Join → List FVarId} {joins : JoinEnv} {ctx : Ctx} {names : List Name}
    {state : Ownership.State}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop} {decl : FunDecl .impure}
    {entry : Ownership.Entry} {grows : Bool}
    (h : JumpsReady owned primitives primitives' objects joins ctx names state jumps grows)
    (hjoins : owned = false → JoinsLift primitives primitives' primitives.byteOrder objects
      (joins.insert decl) ((decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) ::
        ctx.joins))
    (hnames : ∀ param ∈ decl.params.toList, param.fvarId.name ∈ names)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList, x.name ≠ param.fvarId.name)
    (hjump : ∀ args logical, jumps decl.fvarId args logical →
      (∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
        CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values logical =
          some bound → ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
            ∃ address, bound.read x = some (.heap address)) ∧
      ∀ param arg, (param, arg) ∈ decl.params.toList.zip args → refType param.type = none →
        ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
          ∀ address, value ≠ .heap address)
    (howned : owned = true → JoinLiftsOwned primitives primitives' objects (joins.insert decl)
      decl.fvarId ⟨decl.params.toList, state.map (·.1), entry⟩ jumps grows) :
    JumpsReady owned primitives primitives' objects (joins.insert decl) { ctx with joins :=
      (decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } names state
      jumps grows := by
  obtain ⟨hsearch, -, hready, hold⟩ := h
  refine ⟨hsearch, hjoins, fun target join hjoin => ?_, fun hown target join hjoin => ?_⟩
  · by_cases hk : target = decl.fvarId
    · subst hk
      simp [List.lookup] at hjoin
      subst hjoin
      exact ⟨hnames, hfresh, fun x hx => hx, hjump⟩
    · have hne : (target == decl.fvarId) = false := by simp [hk]
      simp only [List.lookup, hne] at hjoin
      exact hready target join hjoin
  · by_cases hk : target = decl.fvarId
    · subst hk
      simp [List.lookup] at hjoin
      subst hjoin
      exact howned hown
    · have hne : (target == decl.fvarId) = false := by simp [hk]
      simp only [List.lookup, hne] at hjoin
      obtain ⟨hr, hdomain, hbackers, body, hbody, hparams, hlifts, hfit⟩ :=
        hold hown target join hjoin
      exact ⟨hr, hdomain, hbackers, body, by simp [JoinEnv.insert, hne, hbody], hparams, hlifts,
        hfit⟩

/-- `ReadyLifts owned primitives primitives' objects names state frame logical counted jumps fuel
joins ctx code grows`: when the jumps of `code` from the checker state `state` are ready under the
join environment `joins` and the checker's context `ctx` (`JumpsReady`, with `grows`), every
logical run of `code` from `logical` that the checker accepts with `fuel` from `state` lifts from
`counted` to a counted run with the concrete `dec` and the same outcome (`LiftedOwned owned`, with
the frame `frame`: with `owned = true` the counted run keeps the token of a returned value); with
`owned = true` and `grows = true`, the counted run, when it returns, also grows `counted` and ends
with present children (`GrowsTo`). The state and the runtime states are those of the code before
its join points: a `jp` changes neither. -/
def ReadyLifts (owned : Bool) (primitives primitives' : Primitives) (objects : Join → List FVarId)
    (names : List Name) (state : Ownership.State) (frame : List Runtime.Value)
    (logical counted : Runtime.State)
    (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop) (fuel : Nat) (joins : JoinEnv)
    (ctx : Ctx) (code : Code .impure) (grows : Bool := false) : Prop :=
  JumpsReady owned primitives primitives' objects joins ctx names state jumps grows →
    ∀ (out : Out) (result : ExecResult (ghostRC (model primitives))),
      checkCodeWithFuel fuel ctx state code = .ok out →
      Exec (ghostRC (model primitives)) joins logical code result →
      ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code
        resultC ∧ LiftedOwned owned frame result resultC ∧
          (owned = true ∧ grows = true → GrowsTo counted resultC)

/-- A `FinalTree` with jumps whose `let`s are typed and whose run fits its `cases` (`CasesFit`
with `AltValue`), from a state with `Tracks` (no reuse cells) and `Backed`, under the premises of
`Tracks.lift_finalTree` for `jumping = true` (only for `owned = false`: `ObjectsPresent`, and no
calls under `OwningCall`, `signs` is `none`), lifts
under every join environment and context that sign its calls (`ReadyLifts`, by
`Tracks.lift_finalTree`); with `grows = true`, when its field sets store into fresh variables
(`FieldSetsFresh []`), it grows `counted` (`Tracks.lift_finalTree` at `start = counted`). -/
theorem FinalTree.readyLifts {owned grows : Bool} {primitives primitives' : Primitives}
    {signs : Name → Option (List Bool)} {objects : Join → List FVarId} {joins : JoinEnv}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {names : List Name} {vars : List FVarId}
    {code : Code .impure} {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (htree : FinalTree primitives primitives' signs (fun _ => []) true names vars code)
    (hcalls : owned = false → ∀ function, signs function = none)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped code)
    (hfit : CasesFit (ghostRC (model primitives)) AltValue jumps logical code)
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hnames : ∀ pair ∈ state, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ state, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt state x = true)
    (hvars : ∀ x ∈ vars, ∃ value, logical.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → (state.get? x).any (!·.definite))
    (hpresent : owned = false → ObjectsPresent counted)
    (hbacked : Backed state frame logical counted) (hchildren : ChildrenPresent counted)
    (hsets : grows = true → FieldSetsFresh [] code) :
    ReadyLifts owned primitives primitives' objects names state frame logical counted jumps fuel
      joins ctx code grows := fun hready _ _ hcheck hexec =>
  have ⟨resultC, hrun, hlifted, hgrow⟩ := Tracks.lift_finalTree htree (fun hj => hcalls hj.2)
    hsigns (fun _ _ _ _ => ctorsAt_nil _ _) (fun _ => hready)
    hexec htyped hfit h hcheck hnames (NoSwitch.of_noFlags hflags) htakes hvars
    (fun hj => hpresent hj.2) hbacked
    hchildren
  ⟨resultC, hrun, hlifted, fun hg => hgrow (.inr hg) (hsets hg.2) h.below (.refl counted)
    fun _ hx => nomatch hx⟩

/-- For every program: a join point `jp decl next` in front of a continuation that lifts in the
extended context (`ReadyLifts` of `next` under `joins.insert decl` and the context with the join
point of the witness's entry state `entry`) lifts (`ReadyLifts` with one more unit of fuel), when
no `isShared` switch follows it, `decl.fvarId` is not a join point of the context, the variables
of `state` are distinct with names other than the parameter names, `decl`'s body is a `FinalTree`
without jumps (the premises of `JoinsLift.joinPoint`) whose calls under `OwningCall` the checker
signs (`signature`), and the jumps to `decl` meet the premises of `JumpsReady.joinPoint`. For
`owned = false` the body has no such call (`signs` is `none`, for `JoinsLift`); for
`owned = true` (lifts with the token of a returned value), it may have them, when the `let`s of
the body are typed, the borrowed records of the entry state have backers in the
scope of the `jp` (`entryBackers`) and the body fits its `cases` after each jump's binding: the
checker's acceptance gives the rest of `JoinLiftsOwned` (`FinalTree.bodyLiftsOwned`). Applied
once per join point, it lifts a sequence of join points in front of a `FinalTree` with jumps
(`FinalTree.readyLifts`), whose jumps may go to any of them. With `owned = true` and
`grows = true`, when the field sets of the body store into fresh variables (`FieldSetsFresh []`),
the growth of the continuation's counted run (`GrowsTo counted`) is the growth of the `jp`'s. -/
theorem ReadyLifts.joinPoint {owned grows : Bool} {primitives primitives' : Primitives}
    {objects : Join → List FVarId} {joins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {logical counted : Runtime.State}
    {decl : FunDecl .impure} {next : Code .impure} {entry : Ownership.Entry}
    {bodyNames names : List Name} {signs : Name → Option (List Bool)}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hnext : ReadyLifts owned primitives primitives' objects names state frame logical counted jumps
      fuel (joins.insert decl) { ctx with joins :=
        (decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } next grows)
    (hnodupState : (state.map (·.1)).Nodup)
    (hswitch : resetSwitchOf? fuel decl next = none)
    (hwitness : ctx.entries.lookup decl.fvarId = some entry)
    (hnew : decl.fvarId ∉ ctx.joins.map (·.1))
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList, x.name ≠ param.fvarId.name)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hbody : FinalTree primitives primitives' signs (fun _ => []) false bodyNames
      (objects ⟨decl.params.toList, state.map (·.1), entry⟩) decl.value)
    (hcalls : owned = false → ∀ function, signs function = none)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (horigins : EntryOrigins ⟨decl.params.toList, state.map (·.1), entry⟩)
    (hbodyNames : ∀ pair ∈ entry, pair.1.name ∈ bodyNames)
    (hbodyFlags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (hbodyTakes : ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
      takesTokenAt entry x = true)
    (hparamNames : ∀ param ∈ decl.params.toList, param.fvarId.name ∈ names)
    (hjump : ∀ args logical, jumps decl.fvarId args logical →
      (∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
        CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values logical =
          some bound → ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
            ∃ address, bound.read x = some (.heap address)) ∧
      ∀ param arg, (param, arg) ∈ decl.params.toList.zip args → refType param.type = none →
        ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
          ∀ address, value ≠ .heap address)
    (howned : owned = true → LetsHold LetTyped decl.value ∧
      entryBackers ⟨decl.params.toList, state.map (·.1), entry⟩ = true ∧
      (∀ args logical, jumps decl.fvarId args logical →
        ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
          CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values logical =
            some bound →
          ∃ jumps', CasesFit (ghostRC (model primitives)) AltValue jumps' bound decl.value) ∧
      (grows = true → FieldSetsFresh [] decl.value)) :
    ReadyLifts owned primitives primitives' objects names state frame logical counted jumps
      (fuel + 1) joins ctx (.jp decl next) grows := by
  intro hready _ _ hcheck hexec
  obtain ⟨entry', hwitness', hdomain, hkinds, ⟨_, hbodyCheck⟩, hcheck'⟩ :=
    checkCodeWithFuel_joinPoint_entry hswitch hready.1 hcheck
  rw [hwitness] at hwitness'
  cases hwitness'
  have hjoins' : owned = false → JoinsLift primitives primitives' primitives.byteOrder objects
      (joins.insert decl) ((decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) ::
        ctx.joins) := by
    intro hown
    obtain rfl : signs = fun _ => none := funext (hcalls hown)
    exact ((hready.2.1 hown).joinPoint hcheck hready.1 hswitch hwitness hnew hnodupState hfresh
      hnodup hbody horigins hbodyNames hbodyFlags hbodyTakes).2
  have hlifts : owned = true → JoinLiftsOwned primitives primitives' objects (joins.insert decl)
      decl.fvarId ⟨decl.params.toList, state.map (·.1), entry⟩ jumps grows := by
    intro hown
    obtain ⟨htyped, hbackers, hfit, hsets⟩ := howned hown
    exact ⟨⟨hkinds, hnodup, nodup_of_entryDomain hdomain hnodupState hnodup hfresh,
        mem_of_entryDomain hdomain hnodupState hnodup hfresh, horigins⟩,
      fun x hx => (entryDomain_required hdomain hnodupState hnodup hfresh).2.1
        (List.mem_append_left _ hx), hbackers, decl, by simp [JoinEnv.insert], rfl,
      fun _ => hbody.bodyLiftsOwned hsigns htyped hbodyCheck hbodyNames hbodyFlags hbodyTakes
        hsets, hfit⟩
  obtain ⟨resultC, hrun, hlifted, hgrow⟩ :=
    hnext (hready.joinPoint hjoins' hparamNames hfresh hjump hlifts) _ _
      hcheck' ((Exec.joinPoint_iff _ _ _ _ _ _).1 hexec)
  exact ⟨resultC, .joinPoint hrun, hlifted, hgrow⟩

/-- For every program: when the checker accepts `jp decl next` that no `isShared` switch follows
from a state with `Tracks` (no reuse cells) and `Backed`, whose jumps are ready (`JumpsReady`:
check mode and `JoinsLift` of the context among them), with a `FinalTree` body of `decl` without
jumps (the premises of `JoinsLift.joinPoint`), and `next` is a `FinalTree` with jumps and no
calls under `OwningCall` (`signs` is `none`) whose `let`s are typed and whose run fits its `cases`
(`CasesFit` with `AltValue`), when the jumps to `decl` meet the premises of
`JumpsReady.joinPoint`, every logical run lifts to a counted run with the concrete `dec` and the
same outcome (`Lifted`): `ReadyLifts.joinPoint` after `FinalTree.readyLifts`. -/
theorem JoinsLift.lift_joinPointTree {primitives primitives' : Primitives}
    {objects : Join → List FVarId} {joins : JoinEnv}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {decl : FunDecl .impure} {next : Code .impure} {out : Out}
    {entry : Ownership.Entry} {bodyNames names : List Name} {vars : List FVarId}
    {result : ExecResult (ghostRC (model primitives))}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hready : JumpsReady false primitives primitives' objects joins ctx names state jumps)
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hbacked : Backed state frame logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jp decl next) result)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jp decl next) = .ok out)
    (hswitch : resetSwitchOf? fuel decl next = none)
    (hwitness : ctx.entries.lookup decl.fvarId = some entry)
    (hnew : decl.fvarId ∉ ctx.joins.map (·.1))
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList, x.name ≠ param.fvarId.name)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hbody : FinalTree primitives primitives' (fun _ => none) (fun _ => []) false bodyNames
      (objects ⟨decl.params.toList, state.map (·.1), entry⟩) decl.value)
    (horigins : EntryOrigins ⟨decl.params.toList, state.map (·.1), entry⟩)
    (hbodyNames : ∀ pair ∈ entry, pair.1.name ∈ bodyNames)
    (hbodyFlags : ∀ pair ∈ entry, (pair.2.kind == .flag) = false)
    (hbodyTakes : ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
      takesTokenAt entry x = true)
    (hparamNames : ∀ param ∈ decl.params.toList, param.fvarId.name ∈ names)
    (hjump : ∀ args logical, jumps decl.fvarId args logical →
      (∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
        CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values logical =
          some bound → ∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
            ∃ address, bound.read x = some (.heap address)) ∧
      ∀ param arg, (param, arg) ∈ decl.params.toList.zip args → refType param.type = none →
        ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
          ∀ address, value ≠ .heap address)
    (htree : FinalTree primitives primitives' (fun _ => none) (fun _ => []) true names vars next)
    (htyped : LetsHold LetTyped next)
    (hfit : CasesFit (ghostRC (model primitives)) AltValue jumps logical next)
    (hnames : ∀ pair ∈ state, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ state, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt state x = true)
    (hvars : ∀ x ∈ vars, ∃ value, logical.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → (state.get? x).any (!·.definite))
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jp decl next) resultC ∧ Lifted frame result resultC :=
  have ⟨resultC, hrun, hlifted, _⟩ := (htree.readyLifts (owned := false) (grows := false)
    (ctx := { ctx with joins := _ :: ctx.joins }) (fun _ _ => rfl) (fun _ _ h => nomatch h) htyped
    hfit h hnames hflags htakes hvars
    (fun _ => hpresent) hbacked hchildren fun hg => Bool.noConfusion hg).joinPoint h.nodup hswitch
    hwitness hnew hfresh hnodup hbody (fun _ _ => rfl) (fun _ _ h => nomatch h)
    horigins hbodyNames hbodyFlags hbodyTakes hparamNames hjump (fun h => Bool.noConfusion h)
    hready _ _ hcheck hexec
  ⟨resultC, hrun, hlifted.lifted⟩

end CertiLean.Source.Ownership.Invariant
