/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Enter
public import CertiLean.Source.Ownership.JoinTree

/-!
# The ownership contract of a callee whose body has join points

`OwningStep.ofTree` (`Ownership/Enter.lean`) gives the contract `OwningStep` of a callee whose body
is a `FinalTree` without jumps. This module gives it for every body that lifts with the token of a
returned value and grows its start state (`ReadyLifts` with `owned = true` and `grows = true`,
`Ownership/JoinTree.lean`), such as a sequence of join points in front of a `FinalTree` with jumps
to any of them (`ReadyLifts.joinPoint` after `FinalTree.readyLifts`).

* `JumpsReady.nil`: in check mode, the jumps of code under a context without join points (the
  checker's context at the start of a body, `walkDecl`) are ready under every join environment.
* `OwningStep.ofReadyLifts`: `OwningStep.ofLift` with the body lift of `ReadyLifts` at the entry
  state, under the empty join environment and a check-mode context without join points.
* `OwningCall.closedReady`: the contract of every call of a program that the checker accepts,
  when every body lifts so from its entry state (`OwningStep.closedCall` with
  `OwningStep.ofReadyLifts`).
* `joinShape`, `ReadyLifts.ofJoinShape`: a decidable check of a sequence of join points in front
  of a tree with jumps (each body and the tree by `finalShape`, the entry facts by `originsIn` and
  `entryBackers`), and the lift (`ReadyLifts`) of every code that it accepts.
* `LetPremise.withCall`: `LetPremise` does not read the calls of either primitive set.
* `OwningCall.closedJoinShaped`: `OwningCall.closedReady` for the bodies that `joinShape` accepts,
  with each body lift by `ReadyLifts.ofJoinShape`.
* `OwningCall.closedJoinTyped`: `OwningCall.closedJoinShaped` with the typing of the arguments
  (`ArgsTyped`), which gives the pending reads and the scalar parameters.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- In check mode, a context without join points has its jumps ready (`JumpsReady`) for every
`owned` and `grows`, under every join environment, from every state: `JoinsLift` of no join
points holds, and there is no join point to jump to. -/
theorem JumpsReady.nil {owned grows : Bool} {primitives primitives' : Primitives}
    {objects : Join → List FVarId} {joins : JoinEnv} {ctx : Ctx} {names : List Name}
    {state : Ownership.State} {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hsearch : ctx.search = false) (hjoins : ctx.joins = []) :
    JumpsReady owned primitives primitives' objects joins ctx names state jumps grows := by
  refine ⟨hsearch, fun _ => by rw [hjoins]; trivial, fun target join hjoin => ?_,
    fun _ target join hjoin => ?_⟩ <;> simp [hjoins] at hjoin

/-- The ownership contract of one callee body with join points, for every callee and every
caller: when the checker accepts the body from `paramState params` in check mode with a context
`ctx` without join points (as `walkDecl` checks a body), the logical run of the body from the
bound entry state `bound` returns `result`, and from every counted entry state for which `Tracks`
and `Backed` hold for `paramState params` (with the caller's kept tokens `kept` as frame) and
whose objects have their children present the body lifts with the token of a returned value and
grows that state (`ReadyLifts` with `owned = true` and `grows = true` under the empty join
environment, which `ReadyLifts.joinPoint` after `FinalTree.readyLifts` gives for a sequence of
join points in front of a `FinalTree` with jumps), the call meets `OwningStep` at the values of
the owned and of the borrowed parameters. The other premises are those of `OwningStep.ofLift`. -/
theorem OwningStep.ofReadyLifts {primitives primitives' : Primitives}
    {objects : Join → List FVarId} {names : List Name}
    {function : Name} {params : List (Param .impure)} {body : Code .impure}
    {values : List Runtime.Value} {logical bound final : Runtime.State} {result : Runtime.Value}
    {fuel : Nat} {ctx : Ctx} {out : Out}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hready : ∀ (kept : List Runtime.Value) (countedEntry : Runtime.State),
      Tracks primitives.byteOrder (paramState params) kept [] bound countedEntry →
      Backed (paramState params) kept bound countedEntry → ChildrenPresent countedEntry →
      ReadyLifts true primitives primitives' objects names (paramState params) kept bound
        countedEntry jumps fuel .empty ctx body true)
    (hsearch : ctx.search = false) (hjoins : ctx.joins = [])
    (hcheck : checkCodeWithFuel fuel ctx (paramState params) body = .ok out)
    (hexec : Exec (ghostRC (model primitives)) .empty bound body (.returned result final))
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter logical) = some bound)
    (hscalar : ∀ param value, (param, value) ∈ params.zip values → refType param.type = none →
      ∀ address, value ≠ .heap address)
    (hcall : ∀ counted countedEntry countedFinal : Runtime.State,
      CertiLean.bindParams (model primitives') params values (Source.Model.enter counted) =
        some countedEntry →
      Exec (model primitives'.withConcreteReferenceEffects) .empty countedEntry body
        (.returned result countedFinal) →
      primitives'.call function values counted (Source.Model.leave counted countedFinal) result) :
    OwningStep primitives' function values
      (((params.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
      ((params.zip values).filterMap fun entry => if entry.1.borrow then some entry.2 else none)
      logical (Source.Model.leave logical final) result :=
  OwningStep.ofLift (byteOrder := primitives.byteOrder) hnames hbind hscalar
    (fun kept countedEntry htracks hbacked hchildren =>
      have ⟨resultC, hrun, hlifted, hgrow⟩ := hready kept countedEntry htracks hbacked hchildren
        (.nil hsearch hjoins) out _ hcheck hexec
      ⟨resultC, hrun, hlifted, fun countedFinal hfinal => hgrow ⟨rfl, rfl⟩ result countedFinal
        hfinal⟩)
    hcall

/-- The ownership contract of every call of a program whose bodies may have join points, from the
checker's acceptance of the program (`Ownership.check P W`): the closed calls of the declarations of
`P` at values that meet a precondition `pre` meet `OwningCall` against the counted calls closed over
them (`closedCounted`), and the condition `Q`, when the primitive calls at such values do, the owned
and the borrowed arguments of a declaration are those of its parameters, its parameters have
distinct names, and every body run at such values under closed calls that meet `OwningStep` and `Q`
at such values is a run under some calls `R'` under which the body lifts with the token of a
returned value and grows its start state (`ReadyLifts` with `owned = true` and `grows = true`) from
every counted entry state for which `Tracks` and `Backed` hold for `paramState` and whose objects
have their children present, with the fuel and the context of the checker's walk over the body
(`check_body`, a check-mode context without join points), gives no heap reference to a parameter
that is not a reference and meets `Q` at its caller. The calls are those that meet a
condition `inv` of the function, the values and the caller state, as in `OwningStep.closedCall`. The
proof is `OwningStep.closedCall` with `OwningStep.ofReadyLifts` at each body, whose counted calls
are `closedCounted_body`; it is `OwningCall.closedChecked` with `ReadyLifts` in place of a
`FinalTree` without jumps. -/
theorem OwningCall.closedReady {P : Source.Program} {W : Witness}
    {primitives primitives' : Primitives}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map fun param => param.fvarId.name).Nodup)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (hdecl : ∀ d ∈ P.decls, ∀ values,
      owned d.name values = ((d.params.toList.map (·.borrow)).zip values).filterMap
          (fun entry => if entry.1 then none else some entry.2) ∧
      borrowed d.name values = (d.params.toList.zip values).filterMap
          (fun entry => if entry.1.borrow then some entry.2 else none))
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives))) (objects : Join → List FVarId)
          (names : List Name) (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          (∀ (kept : List Runtime.Value) (countedEntry : Runtime.State),
            Tracks primitives.byteOrder (paramState d.params.toList) kept [] bound countedEntry →
            Backed (paramState d.params.toList) kept bound countedEntry →
            ChildrenPresent countedEntry →
            ReadyLifts true { primitives with call := R' } (closedCounted P.decls primitives')
              objects names (paramState d.params.toList) kept bound countedEntry jumps
              (codeFuel body + 1) .empty
              { program := P, witness := W, entries := (W.joins.lookup d.name).getD [] } body
              true) ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  OwningStep.closedCall
    (fun function values hpre _ _ _ hstep => (hprim function values hpre _ _ _ hstep).mono
      fun _ _ _ _ _ hcall => Source.closedCall_prim hcall)
    hprimQ
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec => by
      obtain ⟨R', objects, names, jumps, hrun, hready, hscalar, hQ⟩ :=
        hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
      obtain ⟨out, hwalk⟩ := check_body hcheck hd hval
      rw [(hdecl d hd values).1, (hdecl d hd values).2]
      exact ⟨OwningStep.ofReadyLifts (primitives := { primitives with call := R' })
        (objects := objects) (names := names) (jumps := jumps) hready rfl rfl hwalk hrun
        (hnames d hd)
        ((bindParams_ghostRC (rt := model { primitives with call := R' }) _ _ _).trans
          ((bindParams_model { primitives with call := R' } primitives _ _ _).trans
            ((bindParams_ghostRC (rt := model primitives) _ _ _).symm.trans hbind)))
        hscalar fun _ _ _ hbindC hrunC => closedCounted_body hd hval hbindC hrunC, hQ⟩)
    function values hpre

/-- `originsIn join`: the origins of the field and slot facts of the records of the entry state of
`join` are variables of its domain (the decidable form of `EntryOrigins`). -/
def originsIn (join : Join) : Bool :=
  join.entry.all fun pair =>
    (pair.2.field?.all fun origin => join.domain.contains origin.1) &&
      pair.2.slot?.all fun origin => join.domain.contains origin.1

/-- `originsIn join` gives `EntryOrigins join`. -/
theorem entryOrigins_of_originsIn {join : Join} (h : originsIn join = true) :
    EntryOrigins join := by
  intro pair hpair
  have hp := List.all_eq_true.mp h pair hpair
  simp only [Bool.and_eq_true] at hp
  refine ⟨fun origin index hsome => ?_, fun origin slot hsome => ?_⟩
  · have hfield := hp.1
    rw [hsome] at hfield
    simpa using hfield
  · have hslot := hp.2
    rw [hsome] at hslot
    simpa using hslot

/-- The join point declarations of the sequence of join points at the head of `code`, outermost
first. -/
def joinDecls : Code .impure → List (FunDecl .impure)
  | .jp decl next => decl :: joinDecls next
  | _ => []

/-- The code after the sequence of join points at the head of `code`. -/
def joinTail : Code .impure → Code .impure
  | .jp _ next => joinTail next
  | code => code

/-- `joinShape signs scalar tagged lets calls objects names vars state fuel ctx code`: a decidable
check that `code` is a sequence of join points `jp decl (... next)` in front of a tree that
`finalShape` accepts with jumps (`jumps = true`) from the names `names`, the pending variables
`vars` and no fresh variable, where each join point `decl`, checked under the context `ctx` with
the join points before it: has an entry state `entry` in `ctx.entries`, is followed by no
`isShared` switch (`resetSwitchOf?`), is no join point of the context, has parameters of distinct
names other than the names of the variables of `state`, and has a body that `finalShape` accepts
without jumps from the names of `entry`, the pending variables `objects` of its join and no fresh
variable; the facts of `entry` have their origins in scope (`originsIn`) and the backers of its
borrowed records too (`entryBackers`), no record of `entry` is a flag, the pending variables of the
body take tokens at `entry`, and the names of the parameters are in `names`. The state of every
join point is `state`: a `jp` changes no state. -/
def joinShape (signs : Name → Option (List Bool)) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass)
    (objects : Join → List FVarId) (names : List Name) (vars : List FVarId)
    (state : Ownership.State) : Nat → Ctx → Code .impure → Bool
  | 0, _, _ => false
  | fuel + 1, ctx, code => match code with
    | .jp decl next => match ctx.entries.lookup decl.fvarId with
      | none => false
      | some entry =>
        (resetSwitchOf? fuel decl next).isNone && decide (decl.fvarId ∉ ctx.joins.map (·.1)) &&
          decide (∀ x ∈ state.map (·.1), ∀ param ∈ decl.params.toList,
            x.name ≠ param.fvarId.name) &&
          decide (decl.params.toList.map (·.fvarId.name)).Nodup &&
          finalShape signs scalar tagged lets calls false (codeFuel decl.value)
            (entry.map (·.1.name)) (objects ⟨decl.params.toList, state.map (·.1), entry⟩) []
            decl.value &&
          originsIn ⟨decl.params.toList, state.map (·.1), entry⟩ &&
          entryBackers ⟨decl.params.toList, state.map (·.1), entry⟩ &&
          decide (∀ pair ∈ entry, (pair.2.kind == .flag) = false) &&
          (objects ⟨decl.params.toList, state.map (·.1), entry⟩).all (takesTokenAt entry) &&
          decide (∀ param ∈ decl.params.toList, param.fvarId.name ∈ names) &&
          joinShape signs scalar tagged lets calls objects names vars state fuel
            { ctx with joins :=
              (decl.fvarId, ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } next
    | _ => finalShape signs scalar tagged lets calls true (fuel + 1) names vars [] code

/-- For every program: a sequence of join points in front of a tree with jumps that `joinShape`
accepts lifts (`ReadyLifts`, with `owned` and `grows`) from a state with `Tracks` (no reuse cells),
`Backed` and present children whose variables are distinct, when the calls meet the premises of
`FinalTree.ofShape` at no constructors with `OwningCall` from every state and the checker signs the
calls with borrow flags in `signs` (`signature`), the names of `state` are in `names`, none of its
records is a flag, the pending variables `vars` take tokens at `state` and read objects (tagged ones
only where the record is not definite), the run fits the `cases` of the tree after the join points
(`CasesFit` with `AltValue`), and at every jump to a join point `decl` of the sequence with an entry
`entry` in `ctx.entries` the pending variables of the body are bound to heap references and the
parameters that are not references get no heap reference (and, for `owned = true`, the body fits its
`cases` after the binding). For `owned = false`, no call is under `OwningCall` (`signs` is `none`)
and the counted objects are present (`ObjectsPresent`). It is `ReadyLifts.joinPoint` once per join
point (the trees are `FinalTree.ofShape` and their typing facts `finalShape_typed`) after
`FinalTree.readyLifts`. -/
theorem ReadyLifts.ofJoinShape {owned grows : Bool} {primitives primitives' : Primitives}
    {signs : Name → Option (List Bool)} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {objects : Join → List FVarId} {names : List Name} {vars : List FVarId}
    {state : Ownership.State} {frame : List Runtime.Value} {logical counted : Runtime.State}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcall : ∀ function flags, signs function = some flags → calls function = none →
      ∀ (args : List (Arg .impure)) (state : Runtime.State)
        (values owned borrowed : List Runtime.Value),
        EvalArgs (Runtime.model primitives) state args values →
        EvalArgs (Runtime.model primitives) state (callOwnedArgs flags args) owned →
        EvalArgs (Runtime.model primitives) state (callOwnedArgs (flags.map (!·)) args)
          borrowed →
        OwningCall primitives primitives' function values owned borrowed)
    (hresult : ∀ function flags, signs function = some flags → calls function = none →
      ∀ values state state' result, primitives.call function values state state' result →
        if scalar function then ∀ address, result ≠ .heap address
        else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hcalls : owned = false → ∀ function, signs function = none)
    (h : Tracks primitives.byteOrder state frame [] logical counted)
    (hnodupState : (state.map (·.1)).Nodup)
    (hnames : ∀ pair ∈ state, pair.1.name ∈ names)
    (hflags : ∀ pair ∈ state, (pair.2.kind == .flag) = false)
    (htakes : ∀ x ∈ vars, takesTokenAt state x = true)
    (hvars : ∀ x ∈ vars, ∃ value, logical.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → (state.get? x).any (!·.definite))
    (hpresent : owned = false → ObjectsPresent counted)
    (hbacked : Backed state frame logical counted) (hchildren : ChildrenPresent counted) :
    ∀ {fuel : Nat} {joins : JoinEnv} {ctx : Ctx} {code : Code .impure},
      joinShape signs scalar tagged lets calls objects names vars state fuel ctx code = true →
      (∀ function flags, signs function = some flags → signature ctx function = some flags) →
      (∀ decl ∈ joinDecls code, ∀ entry, ctx.entries.lookup decl.fvarId = some entry →
        ∀ args logical, jumps decl.fvarId args logical →
          (∀ values bound, EvalArgs (ghostRC (model primitives)) logical args values →
            CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values
              logical = some bound →
            (∀ x ∈ objects ⟨decl.params.toList, state.map (·.1), entry⟩,
              ∃ address, bound.read x = some (.heap address)) ∧
            (owned = true →
              ∃ jumps', CasesFit (ghostRC (model primitives)) AltValue jumps' bound decl.value)) ∧
          ∀ param arg, (param, arg) ∈ decl.params.toList.zip args → refType param.type = none →
            ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
              ∀ address, value ≠ .heap address) →
      CasesFit (ghostRC (model primitives)) AltValue jumps logical (joinTail code) →
      ReadyLifts owned primitives primitives' objects names state frame logical counted jumps
        fuel joins ctx code grows := by
  replace hcall := fun function flags hsign hnone args state values owned borrowed hvalues howned
      hborrowed (_ : CtorsAt [] state values) =>
    hcall function flags hsign hnone args state values owned borrowed hvalues howned hborrowed state
  replace hresult := fun function flags hsign hnone values state state' result
      (_ : CtorsAt [] state values) hrun =>
    hresult function flags hsign hnone values state state' result hrun
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hshape; simp [joinShape] at hshape
  | succ fuel ih =>
    intro joins ctx code hshape hsigns hjoins hfit
    simp only [joinShape] at hshape
    split at hshape
    · rename_i decl next
      split at hshape
      · exact absurd hshape (by simp)
      · rename_i entry hentry
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
          and_assoc] at hshape
        obtain ⟨hswitch, hnew, hfresh, hnodup, hbody, horigins, hbackers, hbodyFlags,
          hbodyTakes, hparamNames, hnext⟩ := hshape
        have hjoin := hjoins decl (List.mem_cons_self ..) entry hentry
        have htyped := finalShape_typed hbody
        exact ReadyLifts.joinPoint
          (ih hnext hsigns (fun d hd => hjoins d (List.mem_cons_of_mem _ hd)) hfit)
          hnodupState hswitch hentry hnew hfresh hnodup
          (FinalTree.ofShape hcall hresult hlets hclass hbody) hcalls hsigns
          (entryOrigins_of_originsIn horigins)
          (fun pair hpair => List.mem_map.mpr ⟨pair, hpair, rfl⟩) hbodyFlags
          (List.all_eq_true.mp hbodyTakes) hparamNames
          (fun args logical hjump => ⟨fun values bound hvalues hbind =>
            ((hjoin args logical hjump).1 values bound hvalues hbind).1,
            (hjoin args logical hjump).2⟩)
          (fun hown => ⟨htyped.2, hbackers, fun args logical hjump values bound hvalues hbind =>
            ((hjoin args logical hjump).1 values bound hvalues hbind).2 hown,
            fun _ => htyped.1⟩)
    · rename_i hne
      have htail : joinTail code = code := by
        unfold joinTail
        split
        · exact absurd rfl (hne _ _)
        · rfl
      rw [htail] at hfit
      have htyped := finalShape_typed hshape
      exact FinalTree.readyLifts (FinalTree.ofShape hcall hresult hlets hclass hshape) hcalls
        hsigns htyped.2 hfit h hnames hflags htakes hvars hpresent hbacked hchildren
        fun _ => htyped.1

/-- `LetPremise` does not read the calls of either primitive set: it passes to the same sets with
any other calls `call` and `call'`. -/
theorem LetPremise.withCall {primitives primitives' : Primitives} {value : LetValue .impure}
    (call call' : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop)
    (h : LetPremise primitives primitives' value) :
    LetPremise { primitives with call := call } { primitives' with call := call' } value := by
  cases value
  case sproj => exact h
  case box => exact h
  case pap => exact h
  all_goals cases h <;> first
    | exact ScalarValue.erased
    | exact ScalarValue.literal ‹_›
    | exact ScalarValue.unbox ‹_›

/-- `OwningCall.closedReady` for the bodies that the decidable check `joinShape` accepts: at a
precondition `pre`, the closed calls of the declarations of a program `P` that the checker
accepts with `W` meet `OwningCall` against the counted calls closed over them, and the condition
`Q`, when every body `body` of a declaration `d` passes `joinShape` from `paramState` of its
parameters, with the checker's signatures, names `names d` that hold the names of the parameters,
the fuel `codeFuel body + 1` and the context of the checker's walk over the body (the entries
`W.joins.lookup d.name`), under the premises of
`OwningCall.closedShaped` on the declarations, the primitive calls, the borrow flags, the results
and the `let` values, and every body run at values that meet `pre` under closed calls that meet
`OwningStep` and `Q` at such values is a run under some of these calls `R'` whose calls of the
functions with borrow flags and no class are at such values, reads objects at its pending
variables (tagged ones only where the record is not definite), at every jump to a join point
`decl` of the body with an entry in the witness binds the join's objects to heap references,
fits the `cases` of `decl`'s body after the binding and passes no heap reference to a parameter
of `decl` that is not a reference, fits the `cases` of the tree after the join points
(`joinTail`) under the jump condition `jumps`, was given no heap reference at a parameter that is
not a reference and meets `Q` at its caller. The calls are those that meet a
condition `inv` of the function, the values and the caller state. Each body lift is
`ReadyLifts.ofJoinShape`. -/
theorem OwningCall.closedJoinShaped {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {objects : Decl .impure → Join → List FVarId}
    {pending : Decl .impure → List FVarId} {names : Decl .impure → List Name}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hparamNames : ∀ d ∈ P.decls, ∀ param ∈ d.params.toList, param.fvarId.name ∈ names d)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      joinShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        (objects d) (names d) (pending d)
        (paramState d.params.toList) (codeFuel body + 1)
        { program := P, witness := W, entries := (W.joins.lookup d.name).getD [] } body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hobject : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result, Q function values state state' result →
      if scalar function then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values → inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives)))
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          (∀ function values state state' result, R' function values state state' result →
            R function values state state' result ∧ ∀ flags,
              signature { program := P, witness := W, entries := [] } function = some flags →
              calls function = none → pre function values ∧ inv function values state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          (∀ x ∈ pending d, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          (∀ decl ∈ joinDecls body, ∀ entry,
            ((W.joins.lookup d.name).getD []).lookup decl.fvarId = some entry →
            ∀ args before, jumps decl.fvarId args before →
              (∀ values' after,
                EvalArgs (ghostRC (model { primitives with call := R' })) before args values' →
                CertiLean.bindParams (ghostRC (model { primitives with call := R' }))
                  decl.params.toList values' before = some after →
                (∀ x ∈ objects d
                    ⟨decl.params.toList, (paramState d.params.toList).map (·.1), entry⟩,
                  ∃ address, after.read x = some (.heap address)) ∧
                ∃ jumps', CasesFit (ghostRC (model { primitives with call := R' })) AltValue
                  jumps' after decl.value) ∧
              ∀ param arg, (param, arg) ∈ decl.params.toList.zip args →
                refType param.type = none → ∀ value,
                  EvalArg (ghostRC (model { primitives with call := R' })) before arg value →
                  ∀ address, value ≠ .heap address) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound
            (joinTail body) ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result := by
  have hsig : ∀ d ∈ P.decls, signature { program := P, witness := W, entries := [] } d.name =
      some (d.params.toList.map (·.borrow)) := fun d hd => by
    simp only [signature, Readback.find?_name_of_mem hnodup hd]
  refine OwningCall.closedReady hcheck hnames hprim hprimQ
    (fun d hd values => ⟨howned _ _ (hsig d hd) (hcalls d hd) values, by
      rw [hborrowed _ _ (hsig d hd) (hcalls d hd), List.zip_map_left]
      exact List.filterMap_map⟩) ?_ function values hpre
  intro R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
  obtain ⟨R', jumps, hR', hrun, hvars, hjumps, hfit, hheap, hQ⟩ :=
    hbody R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec
  have hstep : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result,
      R' function values state state' result →
      OwningStep (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) state state' result ∧ Q function values state state' result :=
    fun _ flags hsign hnone _ _ _ _ h =>
      hR _ _ _ _ _ (hR' _ _ _ _ _ h).1 ((hR' _ _ _ _ _ h).2 flags hsign hnone).1
        ((hR' _ _ _ _ _ h).2 flags hsign hnone).2
  have hkeys : ((paramState d.params.toList).map (·.1)).Nodup := by
    have hids : (d.params.toList.map (·.fvarId)).Nodup :=
      List.Pairwise.of_map (S := fun a b : Lean.Name => a ≠ b) (fun x : FVarId => x.name)
        (fun _ _ hne heq => hne (heq ▸ rfl)) (by rw [List.map_map]; exact hnames d hd)
    simp only [paramState, List.map_reverse, List.map_map]
    exact (List.reverse_perm _).nodup_iff.mpr hids
  refine ⟨R', objects d, names d, jumps, hrun,
    fun kept countedEntry htracks hbacked hchildren => ?_, hheap, hQ⟩
  refine ReadyLifts.ofJoinShape (owned := true) (grows := true)
    (primitives := { primitives with call := R' })
    (primitives' := closedCounted P.decls primitives')
    (fun function flags hsign hnone _ => OwningCall.ofFlags
      (fun _ _ _ _ h => (hstep function flags hsign hnone _ _ _ _ h).1)
      (howned function flags hsign hnone) (hborrowed function flags hsign hnone))
    (fun _ _ hsign hnone _ _ _ _ h =>
      hobject _ _ hsign hnone _ _ _ _ (hstep _ _ hsign hnone _ _ _ _ h).2)
    (fun value h => (hlets value h).withCall R' _)
    (fun function kind hkind => (hclass function kind hkind).mono
      (fun _ _ _ _ h =>
        (Source.closedCall_cases (hsub _ _ _ _ _ (hR' _ _ _ _ _ h).1)).resolve_right
          fun ⟨d, hd, hname, _⟩ =>
            (nomatch (hcalls d hd).symm.trans ((congrArg calls hname).trans hkind)))
      (fun _ _ _ _ => ⟨fun h => (Source.closedCall_cases h).resolve_right
          fun ⟨d, hd, hname, _⟩ =>
            (nomatch (hcalls d hd).symm.trans ((congrArg calls hname).trans hkind)),
        fun h => Source.closedCall_prim (rt := model primitives'.withConcreteReferenceEffects)
          (P := P.decls) (enter := Source.Model.enter) (leave := Source.Model.leave) h⟩))
    (fun h => nomatch h) htracks hkeys (fun entry hentry => ?_) (paramState_flag _)
    (htakes d hd) hvars (fun h => nomatch h) hbacked hchildren (hshape d hd body hval)
    (fun _ _ h => h) (fun decl hdecl entry hentry args before hjump => ?_) hfit
  · simp only [paramState, List.mem_map, List.mem_reverse] at hentry
    obtain ⟨param, hparam, rfl⟩ := hentry
    exact hparamNames d hd param hparam
  · obtain ⟨hbound, hargs⟩ := hjumps decl hdecl entry hentry args before hjump
    exact ⟨fun values' after hvalues hafter =>
      ⟨(hbound values' after hvalues hafter).1, fun _ => (hbound values' after hvalues hafter).2⟩,
      hargs⟩

/-- `OwningCall.closedJoinShaped` at a precondition `pre` together with the typing of the
arguments (`ArgsTyped`) of every declaration of `P`, as `OwningCall.closedTyped` is
`OwningCall.closedShaped` with it: the pending variables of a body read objects
(`ArgsTyped.bind`) and the parameters that are not references get no heap reference
(`ArgsTyped`), so the body run need not show either; it shows the jump facts of its join points
and that it fits the `cases` of the tree after them. -/
theorem OwningCall.closedJoinTyped {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {objects : Decl .impure → Join → List FVarId}
    {pending : Decl .impure → List FVarId} {names : Decl .impure → List Name}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hparamNames : ∀ d ∈ P.decls, ∀ param ∈ d.params.toList, param.fvarId.name ∈ names d)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      joinShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        (objects d) (names d) (pending d)
        (paramState d.params.toList) (codeFuel body + 1)
        { program := P, witness := W, entries := (W.joins.lookup d.name).getD [] } body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result → Q function values state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hobject : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values state state' result, Q function values state state' result →
      if scalar function then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true)
    (hbody : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      (∀ function values state state' result, R function values state state' result →
        pre function values →
        (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) →
        inv function values state →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ArgsTyped d.params.toList values → ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives)))
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          (∀ function values state state' result, R' function values state state' result →
            R function values state state' result ∧ ∀ flags,
              signature { program := P, witness := W, entries := [] } function = some flags →
              calls function = none → pre function values ∧
                (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) ∧
                inv function values state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          (∀ decl ∈ joinDecls body, ∀ entry,
            ((W.joins.lookup d.name).getD []).lookup decl.fvarId = some entry →
            ∀ args before, jumps decl.fvarId args before →
              (∀ values' after,
                EvalArgs (ghostRC (model { primitives with call := R' })) before args values' →
                CertiLean.bindParams (ghostRC (model { primitives with call := R' }))
                  decl.params.toList values' before = some after →
                (∀ x ∈ objects d
                    ⟨decl.params.toList, (paramState d.params.toList).map (·.1), entry⟩,
                  ∃ address, after.read x = some (.heap address)) ∧
                ∃ jumps', CasesFit (ghostRC (model { primitives with call := R' })) AltValue
                  jumps' after decl.value) ∧
              ∀ param arg, (param, arg) ∈ decl.params.toList.zip args →
                refType param.type = none → ∀ value,
                  EvalArg (ghostRC (model { primitives with call := R' })) before arg value →
                  ∀ address, value ≠ .heap address) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound
            (joinTail body) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  OwningCall.closedJoinShaped
    (pre := fun function values =>
      pre function values ∧ ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values)
    hcheck hnodup hnames hparamNames hshape htakes hlets hcalls hclass
    (fun function values h => hprim function values h.1)
    (fun function values state state' result h => hprimQ function values state state' result h.1)
    howned hborrowed hobject
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec => by
      have hargs := hpre.2 d hd rfl
      obtain ⟨R', jumps, hR', hrun, hjumps, hfit, hQ⟩ :=
        hbody R hsub (fun _ _ _ _ _ h h₁ h₂ h₃ => hR _ _ _ _ _ h ⟨h₁, h₂⟩ h₃) d hd body hval
          values hpre.1 hargs state bound result final hinv hbind hexec
      refine ⟨R', jumps, fun _ _ _ _ _ h => ⟨(hR' _ _ _ _ _ h).1, fun flags hsign hnone =>
        and_assoc.mpr ((hR' _ _ _ _ _ h).2 flags hsign hnone)⟩, hrun,
        fun x hx => ArgsTyped.bind hargs (hnames d hd) hbind x (htakes d hd x hx), hjumps, hfit,
        fun param value hmem hnone address => ?_, hQ⟩
      have hvalue := hargs.2 param value hmem
      rw [hnone] at hvalue
      exact hvalue address)
    function values ⟨hpre, htyped⟩

end CertiLean.Source.Ownership.Invariant
