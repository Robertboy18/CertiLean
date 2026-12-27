/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Ownership.ModelCalls
public import CertiLean.Source.Ownership.CasesFitLayout
public import CertiLean.Source.Ownership.ResultCtorsFit

/-!
# The typed ownership contract of the closed calls

* `OwningCall.closedFieldsAt`: `OwningCall.closedTyped` with its body premise from
  `bodies_fieldsAt`, at a call condition that gives, and is given by, `FieldsObjects` of the
  caller state, `CtorsAt` of the values at the constructors assumed of the parameters of the
  callee and a condition `cond` of the call, for every program that the checker accepts with
  those constructors assumed and checked at the calls, whose `cases` fit at calls under `cond`
  and whose body runs under `cond` are runs under calls under `cond`: every closed call meets the
  ownership contract against the closed counted calls and returns values of the kinds of its
  function (`KindResults`).
* `OwningCall.closedFieldsAt_annotateResultCtors`: the same for every program with distinct names
  whose primitive calls are of functions outside it, when the checker accepts its annotation with
  the constructors that its bodies return (`resultCtors`), with the premises at the annotation
  except the one on the `cases`, which is at the program (`casesFit_annotateResultCtorsAt`); the
  counted calls stay closed over the annotation. The contract at the annotation is carried back to
  the closed calls of the program at every call condition by
  `OwningCall.typed_of_annotateResultCtors`.
* `OwningCall.closedFieldsModelAt`: the same under the source model (`Source.Model.prims` on both
  sides), for every program with distinct names none of which is a modeled extern, whose witness
  imports only functions with a class: the premises on the primitive calls are discharged (the
  source model has no call of a declaration of the program, `Source.Model.Prim.not_of_not_mem`;
  the modeled externs keep `FieldsObjects`, `FieldsObjects.prim`; the classes are those that
  `ModelClass` admits, `ModelClass.premise`).
* At the condition `True` (every run is one under calls under `True`, `Source.exec_mono`):
  `OwningCall.closedFields`, `OwningCall.closedFields_annotateResultCtors` and
  `OwningCall.closedFieldsModel`, with the premise on the `cases` of the body runs.
* At the condition `CallLayouts` of the arguments, for every program whose bodies `layoutChecked`
  accepts and whose calls pass `CallsLayoutTyped`, with no premise on the `cases`:
  `OwningCall.closedFieldsLayouts` (`exec_bodyLayouts` restricts the run, `CasesFit.ofLayouts`
  gives the fit of every `cases`), `OwningCall.closedFieldsLayouts_annotateResultCtors` and
  `OwningCall.closedFieldsLayoutsModel` (`layoutRuns_annotateResultCtors`: the closed calls of the
  annotation are closed calls of the program, `closedCall_of_annotateResults`, the runs of the
  annotated bodies are runs at arguments with their layouts, `exec_bodyLayouts_annotateResults`;
  at the source model the primitive transitions and the extern calls keep the layouts,
  `prims_keepsLayouts` and `LayoutsKept.prim`).
* From one `Bool` for the per-program premises at the annotation (`typedModelCheck`, sound by
  `typedModelCheck_sound`, with the join tables of the whole annotation) and one for the layouts
  of the bodies (`bodiesAll` of `layoutChecked`, `bodiesAll_sound`):
  `OwningCall.closedFieldsModelChecked` and `OwningCall.closedFieldsLayoutsModelChecked`, whose
  other premises are on the `let`s and the classes that the source model admits, the borrow flags
  of the parameters, and the `cases` of the body runs or the calls (`CallsLayoutTyped`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- **The typed ownership contract at a call condition.** `OwningCall.closedTyped` at a call
condition `inv` that gives `FieldsObjects` of the caller state, `CtorsAt` of the values at the
constructors `ctors` assumes of the parameters of the callee and a condition `cond` of the call,
and that these give back (`hinv`, `hinv'`), and at the result condition `KindResults`, for every
program that the checker accepts with `ctors` assumed and checked at the calls. The body premise is
`bodies_fieldsAt` at `cond` (under primitives that keep the locals, the kinds and `FieldsObjects`,
whose calls at values that fit the parameters keep `FieldsObjects` and return values of their
kinds, for bodies that `checkedCalls` accepts and whose `cases` fit at calls under `cond`), at the
body run that `hrun` restricts to calls under `cond`; `hctors` comes from the call condition
(`CtorsFit.ofCtorsAt`, `AssumedCtors.ofBind`). For every program; `OwningCall.closedFields` is the
condition `True`, `OwningCall.closedFieldsLayouts` the layouts of the arguments. -/
theorem OwningCall.closedFieldsAt {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    {inv cond : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W ctors ctors = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hinv : ∀ function values state, inv function values state → FieldsObjects state ∧
      CtorsAt ((ctors.lookup function).getD []) state values ∧ cond function values state)
    (hinv' : ∀ function values state, FieldsObjects state →
      CtorsAt ((ctors.lookup function).getD []) state values → cond function values state →
      inv function values state)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body)
    (hrun : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values state bound result final,
      cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
        (.returned result final) →
      Exec (Source.withCall (ghostRC (model primitives))
          fun f vs s s' v => R f vs s s' v ∧ cond f vs s) .empty bound body
        (.returned result final))
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result := by
  refine OwningCall.closedTyped (inv := inv)
    (fits := fun function => (ctors.lookup function).getD [])
    hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed
    KindResults.object ?_ function values hpre₀ htyped
    (fun d hd _ _ _ _ hinv₀ hbind => AssumedCtors.ofBind
      (CtorsFit.ofCtorsAt (inv := inv) hnames fun _ _ _ _ h => (hinv _ _ _ h).2.1) hd
        (hnames d hd) hinv₀ hbind)
    (fun _ _ _ h => h)
  intro R hsub _ d hd body hval values hp hargs state bound result final hinv₀ hbind hexec
  obtain ⟨hstate, -, hcond⟩ := hinv _ _ _ hinv₀
  obtain ⟨R', jumps, hR', hrest⟩ := bodies_fieldsAt (cond := cond) (jumps := jumps)
    hkeeps hprims hfields hnames hcall hpre hchecked hcases
    (fun f vs s s' v => R f vs s s' v ∧ cond f vs s) (fun _ _ _ _ _ h => hsub _ _ _ _ _ h.1)
    d hd body hval values hp hargs state bound result final hstate hcond hbind
    (hrun R hsub d hd body hval values state bound result final hcond hbind hexec)
  exact ⟨R', jumps, fun _ _ _ _ _ h => ⟨(hR' _ _ _ _ _ h).1.1,
    fun flags hsign hnone hctors =>
      let ⟨hpre, hargs, hstate⟩ := (hR' _ _ _ _ _ h).2 flags hsign hnone
      ⟨hpre, hargs, hinv' _ _ _ hstate hctors (hR' _ _ _ _ _ h).1.2⟩⟩, hrest⟩

/-- **The typed ownership contract.** `OwningCall.closedTyped` at the call condition
`FieldsObjects` of the caller state and `CtorsAt` of the values at the constructors `ctors` assumes
of the parameters of the callee, and at the result condition `KindResults`, for every program that
the checker accepts with `ctors` assumed and checked at the calls, with the body premise from
`bodies_fields` (under primitives that keep the locals, the kinds and `FieldsObjects`, whose calls
at values that fit the parameters keep `FieldsObjects` and return values of their kinds, for bodies
that `checkedCalls` accepts and that fit their `cases`), `hctors` from the call condition
(`CtorsFit.ofCtorsAt`, `AssumedCtors.ofBind`) and the trees that ask the contract of a call at
`CtorsAt` of the checked constructors.
`OwningCall.closedFieldsAt` at the condition `True`. -/
theorem OwningCall.closedFields {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcheck : Ownership.check P W ctors ctors = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body)
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result :=
  OwningCall.closedFieldsAt
    (inv := fun function values state =>
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values)
    (cond := fun _ _ _ => True) hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim
    hprimQ howned hborrowed hkeeps hprims hfields hcall hpre hchecked
    (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) (fun _ _ _ h₁ h₂ _ => ⟨h₁, h₂⟩)
    (fun R hsub d hd body hval values hargs state bound _ hbind =>
      hcases R hsub d hd body hval values hargs state bound hbind)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hexec => exec_mono (fun _ _ _ _ _ h => ⟨h, trivial⟩) hexec)
    function values hpre₀ htyped

/-- **The typed ownership contract of a program from that of its annotation.** For every program
`P` with distinct names whose primitive calls are of functions outside it, its annotation `P'`
with `resultCtors` and every call condition `inv`: when the closed calls of `P'` from caller states
of `inv` meet the ownership contract against `counted` and their results meet `kinds` (at the
distinct names of `P'` and at values typed at the declaration of `function` in `P'`), so do the
closed calls of `P` (`OwningCall.of_annotateResultCtors`, `closedCall_annotateResultCtors_outside`).
For every program. -/
theorem OwningCall.typed_of_annotateResultCtors {primitives counted : Primitives}
    (plain : primitives.smallTags = false)
    {P P' : Source.Program} {inv : Name → List Runtime.Value → Runtime.State → Prop}
    {kinds : Runtime.State → Runtime.State → Runtime.Value → Prop} {function : Name}
    {values owned borrowed : List Runtime.Value}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P.decls, d.name ≠ f)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values)
    (h : P'.names.Nodup → (∀ d ∈ P'.decls, d.name = function → ArgsTyped d.params.toList values) →
      OwningCall { primitives with
          call := fun function values state state' result => inv function values state ∧
            Source.closedCall (rt := ghostRC (model primitives)) P'.decls primitives.call
              Source.Model.enter Source.Model.leave function values state state' result }
        counted function values owned borrowed ∧
      ∀ state state' result, inv function values state →
        Source.closedCall (rt := ghostRC (model primitives)) P'.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result →
        kinds state state' result) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      counted function values owned borrowed ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      kinds state state' result := by
  subst hannotate
  obtain ⟨hown, hkinds⟩ := h (by
      show ((P.decls.map (annotateResultsDecl (resultCtors P.decls))).map (·.name)).Nodup
      rw [List.map_map]
      exact hnodup)
    fun d hd hname => by
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      exact htyped d₀ hd₀ hname
  exact ⟨OwningCall.of_annotateResultCtors (base := primitives) plain hnodup houtside hown,
    fun state state' result hinv hcall => hkinds state state' result hinv
      (closedCall_annotateResultCtors_outside plain hnodup houtside hcall)⟩

/-- **The typed ownership contract at a call condition, at the annotation with the constructors
that the bodies return.** `OwningCall.closedFieldsAt` at the annotation `P'` of a program `P` with
distinct names whose primitive calls are of functions outside it, carried back to `P`: the
premises hold at `P'`, except the one on the `cases`, which holds at the bodies of `P`
(`casesFit_annotateResultCtorsAt`, with the typed `let`s of the annotated bodies from
`finalShape_typed`), and the run restriction `hrun`, which holds at the annotated bodies of `P`.
Every closed call of `P` meets the ownership contract against the counted calls closed over `P'`
(`OwningCall.of_annotateResultCtors`) and returns values of the kinds of its function at `P'`
(`closedCall_annotateResultCtors_outside`). For every program. -/
theorem OwningCall.closedFieldsAt_annotateResultCtors {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    {inv cond : Name → List Runtime.Value → Runtime.State → Prop}
    (plain : primitives.smallTags = false)
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P.decls, d.name ≠ f)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P'.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P', witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P'.decls function values → pre function values)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hinv : ∀ function values state, inv function values state → FieldsObjects state ∧
      CtorsAt ((ctors.lookup function).getD []) state values ∧ cond function values state)
    (hinv' : ∀ function values state, FieldsObjects state →
      CtorsAt ((ctors.lookup function).getD []) state values → cond function values state →
      inv function values state)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P'.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body)
    (hrun : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P'.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values state bound result final,
      cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound
        (Ownership.annotateResults (resultCtors P.decls) body) (.returned result final) →
      Exec (Source.withCall (ghostRC (model primitives))
          fun f vs s s' v => R f vs s s' v ∧ cond f vs s) .empty bound
        (Ownership.annotateResults (resultCtors P.decls) body) (.returned result final))
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P'.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  refine OwningCall.typed_of_annotateResultCtors plain rfl hnodup houtside htyped
    fun hnodup' htyped' => ?_
  exact OwningCall.closedFieldsAt (inv := inv) (cond := cond) (jumps := jumps)
    hcheck hnodup' hnames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed hkeeps
    hprims hfields hcall hpre hchecked hinv hinv'
    (casesFit_annotateResultCtorsAt hnodup houtside
      (fun d hd body hval => (finalShape_typed (hshape d hd body hval)).2) hcases)
    (fun R hsub d hd body hval values state bound result final hcond hbind hexec => by
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      cases hv₀ : d₀.value with
      | extern _ => simp only [annotateResultsDecl, hv₀] at hval <;> cases hval
      | code body₀ =>
          have hbody : body = Ownership.annotateResults (resultCtors P.decls) body₀ := by
            simp only [annotateResultsDecl, hv₀, DeclValue.code.injEq] at hval
            exact hval.symm
          subst hbody
          exact hrun R hsub d₀ hd₀ body₀ hv₀ values state bound result final hcond hbind hexec)
    function values hpre₀ htyped'

/-- **The typed ownership contract at the annotation with the constructors that the bodies
return.** For every program `P` with distinct names whose primitive calls are of functions outside
it, and its annotation `P'` with `resultCtors` (`Program.annotateResults`): when the premises of
`OwningCall.closedFields` hold at `P'`, except the one on the `cases` of the body runs, which holds
at `P` (`casesFit_annotateResultCtors`, with the typed `let`s of the annotated bodies from
`finalShape_typed`), every closed call of `P` meets the ownership contract against the counted
calls closed over `P'` (`OwningCall.of_annotateResultCtors`) and returns values of the kinds of its
function at `P'` (`closedCall_annotateResultCtors_outside`): `OwningCall.closedFields` at `P'`,
carried back by `OwningCall.typed_of_annotateResultCtors`. -/
theorem OwningCall.closedFields_annotateResultCtors {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (plain : primitives.smallTags = false)
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P.decls, d.name ≠ f)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P'.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P', witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P'.decls function values → pre function values)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P'.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body)
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P'.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  exact OwningCall.typed_of_annotateResultCtors plain rfl hnodup houtside htyped
    fun hnodup' htyped' => OwningCall.closedFields hcheck hnodup' hnames hshape htakes hlets hcalls
      hclass hprim hprimQ howned hborrowed hkeeps hprims hfields hcall hpre hchecked
      (casesFit_annotateResultCtors hnodup houtside
        (fun d hd body hval => (finalShape_typed (hshape d hd body hval)).2) hcases)
      function values hpre₀ htyped'

/-- **The typed ownership contract at a call condition, at the source model.**
`OwningCall.closedFieldsAt_annotateResultCtors` under the source model on both sides
(`Source.Model.prims`), for every program `P` with distinct names whose declarations are no
primitives of the model (`hprims`), whose witness imports only functions with a class in `calls`
(`himports`) and whose annotation `P'` with `resultCtors` the checker accepts with classes that
`ModelClass` admits: the premises on the primitive calls are discharged as in
`OwningCall.closedFieldsModel` (the source model has no call of a declaration of `P`,
`Source.Model.Prim.not_of_not_mem`; the kinds of the calls of the functions with borrow flags and no
class, `signature_decl`; `FieldsObjects.prim`; `prims_keepsLocals`, `prims_fitsKinds`,
`prims_keepsFields`; `ModelClass.premise`), and the premises on the call condition are those of
`OwningCall.closedFieldsAt_annotateResultCtors`. For every program. -/
theorem OwningCall.closedFieldsModelAt {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    {inv cond : Name → List Runtime.Value → Runtime.State → Prop}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hinv : ∀ function values state, inv function values state → FieldsObjects state ∧
      CtorsAt ((ctors.lookup function).getD []) state values ∧ cond function values state)
    (hinv' : ∀ function values state, FieldsObjects state →
      CtorsAt ((ctors.lookup function).getD []) state values → cond function values state →
      inv function values state)
    (hcases : ∀ R : Source.CallRel (ghostRC (model Source.Model.prims)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model Source.Model.prims)) P'.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
          state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, cond d.name values state →
      CertiLean.bindParams (ghostRC (model Source.Model.prims)) d.params.toList
        values (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model Source.Model.prims)) R) AltValue jumps bound body)
    (hrun : ∀ R : Source.CallRel (ghostRC (model Source.Model.prims)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model Source.Model.prims)) P'.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
          state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values state bound result final,
      cond d.name values state →
      CertiLean.bindParams (ghostRC (model Source.Model.prims)) d.params.toList values
        (Source.Model.enter state) = some bound →
      Exec (Source.withCall (ghostRC (model Source.Model.prims)) R) .empty bound
        (Ownership.annotateResults (resultCtors P.decls) body) (.returned result final) →
      Exec (Source.withCall (ghostRC (model Source.Model.prims))
          fun f vs s s' v => R f vs s s' v ∧ cond f vs s) .empty bound
        (Ownership.annotateResults (resultCtors P.decls) body) (.returned result final))
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  have hdecl : ∀ {d}, d ∈ (P.annotateResults (resultCtors P.decls)).decls → d.name ∈ P.names :=
    fun hd => by
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      exact List.mem_map_of_mem (f := (·.name)) hd₀
  have hnot : ∀ {function}, function ∈ P.names → ∀ {values state state' result},
      ¬ Source.Model.prims.call function values state state' result := fun hmem => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hmem
    exact Source.Model.Prim.not_of_not_mem (hprims d hd)
  exact OwningCall.closedFieldsAt_annotateResultCtors (pre := fun function _ => function ∈ P.names)
    (inv := inv) (cond := cond) (jumps := jumps)
    rfl rfl hnodup
    (fun _ _ _ _ _ hcall d hd hname => by
      subst hname
      exact hnot (List.mem_map_of_mem hd) hcall)
    hcheck hnames hshape htakes hlets hcalls
    (fun function kind hkind => (hclass function kind hkind).premise)
    (fun _ _ hpre _ _ _ hcall => absurd hcall (hnot hpre))
    (fun _ _ _ _ _ hpre hcall => absurd hcall (hnot hpre))
    (fun _ _ hsign hnone values => by
      obtain ⟨d, hd, rfl, rfl⟩ := signature_decl himports hsign hnone
      exact howned d hd values)
    (fun _ _ hsign hnone values => by
      obtain ⟨d, hd, rfl, rfl⟩ := signature_decl himports hsign hnone
      exact hborrowed d hd values)
    prims_keepsLocals prims_fitsKinds prims_keepsFields
    (fun f _ _ _ _ hcall _ => ⟨fun h => FieldsObjects.prim h hcall, fun _ hkind => by
      unfold callKinds at hkind
      split at hkind
      · rename_i hsome
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hsome
        obtain ⟨hnone, flags, hsign⟩ := hsome
        obtain ⟨d, hd, rfl, -⟩ := signature_decl himports hsign hnone
        exact absurd hcall (hnot (hdecl hd))
      · cases hkind⟩)
    (fun _ _ hsign hnone _ _ => by
      obtain ⟨d, hd, rfl, -⟩ := signature_decl himports hsign hnone
      exact hdecl hd)
    hchecked hinv hinv' hcases hrun function values hfunction htyped

/-- **The typed ownership contract at the source model.**
`OwningCall.closedFields_annotateResultCtors` under the source model on both sides
(`Source.Model.prims`), for every program `P` with distinct names whose declarations are no
primitives of the model (`hprims`), whose witness imports only functions with a class in `calls`
(`himports`) and whose annotation `P'` with `resultCtors` the checker accepts with classes that
`ModelClass` admits: every closed call of a declaration of `P` from a caller state of
`FieldsObjects` at values that are cells of the constructors `ctors` assumes of the parameters of
the callee meets the ownership contract against the counted calls closed over `P'`, and returns
values of the kinds of its function. The premises on the primitive calls hold at the precondition
that the function is a declaration of `P`, of which the source model has no call
(`Source.Model.Prim.not_of_not_mem`), and so do the kinds of the calls of the functions with borrow
flags and no class (`signature_decl`); the modeled externs keep `FieldsObjects`
(`FieldsObjects.prim`) and the primitive transitions keep the locals, the kinds and `FieldsObjects`
(`prims_keepsLocals`, `prims_fitsKinds`, `prims_keepsFields`); `hclass` is `ModelClass.premise`. The
other premises are those of `OwningCall.closedFields_annotateResultCtors`, with `howned` and
`hborrowed` at the declarations of `P'`.
`OwningCall.closedFieldsModelAt` at the condition `True`. -/
theorem OwningCall.closedFieldsModel {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model Source.Model.prims)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model Source.Model.prims)) P'.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
          state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model Source.Model.prims)) d.params.toList
        values (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model Source.Model.prims)) R) AltValue jumps bound body)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result :=
  OwningCall.closedFieldsModelAt
    (inv := fun function values state =>
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values)
    (cond := fun _ _ _ => True) hannotate hnodup hprims hcheck hnames hshape htakes hlets hcalls
    hclass himports howned hborrowed hchecked
    (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) (fun _ _ _ h₁ h₂ _ => ⟨h₁, h₂⟩)
    (fun R hsub d hd body hval values hargs state bound _ hbind =>
      hcases R hsub d hd body hval values hargs state bound hbind)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hexec => exec_mono (fun _ _ _ _ _ h => ⟨h, trivial⟩) hexec)
    function hfunction values htyped

/-- **The typed ownership contract with the `cases` fit from the layouts.**
`OwningCall.closedTyped` at the call condition `FieldsObjects` of the caller state, `CtorsAt` of
the values at the constructors `ctors` assumes and `CallLayouts` of the values at `layouts` and
`types`, as `OwningCall.closedFields`, with no premise on the `cases` of the body runs: for every
program whose bodies `layoutChecked` accepts (at one `layouts` and `types`) and whose calls pass
`CallsLayoutTyped`, under primitives that keep the layouts and whose calls keep them, the body run
of a call at values with their layouts is one under calls at values with theirs
(`exec_bodyLayouts`), and every `cases` of it fits its value (`CasesFit.ofLayouts` from
`LayoutsHold.ofArgsLayouts` at the binding, in `bodies_fieldsAt`). For every program.
`OwningCall.closedFieldsAt` at the condition `CallLayouts`. -/
theorem OwningCall.closedFieldsLayouts {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hcheck : Ownership.check P W ctors ctors = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hlayout : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      layoutChecked layouts types body = true)
    (hcallsTyped : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (CallsLayoutTyped types P.decls) body)
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result :=
  OwningCall.closedFieldsAt
    (inv := fun function values state =>
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        CallLayouts layouts types P.decls function values state)
    (cond := fun f vs s => CallLayouts layouts types P.decls f vs s) (jumps := fun _ _ _ => True)
    hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed hkeeps
    hprims hfields hcall hpre hchecked (fun _ _ _ h => h) (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩)
    (fun _ hsub d hd body hval _ _ _ _ hlay hbind =>
      CasesFit.ofLayouts hlayouts hkeeps
        (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
        (fun _ _ _ _ _ h => closedCall_layoutsKept hlayouts hcallKept hlayout (hsub _ _ _ _ _ h))
        body (fun _ _ _ _ => trivial) (hlayout d hd body hval) _
        (LayoutsHold.ofArgsLayouts (hnames d hd) (hlay d hd rfl) hbind))
    (fun _ hsub d hd body hval _ _ _ _ _ hlay hbind hexec =>
      exec_bodyLayouts hlayouts hkeeps
        (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
        (fun _ _ _ _ _ h => closedCall_layoutsKept hlayouts hcallKept hlayout (hsub _ _ _ _ _ h))
        (hnames d hd) (hlay d hd rfl) hbind (hlayout d hd body hval) (hcallsTyped d hd body hval)
        hexec)
    function values hpre₀ htyped

/-- **The run restriction at an annotated body.** `exec_bodyLayouts` at the annotation of the body:
every run of `annotateResults results body` under the calls of `R` is a run under the calls of `R`
at arguments with their layouts, when `body` passes `layoutChecked` and `CallsLayoutTyped` and the
calls of `R` of the functions that `results` names return values with the tags of their
constructors (`ResultTags`): the run of the annotation is a run of `body`
(`exec_of_annotateResults`), restricted (`exec_bodyLayouts`), then annotated again
(`exec_annotateResults`). -/
theorem exec_bodyLayouts_annotateResults {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    {results : List (Name × CtorInfo)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    (hresults : ResultTags R results)
    {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State}
    {body : Code .impure} {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hnames : (params.map (·.fvarId.name)).Nodup)
    (hargs : ArgsLayouts layouts types params values state)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter state) = some bound)
    (hcheck : layoutChecked layouts types body = true)
    (hlets : LetsHold (CallsLayoutTyped types decls) body)
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound
      (Ownership.annotateResults results body) res) :
    Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
        fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) .empty bound
      (Ownership.annotateResults results body)
      (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  exec_annotateResults
    (rt := Source.withCall (Source.withCall (ghostRC (model primitives)) R)
      fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s)
    (fun state x value => Source.Model.read_write_same state x value)
    (fun state x value other => Runtime.Value.readTag?_congr (caseTag?_write state x value other) _)
    (fun f info hf vs s s' r hr => hresults f info hf vs s s' r hr.1)
    (exec_bodyLayouts hprims hkeeps hlocals hcall hnames hargs hbind hcheck hlets
      (exec_of_annotateResults hexec .empty body (annotateResultsJoins_empty results) rfl))

/-- **The layout premises at the annotation.** For every program `P` with distinct names whose
primitive calls are of functions outside it, whose bodies `layoutChecked` accepts and whose calls
pass `CallsLayoutTyped`, under primitives that keep the locals and the layouts and whose calls keep
the layouts, and for calls `R` closed over the annotation of `P` with `resultCtors`: every `cases`
of a body of `P` fits its value after a binding at arguments with their layouts
(`CasesFit.ofLayouts`), and every run of an annotated body of `P` at arguments with their layouts is
one under the calls of `R` at arguments with theirs (`exec_bodyLayouts_annotateResults`). The closed
calls of the annotation are closed calls of `P` (`closedCall_of_annotateResults`), which keep the
layouts (`closedCall_layoutsKept`), and those of the functions of `P` return values with the tags
of the constructors that `resultCtors` finds (`resultTags_closedCall_model`). -/
theorem layoutRuns_annotateResultCtors {primitives : Primitives}
    (plain : primitives.smallTags = false) {P : List (Decl .impure)}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hnodup : (P.map (·.name)).Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    (hnames : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hkeeps : primitives.KeepsLocals) (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hlayout : ∀ d ∈ P, ∀ body, d.value = .code body → layoutChecked layouts types body = true)
    (hcallsTyped : ∀ d ∈ P, ∀ body, d.value = .code body →
      LetsHold (CallsLayoutTyped types P) body)
    (R : Source.CallRel (ghostRC (model primitives)))
    (hsub : ∀ function values state state' result, R function values state state' result →
      Source.closedCall (rt := ghostRC (model primitives))
        (P.map (annotateResultsDecl (resultCtors P))) primitives.call
        Source.Model.enter Source.Model.leave function values state state' result) :
    (∀ d ∈ P, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CallLayouts layouts types P d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue (fun _ _ _ => True)
        bound body) ∧
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ values state bound result final,
      CallLayouts layouts types P d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound
        (Ownership.annotateResults (resultCtors P) body) (.returned result final) →
      Exec (Source.withCall (ghostRC (model primitives))
          fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types P f vs s) .empty bound
        (Ownership.annotateResults (resultCtors P) body) (.returned result final) := by
  have herase : ∀ function values state state' result, R function values state state' result →
      Source.closedCall (rt := ghostRC (model primitives)) P primitives.call
        Source.Model.enter Source.Model.leave function values state state' result :=
    fun _ _ _ _ _ h => closedCall_of_annotateResults (hsub _ _ _ _ _ h)
  have hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals :=
    fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)
  have hkept : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s' :=
    fun _ _ _ _ _ h => closedCall_layoutsKept hlayouts hcallKept hlayout (herase _ _ _ _ _ h)
  exact ⟨fun d hd body hval _ _ _ _ hlay hbind =>
      CasesFit.ofLayouts hlayouts hkeeps hlocals hkept body (fun _ _ _ _ => trivial)
        (hlayout d hd body hval) _ (LayoutsHold.ofArgsLayouts (hnames d hd) (hlay d hd rfl) hbind),
    fun d hd body hval _ _ _ _ _ hlay hbind hexec =>
      exec_bodyLayouts_annotateResults hlayouts hkeeps hlocals hkept
        (fun f info hf vs s s' r h =>
          resultTags_closedCall_model plain (resultTags_outside houtside)
            (resultCtors_bodies hnodup) f info hf vs s s' r (herase _ _ _ _ _ h))
        (hnames d hd) (hlay d hd rfl) hbind (hlayout d hd body hval) (hcallsTyped d hd body hval)
        hexec⟩

/-- **The typed ownership contract with no `cases` premise, at the annotation.** For every program
`P` with distinct names whose primitive calls are of functions outside it, and its annotation `P'`
with `resultCtors`: when the premises of `OwningCall.closedFields` other than the one on the
`cases` hold at `P'`, and the layout premises of `OwningCall.closedFieldsLayouts` hold at `P`
(`layoutChecked` and `CallsLayoutTyped` of its bodies, primitives that keep the layouts), every
closed call of `P` from a caller state of `FieldsObjects`, `CtorsAt` and `CallLayouts` at `P` meets
the ownership contract against the counted calls closed over `P'` and returns values of the kinds
of its function at `P'`. The closed calls of `P'` are closed calls of `P`
(`closedCall_of_annotateResults`), so they keep the layouts; the `cases` of the annotated bodies
fit (`casesFit_annotateResultCtorsAt` from `CasesFit.ofLayouts` at the bodies of `P`); the runs of
the annotated bodies are runs at arguments with their layouts
(`exec_bodyLayouts_annotateResults`).
`OwningCall.closedFieldsAt_annotateResultCtors` at the condition `CallLayouts`,
with `layoutRuns_annotateResultCtors`. -/
theorem OwningCall.closedFieldsLayouts_annotateResultCtors {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (plain : primitives.smallTags = false)
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P.decls, d.name ≠ f)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P'.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P', witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P', witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P'.decls function values → pre function values)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hlayout : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      layoutChecked layouts types body = true)
    (hcallsTyped : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (CallsLayoutTyped types P.decls) body)
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P'.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  have hruns := layoutRuns_annotateResultCtors (primitives := primitives) plain (P := P.decls)
    hnodup houtside
    (fun d hd => hnames (annotateResultsDecl (resultCtors P.decls) d) (List.mem_map.2 ⟨d, hd, rfl⟩))
    hkeeps hlayouts hcallKept hlayout hcallsTyped
  exact OwningCall.closedFieldsAt_annotateResultCtors
      (inv := fun function values state =>
        FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
          CallLayouts layouts types P.decls function values state)
      (cond := fun f vs s => CallLayouts layouts types P.decls f vs s)
      (jumps := fun _ _ _ => True)
      plain rfl hnodup houtside hcheck hnames hshape htakes hlets hcalls hclass hprim hprimQ howned
      hborrowed hkeeps hprims hfields hcall hpre hchecked (fun _ _ _ h => h)
      (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) (fun R hsub => (hruns R hsub).1)
      (fun R hsub => (hruns R hsub).2) function values hpre₀ htyped

/-- **The typed ownership contract at the source model, with the `cases` fit from the layouts.**
`OwningCall.closedFieldsModelAt` at the call condition `FieldsObjects`, `CtorsAt` of the values at
the constructors `ctors` assumes and `CallLayouts` of the values at `layouts` and `types`, with no
premise on the `cases` of the body runs, for every program `P` with distinct names none of which is
a modeled extern, whose witness imports only functions with a class, whose bodies `layoutChecked`
accepts and whose calls pass `CallsLayoutTyped`, and whose annotation `P'` with `resultCtors` the
checker accepts with classes that `ModelClass` admits: the primitive transitions of the source
model keep the layouts (`prims_keepsLayouts`), so do its extern calls (`LayoutsKept.prim`), and
`layoutRuns_annotateResultCtors` gives the fit of every `cases` and the run restriction. For every
program. -/
theorem OwningCall.closedFieldsLayoutsModel {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hlayout : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      layoutChecked layouts types body = true)
    (hcallsTyped : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (CallsLayoutTyped types P.decls) body)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  have hruns := layoutRuns_annotateResultCtors (primitives := Source.Model.prims) rfl (P := P.decls)
    hnodup
    (fun _ _ _ _ _ hcall d hd hname => by
      subst hname
      exact Source.Model.Prim.not_of_not_mem (hprims d hd) hcall)
    (fun d hd => hnames (annotateResultsDecl (resultCtors P.decls) d) (List.mem_map.2 ⟨d, hd, rfl⟩))
    prims_keepsLocals prims_keepsLayouts (fun _ _ _ _ _ h => LayoutsKept.prim h) hlayout
    hcallsTyped
  exact OwningCall.closedFieldsModelAt
      (inv := fun function values state =>
        FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
          CallLayouts layouts types P.decls function values state)
      (cond := fun f vs s => CallLayouts layouts types P.decls f vs s)
      (jumps := fun _ _ _ => True)
      rfl hnodup hprims hcheck hnames hshape htakes hlets hcalls hclass himports howned hborrowed
      hchecked (fun _ _ _ h => h) (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩)
      (fun R hsub => (hruns R hsub).1) (fun R hsub => (hruns R hsub).2) function hfunction values
      htyped

/-- **The per-program checks of the typed contract at the source model**, as one `Bool`, at the
annotation `P'` of `P` with `resultCtors`: the names of `P` are distinct and none is a modeled
extern, the witness imports only functions with a class, the checker accepts `P'` with the
constructors `ctors` assumed and checked at the calls, and every declaration of `P'` has
parameters with distinct names and no class, pending variables that take a token at its
parameters, and a body that `finalShape` accepts and whose calls `checkedCalls` accepts at the
join tables of the whole annotation (`programJoinParams`, `programJoinVars`). -/
def typedModelCheck (P : Source.Program) (W : Witness)
    (ctors : List (Name × List (Option CtorInfo))) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass)
    (pending : Decl .impure → List FVarId) : Bool :=
  let P' := P.annotateResults (resultCtors P.decls)
  let kinds := callKinds { program := P', witness := W, entries := [] } calls scalar tagged
  decide P.names.Nodup && P.decls.all (fun d => decide (d.name ∉ Source.primNames)) &&
    W.imports.all (fun entry => (calls entry.1).isSome) && Ownership.check P' W ctors ctors &&
    P'.decls.all fun d =>
      decide (d.params.toList.map (·.fvarId.name)).Nodup && (calls d.name).isNone &&
        (pending d).all (takesTokenAt (paramState d.params.toList)) &&
        match d.value with
        | .code body =>
            finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged
                lets calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d)
                [] body &&
              checkedCalls (programJoinParams kinds P'.decls) (programJoinVars kinds P'.decls)
                P'.decls kinds (kinds d.name)
                (d.params.toList.map fun param => (param.fvarId, param.type)) body
        | .extern _ => true

/-- **The per-program checks of the typed contract are sound.** For every program `P` and its
annotation `P'` with `resultCtors` that `typedModelCheck` accepts: the per-program premises of
`OwningCall.closedFieldsModel` and `OwningCall.closedFieldsLayoutsModel` hold, with the join
tables of `checkedCalls` those of the whole annotation. For every program. -/
theorem typedModelCheck_sound {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (h : typedModelCheck P W ctors scalar tagged lets calls pending = true) :
    P.names.Nodup ∧ (∀ d ∈ P.decls, d.name ∉ Source.primNames) ∧
      (∀ entry ∈ W.imports, calls entry.1 ≠ none) ∧ Ownership.check P' W ctors ctors = true ∧
      ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup ∧ calls d.name = none ∧
        (∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true) ∧
        ∀ body, d.value = .code body →
          finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
            calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
            true ∧
          checkedCalls
            (programJoinParams
              (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
              P'.decls)
            (programJoinVars
              (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
              P'.decls) P'.decls
            (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
            (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
            (d.params.toList.map fun param => (param.fvarId, param.type)) body = true := by
  subst hannotate
  simp only [typedModelCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hnodup, hprims⟩, himports⟩, hcheck⟩, hdecls⟩ := h
  refine ⟨hnodup, hprims, fun entry hentry => Option.isSome_iff_ne_none.1 (himports entry hentry),
    hcheck, fun d hd => ?_⟩
  obtain ⟨⟨⟨hnames, hcalls⟩, htakes⟩, hbody⟩ := hdecls d hd
  refine ⟨hnames, Option.isNone_iff_eq_none.1 hcalls, htakes, fun body hval => ?_⟩
  rw [hval] at hbody
  simpa only [Bool.and_eq_true] using hbody

/-- `bodiesAll p decls`: every body of the declarations `decls` passes the check `p` of a code;
an extern passes. -/
def bodiesAll (p : Code .impure → Bool) (decls : List (Decl .impure)) : Bool :=
  decls.all fun d => match d.value with
    | .code body => p body
    | .extern _ => true

/-- **`bodiesAll` is sound**: every body of the declarations that `bodiesAll p` accepts passes
`p`, for every check `p`. -/
theorem bodiesAll_sound {p : Code .impure → Bool} {decls : List (Decl .impure)}
    (h : bodiesAll p decls = true) : ∀ d ∈ decls, ∀ body, d.value = .code body → p body = true := by
  intro d hd body hval
  have := List.all_eq_true.1 h d hd
  rwa [hval] at this

/-- **The typed ownership contract at the source model from the per-program checks.**
`OwningCall.closedFieldsLayoutsModel` with its per-program premises from one `Bool`
(`typedModelCheck_sound`, `bodiesAll_sound`): for every program `P` whose annotation `P'` with
`resultCtors` passes `typedModelCheck`, whose bodies pass `layoutChecked` and whose calls pass
`CallsLayoutTyped`, at `let`s and classes that the source model admits, every closed call of a
declaration of `P` from a caller state of `FieldsObjects` at values that are cells of the
constructors `ctors` assumes and have the layouts of `layouts` and `types` meets the ownership
contract against the counted calls closed over `P'`, and returns values of the kinds of its
function. For every program. -/
theorem OwningCall.closedFieldsLayoutsModelChecked {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (hchecks : typedModelCheck P W ctors scalar tagged lets calls pending = true)
    (hlayouts : bodiesAll (layoutChecked layouts types) P.decls = true)
    (hcallsTyped : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (CallsLayoutTyped types P.decls) body)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  obtain ⟨hnodup, hprims, himports, hcheck, hdecls⟩ := typedModelCheck_sound hannotate hchecks
  exact OwningCall.closedFieldsLayoutsModel hannotate hnodup hprims hcheck
    (fun d hd => (hdecls d hd).1) (fun d hd body hval => ((hdecls d hd).2.2.2 body hval).1)
    (fun d hd => (hdecls d hd).2.2.1) hlets (fun d hd => (hdecls d hd).2.1) hclass himports howned
    hborrowed (fun d hd body hval => ⟨_, _, ((hdecls d hd).2.2.2 body hval).2⟩)
    (bodiesAll_sound hlayouts) hcallsTyped function hfunction values htyped

/-- **The typed ownership contract at the source model from the per-program checks, with the
premise on the `cases`.** `OwningCall.closedFieldsModel` with its per-program premises from one
`Bool` (`typedModelCheck_sound`): for every program `P` whose annotation `P'` with `resultCtors`
passes `typedModelCheck`, at `let`s and classes that the source model admits and with the `cases`
of the body runs of `P` fitting their values, every closed call of a declaration of `P` from a
caller state of `FieldsObjects` at values that are cells of the constructors `ctors` assumes meets
the ownership contract against the counted calls closed over `P'`, and returns values of the kinds
of its function. For every program. -/
theorem OwningCall.closedFieldsModelChecked {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (hchecks : typedModelCheck P W ctors scalar tagged lets calls pending = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hcases : ∀ R : Source.CallRel (ghostRC (model Source.Model.prims)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model Source.Model.prims)) P'.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
          state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model Source.Model.prims)) d.params.toList
        values (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model Source.Model.prims)) R) AltValue jumps bound body)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  obtain ⟨hnodup, hprims, himports, hcheck, hdecls⟩ := typedModelCheck_sound hannotate hchecks
  exact OwningCall.closedFieldsModel hannotate hnodup hprims hcheck
    (fun d hd => (hdecls d hd).1) (fun d hd body hval => ((hdecls d hd).2.2.2 body hval).1)
    (fun d hd => (hdecls d hd).2.2.1) hlets (fun d hd => (hdecls d hd).2.1) hclass himports howned
    hborrowed (fun d hd body hval => ⟨_, _, ((hdecls d hd).2.2.2 body hval).2⟩) hcases function
    hfunction values htyped

end CertiLean.Source.Ownership.Invariant
