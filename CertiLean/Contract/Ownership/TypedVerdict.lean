/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Ownership.CasesFitTyped
public import CertiLean.Simulation.Concrete.Jump.ShapedCallsRun

import all Lean.Compiler.LCNF.Basic

/-!
# The typed ownership contract at the source model from one decidable verdict

* `callLayoutTypedCheck`, `callLayoutTypedCheck_sound`: the decidable form of `CallsLayoutTyped`
  at a `let`; `letsAll` of it at every body of a program gives the premise on the calls of
  `OwningCall.closedFieldsLayoutsModelChecked` (`letsAll_sound`, `LetsHold.imp`).
* `paramValues`, `paramValues_decl`: the values at the parameters of the declaration of a name
  that a choice from the borrow flags keeps, so the owned and the borrowed arguments of a call are
  read off the declaration of its function.
* `layoutsModelVerdict`, `OwningCall.closedFieldsLayoutsVerdict`: one `Bool` of a program
  (`typedModelCheck` at its annotation with `resultCtors`, `layoutChecked` and the calls of every
  body), from which every closed call of the program under the source model meets the ownership
  contract with the owned and borrowed arguments of the parameters of its function and returns
  values of the kinds of its function. The other premises are on the `let`s and the classes that
  the source model admits, which hold for every program at the tables without `let` premise and
  without class.
* `typedCasesVerdict`, `OwningCall.closedFieldsTypedVerdict`: the same without layouts, from one
  `Bool` of a program (`typedModelCheck` at its annotation and `typedCasesCheck` of its bodies):
  the `cases` of the bodies fit by the types of their scrutinees
  (`OwningCall.closedFieldsTypedModel`).
* `mixedCasesCheck`, `mixedCasesCheck_sound`, `MixedArgs`, `mixedModelVerdict`,
  `OwningCall.closedFieldsMixedVerdict`: the same from one `Bool` of a program (`typedModelCheck`
  at its annotation and `mixedCasesCheck` of its bodies before and after the annotation), where a
  `cases` fits by the type of its scrutinee or by its layout (`OwningCall.closedFieldsMixedModel`),
  with the layouts of the arguments at the call (`CallLayouts`).
* `ctorTyped`, `typedLet`, `LayoutAt.ofAllocation`, `LayoutsHold.writeCtorTyped`,
  `LayoutsHold.writeTypedLet`: a `let` may bind a variable with a layout type to the result of a
  call of a function with that result type (`letResultTyped`) or to a constructor with the layout
  of the constructor of its tag in that type (`ctorTyped`), and its write keeps `LayoutsHold`.
* `resultsCasesCheck`, `resultsCasesCheck_sound`, `mixedResultsVerdict`,
  `OwningCall.closedFieldsResultsVerdict`: the same as `OwningCall.closedFieldsMixedVerdict` where
  the `let`s pass `typedLet`, when the bodies of functions with a result type return variables of
  that type (`returnTyped`) (`OwningCall.closedFieldsMixedModelLets`, `closedCall_letLayouts`).
  `OwningCall.closedFieldsMixedVerdict` is its corollary at no result type (`typedLet_untyped`,
  `layoutCheckedLets_mono`, `mixedCasesCheck_results`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `callLayoutTypedCheck types decls d`: the decidable form of `CallsLayoutTyped types decls d`:
if `d` is a full application `f args`, the arguments pass `argsLayoutTyped` at the parameters of
every declaration of `decls` named `f`. -/
def callLayoutTypedCheck (types : List (FVarId × Name)) (decls : List (Decl .impure))
    (d : LetDecl .impure) : Bool :=
  match d.value with
  | .fap f args => decls.all fun decl =>
      decl.name != f || argsLayoutTyped types types decl.params.toList args.toList
  | _ => true

/-- **`callLayoutTypedCheck` is sound**: a `let` that it accepts passes `CallsLayoutTyped`. -/
theorem callLayoutTypedCheck_sound {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    {d : LetDecl .impure} (h : callLayoutTypedCheck types decls d = true) :
    CallsLayoutTyped types decls d := by
  intro f args hval decl hdecl hname
  simp only [callLayoutTypedCheck, hval, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq] at h
  exact (h decl hdecl).resolve_left fun hne => hne hname

/-- `paramValues pick decls function values`: the values of `values` that `pick` keeps from the
borrow flags of the parameters of the first declaration of `decls` named `function`, and none
when `decls` has no declaration of that name. -/
def paramValues (pick : Bool × Runtime.Value → Option Runtime.Value) (decls : List (Decl .impure))
    (function : Name) (values : List Runtime.Value) : List Runtime.Value :=
  match decls.find? (·.name == function) with
  | some d => ((d.params.toList.map (·.borrow)).zip values).filterMap pick
  | none => []

/-- At declarations with distinct names, `paramValues` at the name of a declaration reads its
parameters. -/
theorem paramValues_decl {pick : Bool × Runtime.Value → Option Runtime.Value}
    {decls : List (Decl .impure)} (hnodup : (decls.map (·.name)).Nodup) {d : Decl .impure}
    (hd : d ∈ decls) (values : List Runtime.Value) :
    paramValues pick decls d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap pick := by
  simp only [paramValues, Readback.find?_name_of_mem hnodup hd]

/-- `layoutsModelVerdict P W ctors scalar tagged lets calls pending layouts types`: the one `Bool`
of the typed contract at the source model with the layouts of the arguments: `typedModelCheck`,
every body of `P` passes `layoutChecked layouts types`, and every `let` of every body of `P`
passes `callLayoutTypedCheck types P.decls`. -/
def layoutsModelVerdict (P : Source.Program) (W : Witness)
    (ctors : List (Name × List (Option CtorInfo))) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass)
    (pending : Decl .impure → List FVarId) (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : Bool :=
  typedModelCheck P W ctors scalar tagged lets calls pending &&
    bodiesAll (layoutChecked layouts types) P.decls &&
    bodiesAll (letsAll (callLayoutTypedCheck types P.decls)) P.decls

/-- **The typed ownership contract at the source model from one verdict.** For every program `P`
that `layoutsModelVerdict` accepts, with `P'` its annotation with `resultCtors`, at `let`s and
classes that the source model admits: every closed call of a declaration of `P` from a caller
state of `FieldsObjects` at values that are cells of the constructors `ctors` assumes and have
the layouts of `layouts` and `types` meets the ownership contract against the counted calls closed
over `P'`, with the owned and the borrowed arguments of the parameters of its function
(`paramValues`), and returns values of the kinds of its function.
`OwningCall.closedFieldsLayoutsModelChecked`, with the calls from `callLayoutTypedCheck_sound`
and the borrow flags from `paramValues_decl`. For every program. -/
theorem OwningCall.closedFieldsLayoutsVerdict {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (hverdict : layoutsModelVerdict P W ctors scalar tagged lets calls pending layouts types = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) P'.decls function
          values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) P'.decls function
          values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  simp only [layoutsModelVerdict, Bool.and_eq_true] at hverdict
  obtain ⟨⟨hchecks, hlayouts⟩, hcalls⟩ := hverdict
  have hnodup : (P'.decls.map (·.name)).Nodup := by
    subst hannotate
    show ((P.decls.map (annotateResultsDecl (resultCtors P.decls))).map (·.name)).Nodup
    rw [List.map_map]
    exact (typedModelCheck_sound rfl hchecks).1
  exact OwningCall.closedFieldsLayoutsModelChecked hannotate hchecks hlayouts
    (fun d hd body hval => LetsHold.imp (fun _ => callLayoutTypedCheck_sound) body
      (letsAll_sound body (bodiesAll_sound hcalls d hd body hval)))
    hlets hclass (fun d hd values => paramValues_decl hnodup hd values)
    (fun d hd values => paramValues_decl hnodup hd values) function hfunction values htyped

/-- `typedCasesVerdict P W ctors scalar tagged lets calls pending`: the one `Bool` of the typed
contract at the source model with the `cases` on typed scalar variables: `typedModelCheck` and
`typedCasesCheck`. -/
def typedCasesVerdict (P : Source.Program) (W : Witness)
    (ctors : List (Name × List (Option CtorInfo))) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass)
    (pending : Decl .impure → List FVarId) : Bool :=
  typedModelCheck P W ctors scalar tagged lets calls pending &&
    typedCasesCheck P W scalar tagged calls

/-- **The typed ownership contract at the source model from one verdict, without layouts.** For
every program `P` that `typedCasesVerdict` accepts, with `P'` its annotation with `resultCtors`, at
`let`s and classes that the source model admits: every closed call of a declaration of `P` from a
caller state of `FieldsObjects` at values that are cells of the constructors `ctors` assumes and
fit the parameters of the declarations of `P'` (`ArgsFit`) meets the ownership contract against the
counted calls closed over `P'`, with the owned and the borrowed arguments of the parameters of its
function (`paramValues`), and returns values of the kinds of its function.
`OwningCall.closedFieldsTypedModel`, with its premises from `typedModelCheck_sound` and
`typedCasesCheck_sound` and the borrow flags from `paramValues_decl`. For every program. -/
theorem OwningCall.closedFieldsTypedVerdict {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (hverdict : typedCasesVerdict P W ctors scalar tagged lets calls pending = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P'.decls function values) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) P'.decls function
          values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) P'.decls function
          values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P'.decls function values →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  simp only [typedCasesVerdict, Bool.and_eq_true] at hverdict
  obtain ⟨hchecks, hcases⟩ := hverdict
  obtain ⟨hnodup, hprims, himports, hcheck, hdecls⟩ := typedModelCheck_sound hannotate hchecks
  have hnodup' : (P'.decls.map (·.name)).Nodup := by
    subst hannotate
    show ((P.decls.map (annotateResultsDecl (resultCtors P.decls))).map (·.name)).Nodup
    rw [List.map_map]
    exact hnodup
  exact OwningCall.closedFieldsTypedModel hannotate hnodup hprims hcheck
    (fun d hd => (hdecls d hd).1) (fun d hd body hval => ((hdecls d hd).2.2.2 body hval).1)
    (fun d hd => (hdecls d hd).2.2.1) hlets (fun d hd => (hdecls d hd).2.1) hclass himports
    (fun d hd values => paramValues_decl hnodup' hd values)
    (fun d hd values => paramValues_decl hnodup' hd values)
    (fun d hd body hval => ⟨_, _, ((hdecls d hd).2.2.2 body hval).2⟩)
    (typedCasesCheck_sound hannotate hcases) function hfunction values htyped

/-- `mixedCasesCheck P W scalar tagged calls layouts types`: every body of `P` passes
`checkedCalls`, `typedCasesWith` at `casesLayout layouts types` and `layoutCheckedWith` at the
condition true, at the join tables of `P`, and every body of the annotation of `P` with
`resultCtors` passes `typedCasesWith` and `layoutCheckedWith` at the join tables of the
annotation and `callLayoutTypedCheck types` at every `let`; an extern passes. -/
def mixedCasesCheck (P : Source.Program) (W : Witness) (scalar tagged : Name → Bool)
    (calls : Name → Option CallClass) (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : Bool :=
  let P' := P.annotateResults (resultCtors P.decls)
  let kinds := callKinds { program := P', witness := W, entries := [] } calls scalar tagged
  (P.decls.all fun d => match d.value with
    | .code body =>
        checkedCalls (programJoinParams kinds P.decls) (programJoinVars kinds P.decls) P'.decls
            kinds (kinds d.name) (d.params.toList.map fun param => (param.fvarId, param.type))
            body &&
          typedCasesWith (casesLayout layouts types) kinds (programJoinVars kinds P.decls)
            (d.params.toList.map fun param => (param.fvarId, param.type)) body &&
          layoutCheckedWith (fun _ _ => true) types body
    | .extern _ => true) &&
  P'.decls.all fun d => match d.value with
    | .code body =>
        typedCasesWith (casesLayout layouts types) kinds (programJoinVars kinds P'.decls)
            (d.params.toList.map fun param => (param.fvarId, param.type)) body &&
          layoutCheckedWith (fun _ _ => true) types body &&
          letsAll (callLayoutTypedCheck types P'.decls) body
    | .extern _ => true

/-- **`mixedCasesCheck` is sound**: for every program `P` that it accepts, with `P'` its
annotation with `resultCtors`, the premise `hcases` of `OwningCall.closedFieldsMixedModel` holds
with the join tables of `P`, and every body of `P'` passes `typedCasesWith` and
`layoutCheckedWith` at the join tables of `P'` and `CallsLayoutTyped` at every `let`. For every
program. -/
theorem mixedCasesCheck_sound {P P' : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (h : mixedCasesCheck P W scalar tagged calls layouts types = true) :
    (∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedWith (fun _ _ => true) types body = true) ∧
    ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (programJoinVars
          (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
          P'.decls)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedWith (fun _ _ => true) types body = true ∧
      LetsHold (CallsLayoutTyped types P'.decls) body := by
  subst hannotate
  simp only [mixedCasesCheck, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun d hd body hval => ?_, fun d hd body hval => ?_⟩
  · have hbody := h.1 d hd
    simp only [hval, Bool.and_eq_true] at hbody
    exact ⟨_, _, hbody.1.1, hbody.1.2, hbody.2⟩
  · have hbody := h.2 d hd
    simp only [hval, Bool.and_eq_true] at hbody
    exact ⟨hbody.1.1, hbody.1.2, LetsHold.imp (fun _ => callLayoutTypedCheck_sound) body
      (letsAll_sound body hbody.2)⟩

/-- `MixedArgs ctors layouts types decls function values state`: the call condition of the typed
contract with the `cases` that fit by the types or by the layouts: the caller state `state` has
`FieldsObjects`, and the values are cells of the constructors that `ctors` assumes for `function`,
fit the parameters of the declarations of `decls` named `function` (`ArgsFit`) and have the
layouts of `layouts` and `types` there (`CallLayouts`). -/
abbrev MixedArgs (ctors : List (Name × List (Option CtorInfo)))
    (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (decls : List (Decl .impure)) (function : Name) (values : List Runtime.Value)
    (state : Runtime.State) : Prop :=
  FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
    ArgsFit decls function values ∧ CallLayouts layouts types decls function values state

/-- `mixedModelVerdict P W ctors scalar tagged lets calls pending layouts types`: the one `Bool` of
the typed contract at the source model with the `cases` that fit by the types of their
scrutinees or by the layouts of `layouts` and `types`: `typedModelCheck` and `mixedCasesCheck`. -/
def mixedModelVerdict (P : Source.Program) (W : Witness)
    (ctors : List (Name × List (Option CtorInfo))) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass)
    (pending : Decl .impure → List FVarId) (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : Bool :=
  typedModelCheck P W ctors scalar tagged lets calls pending &&
    mixedCasesCheck P W scalar tagged calls layouts types

/-- `ctorTyped layouts types d`: every variable of `types` with the name of the variable of the
`let` `d` has a type whose constructor of the tag of the constructor `info` that `d` applies, with
one argument per field, has the layout of `info` (`sameLayout`). -/
def ctorTyped (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (d : LetDecl .impure) : Bool :=
  types.all fun entry => entry.1.name != d.fvarId.name || match d.value with
    | .ctor info args => args.size == info.size &&
        (layouts entry.2 info.cidx).any fun info' => sameLayout info' info
    | _ => false

/-- `typedLet layouts results types d`: the `let` `d` binds the variables of `types` with its
name to the result of a call of a function of their result type (`letResultTyped`) or to a
constructor of their layout (`ctorTyped`). -/
def typedLet (layouts : Name → Nat → Option CtorInfo) (results : Name → Option Name)
    (types : List (FVarId × Name)) (d : LetDecl .impure) : Bool :=
  letResultTyped results types d || ctorTyped layouts types d

/-- **The value of a constructor allocation has the layout of its constructor**: with as many
fields as the constructor `info`, `ConstructorAllocation` gives a value with the layout of every
type whose constructor of the tag of `info` has the layout of `info` (`sameLayout`): a boxed
scalar of that tag for a constructor without fields, the new cell (`CtorAt`) for every other one
(`AltValue.ofConstructorAllocation`). For every constructor and every state. -/
theorem LayoutAt.ofAllocation {layouts : Name → Nat → Option CtorInfo} {typeName : Name}
    {info info' : CtorInfo} {fields : List Runtime.Value} {state state' : Runtime.State}
    {result : Runtime.Value} (hsize : fields.length = info.size)
    (h : ConstructorAllocation info fields state state' result)
    (hinfo : layouts typeName info.cidx = some info') (hsame : sameLayout info' info = true) :
    LayoutAt layouts typeName state' result := by
  have href : info'.isRef = info.isRef := by
    simp only [Invariant.sameLayout, Bool.and_eq_true, beq_iff_eq] at hsame
    simp only [CtorInfo.isRef, hsame.1.1.2, hsame.1.2, hsame.2]
  cases hscalar : info.isScalar with
  | true =>
      obtain ⟨-, rfl⟩ := (ConstructorAllocation.scalar_iff hscalar).1 h
      have hnotref : info.isRef = false := by simpa [CtorInfo.isScalar] using hscalar
      refine ⟨fun _ he => (by cases he), fun tag htag => ?_⟩
      simp only [Value.caseTag?, Option.some.injEq] at htag
      subst htag
      refine ⟨info', hinfo, ?_⟩
      simp only [href, hnotref, Bool.false_eq_true, ite_false]
      exact fun _ he => by cases he
  | false =>
      have hisref : info.isRef = true := by simpa [CtorInfo.isScalar] using hscalar
      have hvalue := AltValue.ofConstructorAllocation hsize h (.return default) rfl
      simp only [AltValue, hisref, ite_true] at hvalue
      obtain ⟨address, rfl, hlt, hobject⟩ := hvalue
      refine ⟨fun _ he => (by cases he; exact hlt), fun tag htag => ?_⟩
      simp only [Value.caseTag?, Option.map_eq_some_iff] at htag
      obtain ⟨object, hlookup, rfl⟩ := htag
      rw [(hobject object hlookup).1]
      refine ⟨info', hinfo, ?_⟩
      simp only [href, hisref, ite_true]
      exact CtorAt.sameLayout hsame ⟨address, rfl, hlt, hobject⟩

/-- The write of a `let` that `ctorTyped` accepts keeps `LayoutsHold`: a variable of `types` with
the name of the written variable reads the value of a constructor allocation with the layout of
its type (`LayoutAt.ofAllocation`); every other variable reads as before
(`LayoutsHold.writeTyped`). For every `let`. -/
theorem LayoutsHold.writeCtorTyped {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {d : LetDecl .impure} {s s' : Runtime.State}
    {v : Runtime.Value} (hd : ctorTyped layouts types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : LayoutsHold layouts types s') : LayoutsHold layouts types (s'.write d.fvarId v) := by
  refine LayoutsHold.writeTyped (fun y typeName hmem hy => ?_) h
  have hentry := List.all_eq_true.mp hd _ hmem
  simp only [hy, bne_self_eq_false, Bool.false_or] at hentry
  generalize hval : d.value = val at hv hentry
  cases val
  case ctor info args =>
    obtain ⟨hsize, hany⟩ := Bool.and_eq_true_iff.mp hentry
    obtain ⟨info', hinfo, hsame⟩ := (Option.any_eq_true _ _).mp hany
    obtain ⟨_, hargs, halloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).1 hv
    exact LayoutAt.ofAllocation
      ((Array.length_toList ▸ hargs.length_eq).trans (beq_iff_eq.mp hsize)) halloc hinfo hsame
  all_goals simp at hentry

/-- The write of a `let` that `typedLet` accepts and whose calls pass `CallsLayoutTyped` keeps
`LayoutsHold` at calls of `CallResultLayouts`: `LayoutsHold.writeCallResult` for a typed call
result, `LayoutsHold.writeCtorTyped` for a typed constructor. This is `hwrite` of
`exec_layoutsRestrictLets` and `closedCall_letLayouts` at `typedLet layouts results types`. For
every `let`. -/
theorem LayoutsHold.writeTypedLet {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {results : Name → Option Name} {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hres : CallResultLayouts layouts types decls results R) (d : LetDecl .impure)
    {s s' : Runtime.State} {v : Runtime.Value}
    (hd : typedLet layouts results types d = true) (hcalls : CallsLayoutTyped types decls d)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (hpre : LayoutsHold layouts types s) (h : LayoutsHold layouts types s') :
    LayoutsHold layouts types (s'.write d.fvarId v) :=
  ((Bool.or_eq_true _ _).mp hd).elim
    (fun hr => LayoutsHold.writeCallResult hres d hr hcalls hv hpre h)
    fun hc => LayoutsHold.writeCtorTyped hc hv h

/-- `resultsCasesCheck P W scalar tagged calls layouts types results`: the checks of
`mixedCasesCheck` where a `let` may bind a variable of `types` to the result of a full
application of a function `f` of the result type `results f` or to a constructor of the layout of
its type (`layoutCheckedLets` at `typedLet layouts results types` in place of
`layoutCheckedWith`), every body of the annotation of
`P` of a function with a result type returns variables of `types` of that type (`returnTyped`),
and no name of `Source.primNames` has a result type. -/
def resultsCasesCheck (P : Source.Program) (W : Witness) (scalar tagged : Name → Bool)
    (calls : Name → Option CallClass) (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) (results : Name → Option Name) : Bool :=
  let P' := P.annotateResults (resultCtors P.decls)
  let kinds := callKinds { program := P', witness := W, entries := [] } calls scalar tagged
  (P.decls.all fun d => match d.value with
    | .code body =>
        checkedCalls (programJoinParams kinds P.decls) (programJoinVars kinds P.decls) P'.decls
            kinds (kinds d.name) (d.params.toList.map fun param => (param.fvarId, param.type))
            body &&
          typedCasesWith (casesLayout layouts types) kinds (programJoinVars kinds P.decls)
            (d.params.toList.map fun param => (param.fvarId, param.type)) body &&
          layoutCheckedLets (fun _ _ => true) (typedLet layouts results types) types body
    | .extern _ => true) &&
  (P'.decls.all fun d => match d.value with
    | .code body =>
        typedCasesWith (casesLayout layouts types) kinds (programJoinVars kinds P'.decls)
            (d.params.toList.map fun param => (param.fvarId, param.type)) body &&
          layoutCheckedLets (fun _ _ => true) (typedLet layouts results types) types body &&
          letsAll (callLayoutTypedCheck types P'.decls) body &&
          (results d.name).all fun typeName => returnTyped types typeName body
    | .extern _ => true) &&
  Source.primNames.all fun name => (results name).isNone

/-- **`resultsCasesCheck` is sound**: for every program `P` that it accepts, with `P'` its
annotation with `resultCtors`, the premise `hcases` of `OwningCall.closedFieldsMixedModelLets`
holds at `typedLet layouts results types` with the join tables of `P`; every body of `P'` passes
`typedCasesWith` and `layoutCheckedLets` at the join tables of `P'`, `CallsLayoutTyped` at every
`let` and `returnTyped` at the result type of its function; and the primitive calls of the
source model meet `ResultLayouts` (`Source.Model.Prim.eq_none`). For every program. -/
theorem resultsCasesCheck_sound {P P' : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {results : Name → Option Name}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (h : resultsCasesCheck P W scalar tagged calls layouts types results = true) :
    (∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedLets (fun _ _ => true) (typedLet layouts results types) types body = true) ∧
    (∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (programJoinVars
          (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
          P'.decls)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedLets (fun _ _ => true) (typedLet layouts results types) types body = true ∧
      LetsHold (CallsLayoutTyped types P'.decls) body ∧
      ∀ typeName, results d.name = some typeName → returnTyped types typeName body = true) ∧
    ResultLayouts (primitives := Source.Model.prims) layouts results Source.Model.prims.call := by
  subst hannotate
  simp only [resultsCasesCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hP, hP'⟩, hprim⟩ := h
  refine ⟨fun d hd body hval => ?_, fun d hd body hval => ?_, fun _ _ _ _ _ hcall _ hres => ?_⟩
  · have hbody := hP d hd
    simp only [hval, Bool.and_eq_true] at hbody
    exact ⟨_, _, hbody.1.1, hbody.1.2, hbody.2⟩
  · have hbody := hP' d hd
    simp only [hval, Bool.and_eq_true] at hbody
    refine ⟨hbody.1.1.1, hbody.1.1.2, LetsHold.imp (fun _ => callLayoutTypedCheck_sound) body
      (letsAll_sound body hbody.1.2), fun typeName htype => ?_⟩
    simpa only [htype, Option.all_some] using hbody.2
  · have hnone := Source.Model.Prim.eq_none (List.all_eq_true.2 hprim) hcall
    simp only [hnone, reduceCtorEq] at hres

/-- `mixedResultsVerdict P W ctors scalar tagged lets calls pending layouts types results`: the
one `Bool` of the typed contract at the source model where the `let`s may bind variables of
`types` to the results of calls of functions with a result type in `results`, whose bodies
return them, or to constructors of their layouts: `typedModelCheck` and `resultsCasesCheck`. -/
def mixedResultsVerdict (P : Source.Program) (W : Witness)
    (ctors : List (Name × List (Option CtorInfo))) (scalar tagged : Name → Bool)
    (lets : LetValue .impure → Bool) (calls : Name → Option CallClass)
    (pending : Decl .impure → List FVarId) (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) (results : Name → Option Name) : Bool :=
  typedModelCheck P W ctors scalar tagged lets calls pending &&
    resultsCasesCheck P W scalar tagged calls layouts types results

/-- **The typed ownership contract at the source model from one verdict, with the `cases` on the
results of calls and on constructors.** `OwningCall.closedFieldsMixedVerdict` for every program
`P` that `mixedResultsVerdict` accepts: a `cases` may also fit by the layout of a variable that a
`let` binds to the result of a call of a function with a result type (`letResultTyped`), since
the closed calls over the annotation `P'` at arguments with their layouts return values with the
layout of that type (`closedCall_letLayouts`), or to a constructor of its layout (`ctorTyped`);
both through `LayoutsHold.writeTypedLet`.
`OwningCall.closedFieldsMixedModelLets` at `typedLet layouts results types`, with its premises from
`typedModelCheck_sound` and `resultsCasesCheck_sound`. For every program. -/
theorem OwningCall.closedFieldsResultsVerdict {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {results : Name → Option Name}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (hverdict :
      mixedResultsVerdict P W ctors scalar tagged lets calls pending layouts types results = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          MixedArgs ctors layouts types P'.decls function values state ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) P'.decls function
          values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) P'.decls function
          values) ∧
    ∀ state state' result, MixedArgs ctors layouts types P'.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  simp only [mixedResultsVerdict, Bool.and_eq_true] at hverdict
  have ⟨hnodup, hprims, himports, hcheck, hdecls⟩ := typedModelCheck_sound hannotate hverdict.1
  have ⟨hcases, hbodies, hprimres⟩ := resultsCasesCheck_sound hannotate hverdict.2
  have hnodup' : (P'.decls.map (·.name)).Nodup := by
    subst hannotate
    show ((P.decls.map (annotateResultsDecl (resultCtors P.decls))).map (·.name)).Nodup
    rw [List.map_map]
    exact hnodup
  refine OwningCall.closedFieldsMixedModelLets hannotate hnodup hprims hcheck
    (fun d hd => (hdecls d hd).1) (fun d hd body hval => ((hdecls d hd).2.2.2 body hval).1)
    (fun d hd => (hdecls d hd).2.2.1) hlets (fun d hd => (hdecls d hd).2.1) hclass himports
    (fun d hd values => paramValues_decl hnodup' hd values)
    (fun d hd values => paramValues_decl hnodup' hd values) (fun d hd body hval => ?_) hcases
    (fun R hsub => LayoutsHold.writeTypedLet fun _ _ _ _ _ h hargs =>
      closedCall_letLayouts prims_keepsLayouts prims_keepsLocals
        (fun _ _ _ _ _ h => LayoutsKept.prim h) hprimres
        (fun _ hres => LayoutsHold.writeTypedLet hres)
        (fun d hd body hval =>
          have ⟨_, hlay, hcalls, hret⟩ := hbodies d hd body hval
          ⟨(hdecls d hd).1, hlay, hcalls, hret⟩)
        (hsub _ _ _ _ _ h) hargs)
    function hfunction values htyped
  have ⟨htc, hlay, hcalls, _⟩ := hbodies d hd body hval
  exact ⟨_, _, ((hdecls d hd).2.2.2 body hval).2, htc, hlay, hcalls⟩

/-- `typedLet` at no result type accepts every `let` that `untyped` accepts: no variable of
`types` has the name of its variable. -/
theorem typedLet_untyped {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (d : LetDecl .impure) (h : untyped types d.fvarId = true) :
    typedLet layouts (fun _ => none) types d = true :=
  (Bool.or_eq_true _ _).mpr <| Or.inl <| List.all_eq_true.mpr fun entry hmem =>
    (Bool.or_eq_true _ _).mpr (Or.inl (List.all_eq_true.mp h entry hmem))

/-- `mixedCasesCheck` gives `resultsCasesCheck` at no result type: `layoutCheckedWith` gives
`layoutCheckedLets` at `typedLet` (`layoutCheckedWith_lets`, `layoutCheckedLets_mono`,
`typedLet_untyped`), and `returnTyped` and the primitive names are not asked. For every
program. -/
theorem mixedCasesCheck_results {P : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)}
    (h : mixedCasesCheck P W scalar tagged calls layouts types = true) :
    resultsCasesCheck P W scalar tagged calls layouts types (fun _ => none) = true := by
  simp only [mixedCasesCheck, resultsCasesCheck, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨fun d hd => ?_, fun d hd => ?_⟩, fun _ _ => rfl⟩
  · have hbody := h.1 d hd
    revert hbody
    cases d.value with
    | code body =>
      simp only [Bool.and_eq_true]
      exact fun ⟨hcalls, hlay⟩ =>
        ⟨hcalls, layoutCheckedLets_mono typedLet_untyped body (layoutCheckedWith_lets body hlay)⟩
    | extern _ => exact fun _ => rfl
  · have hbody := h.2 d hd
    revert hbody
    cases d.value with
    | code body =>
      simp only [Bool.and_eq_true, Option.all_none, and_true]
      exact fun ⟨⟨htc, hlay⟩, hcalls⟩ =>
        ⟨⟨htc, layoutCheckedLets_mono typedLet_untyped body (layoutCheckedWith_lets body hlay)⟩,
          hcalls⟩
    | extern _ => exact fun _ => rfl

/-- **The typed ownership contract at the source model from one verdict, with the `cases` that
fit by the types or by the layouts.** For every program `P` that `mixedModelVerdict` accepts, with
`P'` its annotation with `resultCtors`, at `let`s and classes that the source model admits: every
closed call of a declaration of `P` under `MixedArgs` (a caller state of `FieldsObjects`, at
values that are cells of the constructors `ctors` assumes, fit the parameters of the declarations
of `P'` and have the layouts of `layouts` and `types`) meets the ownership
contract against the counted calls closed over `P'`, with the owned and the borrowed arguments of
the parameters of its function (`paramValues`), and returns values of the kinds of its function.
`OwningCall.closedFieldsResultsVerdict` at no result type (`mixedCasesCheck_results`). For every
program. -/
theorem OwningCall.closedFieldsMixedVerdict {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (hverdict : mixedModelVerdict P W ctors scalar tagged lets calls pending layouts types = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          MixedArgs ctors layouts types P'.decls function values state ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values
        (paramValues (fun entry => if entry.1 then none else some entry.2) P'.decls function
          values)
        (paramValues (fun entry => if entry.1 then some entry.2 else none) P'.decls function
          values) ∧
    ∀ state state' result, MixedArgs ctors layouts types P'.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result :=
  have ⟨hchecks, hmixed⟩ := Bool.and_eq_true_iff.mp hverdict
  OwningCall.closedFieldsResultsVerdict (results := fun _ => none) hannotate
    (Bool.and_eq_true_iff.mpr ⟨hchecks, mixedCasesCheck_results hmixed⟩) hlets hclass function
    hfunction values htyped

end CertiLean.Source.Ownership.Invariant
