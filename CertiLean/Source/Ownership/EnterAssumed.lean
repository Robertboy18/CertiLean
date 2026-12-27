/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Enter

/-!
# The callee contract from assumed parameter constructors

`OwningStep.ofLiftAssumed`: the callee contract `OwningStep.ofLift` from a body lift that starts
from the checker's entry state with assumed parameter constructors (`assumedState params ctors`),
for every callee and every caller, when the values bound to the parameters point to cells of
these constructors in the bound logical state (`AssumedCtors`).

`OwningCall.closedCheckedCtors`: the closed-call contract `OwningCall.closedChecked` for every
program that the checker accepts while it checks at the calls of the bodies the constructors that
it assumes of the parameters (`Ownership.check P W ctors ctors`), at the calls whose values are
cells of these constructors (`CtorsAt`), with no premise on the values bound to the parameters:
the bodies ask the contract of a call only at such values.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `OwningStep.ofLift` for a body lift from the checker's entry state with the constructors that
`ctors` assumes of the parameters (`assumedState params ctors`), for every callee and every
caller: when the values bound to the parameters point to cells of these constructors in the
bound logical state (`AssumedCtors params ctors bound bound`), every counted entry state that
`Tracks` relates to it meets `AssumedCtors` as well (`AssumedCtors.of_rel`), so the lift from
`assumedState` gives the lift from `paramState` that `OwningStep.ofLift` takes. -/
theorem OwningStep.ofLiftAssumed {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {function : Name} {params : List (Param .impure)} {ctors : List (Option CtorInfo)}
    {body : Code .impure} {values : List Runtime.Value} {logical bound final : Runtime.State}
    {result : Runtime.Value}
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter logical) = some bound)
    (hscalar : ∀ param value, (param, value) ∈ params.zip values → refType param.type = none →
      ∀ address, value ≠ .heap address)
    (hctors : AssumedCtors params ctors bound bound)
    (hlift : ∀ (kept : List Runtime.Value) (countedEntry : Runtime.State),
      Tracks byteOrder (assumedState params ctors) kept [] bound countedEntry →
      Backed (assumedState params ctors) kept bound countedEntry → ChildrenPresent countedEntry →
      ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) .empty countedEntry body
          resultC ∧
        LiftedOwned true kept (.returned result final : ExecResult (ghostRC (model primitives)))
          resultC ∧
        ∀ countedFinal, resultC = .returned result countedFinal →
          countedEntry.Grows countedFinal ∧ ChildrenPresent countedFinal)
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
  OwningStep.ofLift (byteOrder := byteOrder) hnames hbind hscalar
    (fun kept countedEntry htracks hbacked hchildren =>
      hlift kept countedEntry (htracks.assumedState (hctors.of_rel htracks.rel))
        (hbacked.assume _) hchildren)
    hcall

/-- `OwningCall.closedChecked` for a program that the checker accepts while it checks at the calls
of the bodies the constructors `ctors` that it assumes of the parameters (`Ownership.check P W ctors
ctors`), for every program whose parameters have distinct names: the calls are those that meet a
condition `inv` and whose values are cells of the constructors assumed of the callee's parameters
(`CtorsAt`, by position), and each body run there is a `FinalTree` whose owning calls ask the
contract of a callee only at such values (`fits` the assumed constructors), with the other
premises of `OwningCall.closedChecked`. Then its premise `hctors` holds (`CtorsFit.ofCtorsAt`,
`AssumedCtors.ofBind`) and so does its premise on `fits` (the identity): the assumed constructors
are an assumption only of the call of `function` itself, through `CtorsAt` in the condition of the
calls; every call that a body makes gets them from the checker. -/
theorem OwningCall.closedCheckedCtors {primitives primitives' : Primitives} {P : Source.Program}
    {W : Witness} {ctors : List (Name × List (Option CtorInfo))}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model primitives))} {pre : Name → List Runtime.Value → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W ctors ctors = true)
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
        CtorsAt ((ctors.lookup function).getD []) state values →
        OwningStep (closedCounted P.decls primitives') function values (owned function values)
          (borrowed function values) state state' result ∧ Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ∀ state bound result final, inv d.name values state →
        CtorsAt ((ctors.lookup d.name).getD []) state values →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives))) (names : List Name)
          (vars : List FVarId) (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          FinalTree { primitives with call := R' } (closedCounted P.decls primitives')
            (signature { program := P, witness := W, entries := [] })
            (fun function => (ctors.lookup function).getD []) false names vars body ∧
          FieldSetsFresh [] body ∧
          (∀ entry ∈ paramState d.params.toList, entry.1.name ∈ names) ∧
          (∀ x ∈ vars, takesTokenAt (paramState d.params.toList) x = true) ∧
          (∀ x ∈ vars, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          LetsHold LetTyped body ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (values : List Runtime.Value) (hpre : pre function values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (inv function values state ∧ CtorsAt ((ctors.lookup function).getD []) state values) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      inv function values state ∧ CtorsAt ((ctors.lookup function).getD []) state values →
      Source.closedCall (rt := ghostRC (model primitives))
        P.decls primitives.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result :=
  have hfit : CtorsFit P ctors fun function values state =>
      inv function values state ∧ CtorsAt ((ctors.lookup function).getD []) state values :=
    CtorsFit.ofCtorsAt hnames fun _ _ _ _ h => h.2
  OwningCall.closedChecked hcheck hnames hprim hprimQ hdecl
    (fun R hsub hR d hd body hval values hpre state bound result final hinv hbind hexec =>
      hbody R hsub (fun _ _ _ _ _ h hpre hinv hctors => hR _ _ _ _ _ h hpre ⟨hinv, hctors⟩) d hd
        body hval values hpre state bound result final hinv.1 hinv.2 hbind hexec)
    function values hpre
    (fun d hd _ _ _ _ hinv hbind => AssumedCtors.ofBind hfit hd (hnames d hd) hinv hbind)
    (fun _ _ _ h => h)

end CertiLean.Source.Ownership.Invariant
