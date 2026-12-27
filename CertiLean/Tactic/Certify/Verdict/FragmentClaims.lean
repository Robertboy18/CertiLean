/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Verdict.Claims
public import CertiLean.Tactic.Certify.Verdict.JoinContract
public import CertiLean.Tactic.Certify.Verdict.JoinShaped
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The claims of the object, join and scalar fragments

The claims `f.certified.refines` and `f.certified.returns` of a body outside the callee and line routes, one
definition for each fragment: the object-tag fragment (`objectClaim`), the join route with object `cases` on
parameters (`joinShapedClaim`), with steps (`joinStepsClaim`) and without them (`joinsClaim`), and the scalar
fragments (`scalarClaim`). The scalar and plain join routes try the same source proof
(`scalarTotal`). This module contains the proof generators.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The claims of a body with one `Option UInt32` parameter on the object-tag route. -/
def objectClaim (stated : Stated) (progress : Progress) : DecisionM Progress := do
    let { f, ns, code, objectFragment, objectFragmentE, parameters, body, inputE, readyName, programE,
          functionE, codeE, refinesName, returnsName, .. } := stated
    let push := stated.push
    let mut { kernelHeartbeats, mark, returns?, returnsKernel, .. } := progress
    let parameter := mkApp (mkConst ``Closing.Input.parameter) inputE
    let parameterE ← inPhase "I (instantiation)" do
      addDefinition (ns ++ `parameter) (← inferType parameter) parameter
        s!"The parameter of the impure LCNF declaration of `{f}`."
      return mkConst (ns ++ `parameter)
    let (contractName, contractText) := match objectFragment with
      | .tag => (``ObjectTagContract, "every primitive set whose literal steps are steps of \
          the concrete literal relation `LiteralEvaluation RuntimeLimits.lean64` \
          (`ObjectTagContract`), every choice of projection-helper identifiers")
      | .field => (``ObjectFieldContract, "every primitive set whose literal steps are steps \
          of the concrete literal relation `LiteralEvaluation RuntimeLimits.lean64` and \
          whose box and unbox steps are steps of the concrete boxing relations \
          (`ObjectFieldContract`), the projection-helper identifiers of \
          `Program.GeneratedMainInlineHeader.identifiers.projection`")
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``ObjectRefines) #[programE, functionE, parameterE, codeE,
          mkConst contractName])
        (mkApp3 (mkConst ``Closing.Input.objectRefines) inputE objectFragmentE
          (mkConst readyName))
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of `{f}` with the parameter \
          `{ns ++ `parameter}` on `Option UInt32` arguments (`EndToEnd.ObjectRefines`): for \
          every base runtime interface `base`, {contractText}, every \
          `o : Option UInt32`, memory `initialMemory` and continuation, and every source \
          execution of the body from `objectEntryState {ns ++ `parameter} o`, the call of \
          the function on `(objectArgument initialMemory o).2` from the memory \
          `(objectArgument initialMemory o).1` in \
          `clightModel {ns ++ `program} (IsScalarRuntimeLayer.extend base)` takes Clight \
          steps to a state related to the same source result by \
          `ResultRelation` with the return continuation \
          `continuation.callContinuation`."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [ns ++ `parameter, refinesName] kernel)
    mark ← Mark.now
    -- The claim `returns` of the object fragment (`Verdict.objectReturnsClaim`).
    let returned? ← Verdict.objectReturnsClaim parameters code parameter body inputE objectFragmentE
        readyName programE functionE ns
    if let some (type, value, doc) := returned? then
      let kernel ← inPhase "I (instantiation)" (addTheorem returnsName type value doc)
      kernelHeartbeats := kernelHeartbeats.push ("returns", kernel.heartbeats)
      returnsKernel := kernel
      returns? := some returnsName
    return { progress with kernelHeartbeats, mark, returns?, returnsKernel }

/-- The claim of the join route with object `cases` on parameters. -/
def joinShapedClaim (stated : Stated) (progress : Progress) : DecisionM Progress := do
    let { f, ns, inline, flags, evaluation, filtered, evaluationBits, evaluationBits_eq, code,
          joinShapedCalls, inputE, paramsE, headers, linkedE, refinesName, .. } := stated
    let push := stated.push
    let mut { kernelHeartbeats, mark, totalReason?, routeTyped?, .. } := progress
    let { returnsKernel, .. } := progress
    let (kernel, names) ← if joinShapedCalls then
        Verdict.joinCallsRefines f ns paramsE.constName! inputE code headers linkedE
          evaluationBits evaluationBits_eq (filtered || !inline) evaluation flags.joinMembers?
      else Verdict.joinShapedRefines f ns paramsE.constName! inputE (filtered || !inline)
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" names kernel)
    mark ← Mark.now
    if let some (typedName, typed) ← (Verdict.joinTyped
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩ evaluation f ns :
          DecisionM _) then
      routeTyped? := some typedName
      kernelHeartbeats := kernelHeartbeats ++ typed.map fun (name, heartbeats) =>
        ((name.replacePrefix ns .anonymous).toString, heartbeats)
      push (← StepCost.since mark "typed" (typed.toList.map (·.1))
        { heartbeats := typed.foldl (· + ·.2) 0 })
      mark ← Mark.now
    totalReason? := some s!"the join route with object `cases` on parameters states no total; \
      {refinesName} holds for every terminating run of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
    return { progress with kernelHeartbeats, mark, totalReason?, routeTyped? }

/-- The claim of the join route with steps. -/
def joinStepsClaim (stated : Stated) (progress : Progress) : DecisionM Progress := do
    let { f, ns, inline, filtered, inputE, readyName, programE, functionE, paramsE, codeE,
          refinesName, .. } := stated
    let push := stated.push
    let mut { kernelHeartbeats, mark, totalReason?, .. } := progress
    let { returnsKernel, .. } := progress
    if filtered || inline then
      reject "S (selection)" s!"joinSteps: the join route with steps states its claim for an \
        input that is not filtered and has no inline closure \
        (`Closing.Input.JoinStepsReady.callRefines_unfiltered`)"
    let falseE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``CallRefines) #[programE, functionE, paramsE, codeE])
        (mkAppN (mkConst ``Closing.Input.JoinStepsReady.callRefines_unfiltered)
          #[inputE, mkConst readyName, falseE, falseE])
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
          `{f}`, which declares join points, with its calls closed (`EndToEnd.CallRefines`): \
          in the model of the top-half primitives whose calls of the declaration run its body, \
          every terminating run of the body entered with arguments of the parameter types is \
          a `ClightCallRun` of the function in \
          `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` whose result \
          has the generated type of the declaration's result type."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [refinesName] kernel)
    mark ← Mark.now
    totalReason? := some s!"the join route with steps states no total; {refinesName} holds \
      for every terminating run of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
    return { progress with kernelHeartbeats, mark, totalReason? }

/-- After a scalar refinement, connect the recorded body to the Lean definition.
The denotation follows the lexical join environment, so a shared continuation
requires exactly the same readback check as a body without joins. -/
private def scalarTotal (stated : Stated) (progress : Progress) (fragmentE : Expr) :
    DecisionM Progress := do
    let { f, ns, noTotal?, functionEvaluation, parameters, programE, functionE, paramsE,
          codeE, refinesName, totalName, .. } := stated
    let push := stated.push
    let mut { kernelHeartbeats, total?, totalReason?, totalScope?, totalKernel, .. } := progress
    let mark := progress.mark
    let attempt := Verdict.totalAttempt f parameters functionEvaluation programE functionE paramsE
        codeE fragmentE refinesName ns totalName
    -- By `Eq.refl` first; when the kernel rejects that, with the rewritten readback equation.
    let first ← match noTotal? with
      | some reason => pure (.error reason)
      | none => attempt false
    let outcome ← match first with
      | .error reason =>
        if reason.startsWith kernelRejects then attempt true else pure first
      | .ok _ => pure first
    match outcome with
    | .ok (kernel, scope) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
    | .error reason => totalReason? := some reason
    push (← StepCost.since mark "total" total?.toList totalKernel)
    return { progress with kernelHeartbeats, mark, total?, totalReason?,
                           totalScope?, totalKernel }

/-- The claim of the join route without steps. -/
def joinsClaim (stated : Stated) (progress : Progress) : DecisionM Progress := do
    let { f, ns, inputE, readyName, programE, functionE, paramsE, codeE,
          refinesName, .. } := stated
    let push := stated.push
    let mut { kernelHeartbeats, mark, .. } := progress
    let { returnsKernel, .. } := progress
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``Refines) #[programE, functionE, paramsE, codeE,
          mkApp (mkConst ``Fragment.Contract) (mkConst ``Fragment.casesLine)])
        (mkApp2 (mkConst ``Closing.Input.JoinsReady.refines) inputE (mkConst readyName))
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of `{f}`, which declares join points, with the \
          parameters `{ns ++ `params}` (`EndToEnd.Refines`): for every runtime interface, \
          every primitive set whose literal steps are steps of the concrete literal relation \
          `LiteralEvaluation RuntimeLimits.lean64` (`LiteralRefinement`), every choice of \
          projection-helper identifiers, every list of scalar arguments of the parameters' \
          types, every memory and continuation, and every source execution of the body from \
          the entry state binding the parameters to the arguments, the call of the function on \
          the Clight values of the arguments in `clightModel {ns ++ `program} runtime` takes \
          Clight steps to a state related to the same source result by `ResultRelation` with \
          the return continuation `continuation.callContinuation`."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [refinesName] kernel)
    mark ← Mark.now
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
    scalarTotal stated { progress with kernelHeartbeats, mark } (mkConst ``Fragment.casesLine)

/-- The claims of a scalar body without join points, with its `total`. -/
def scalarClaim (stated : Stated) (progress : Progress) : DecisionM Progress := do
    let { f, ns, counts, code, fragment, fragmentE, parameters, body, params,
          inputE, readyName, programE, functionE, paramsE, codeE, refinesName, returnsName,
          .. } := stated
    let push := stated.push
    let mut { kernelHeartbeats, mark, returns?, returnsKernel, .. } := progress
    let contract := match fragment with
      | .return => "every primitive set"
      | .straightLine | .casesLine => "every primitive set whose literal steps are steps of \
          the concrete literal relation `LiteralEvaluation RuntimeLimits.lean64` \
          (`LiteralRefinement`)"
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``Refines) #[programE, functionE, paramsE, codeE,
          mkApp (mkConst ``Fragment.Contract) fragmentE])
        (mkApp3 (mkConst ``Closing.Input.refines) inputE fragmentE (mkConst readyName))
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of `{f}` with the parameters \
          `{ns ++ `params}` (`EndToEnd.Refines`): for every runtime interface, {contract}, \
          every choice of projection-helper identifiers, every list of scalar arguments of \
          the parameters' types, every memory and continuation, and every source execution \
          of the body from the entry state binding the parameters to the arguments, the call \
          of the function on the Clight values of the arguments in \
          `clightModel {ns ++ `program} runtime` takes Clight steps to a state related to \
          the same source result by `ResultRelation` with the return \
          continuation `continuation.callContinuation`."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [ns ++ `parameter, refinesName] kernel)
    mark ← Mark.now
    let rows := parameters.filterMap (ScalarRow.ofImpureType? ·.type)
    let binders := (parameters.zip rows).map fun (parameter, row) =>
      (binderNameOf parameter, fun _ => pure row.binderType)
    -- The claim `returns` of the scalar fragment (`Verdict.scalarReturnsClaim`).
    let returned? ← Verdict.scalarReturnsClaim binders rows parameters counts code params body
        inputE fragmentE readyName programE functionE ns
    if let some (type, value, doc) := returned? then
      let kernel ← inPhase "I (instantiation)" (addTheorem returnsName type value doc)
      kernelHeartbeats := kernelHeartbeats.push ("returns", kernel.heartbeats)
      returnsKernel := kernel
      returns? := some returnsName
    push (← StepCost.since mark "returns" returns?.toList returnsKernel)
    mark ← Mark.now
    scalarTotal stated { progress with kernelHeartbeats, mark, returns?, returnsKernel } fragmentE

end CertiLean.Tactic.Certify.Verdict
