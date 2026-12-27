/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Total.Option
public import CertiLean.Tactic.Certify.Total.Values
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The totals of the certification decision

`totals` adds `f.certified.total` by the first route that gives one (the module, call, callee or object-tag
route), and the claims `returns`, `returnsValue` and `returnsAtCalls` that follow from it. It is meta code and
states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The steps M, C, L, O, V and R of the decision, after the claim `refines`. `callsReason?` is the reason of
a call route that failed before the line route took the body. -/
def totals (stated : Stated) (attempts : Attempts) (callsReason? : Option String)
    (progress : Progress) : DecisionM (Totals × Progress) := do
  let { spent, f, ns, recordE, object, configName, flags, totalCandidate?, noTotal?, memberRoots,
        evaluation, filtered, evaluationE, validName, checksName, index, functionEvaluation, callee,
        fragment, parameters, inputE, programE, functionE, paramsE, codeE, headers, refinesName,
        returnsName, totalName, .. } := stated
  let { moduleCosts?, covered?, .. } := attempts
  let { coveredRead, .. } := flags
  let push := stated.push
  let mut { kernelHeartbeats, mark, returns?, returnsReason?, total?, totalReason?, totalScope?,
            totalKernel, .. } := progress
  let { returnsKernel, joinedTaken, .. } := progress
  if callee || object then
    push (← StepCost.since mark "returns" returns?.toList returnsKernel)
  -- M: `f.certified.total` through the module route (`moduleTotalTheorem?`, or on the input image
  -- for one `Option UInt32` parameter, `moduleImageTotal?`), with the C functions of the members
  -- closed under calls into themselves alone (`symbols = []`) or with the functions `symbols` of
  -- `lean.h` with a header row that the C file calls (`ModuleRefinement.closedNames?`), over the
  -- runtime interface `EndToEnd.dispatcher` of the program; when the kernel accepts that
  -- statement, in every generated runtime in its place (`moduleGeneratedTotal?`), or else in
  -- `EndToEnd.dispatcher` only. The members alone go before the call route, and with the
  -- header-table functions after it (below), so that a body of the call route keeps its total in
  -- every runtime interface. A body whose statement over `EndToEnd.dispatcher` fails goes on to
  -- the call route. Both statements count their heartbeats from their own start (`tryFresh`).
  let moduleAttempt := Verdict.moduleAttempt f parameters refinesName ns totalName
  if total?.isNone && (moduleCosts?.isSome || joinedTaken) then
    mark ← Mark.now
    match ← moduleAttempt [] with
    | .ok (kernel, scope) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
      totalReason? := none
    | .error reason => totalReason? := some s!"module: {reason}"
    push (← StepCost.since mark "total" total?.toList totalKernel)
  -- C: `f.certified.total` through the call route (`callsTotal`), for a body with calls of
  -- functions of the C file that the call-free total does not take, with `f.certified.returns`
  -- (`Calls.returnsTheorem`: `Returns` at every runtime interface, the result `f` applied to
  -- the arguments) when no route above states it.
  let mut callTheorems : Array Name := #[]
  if (fragment matches .straightLine) && !callee && !object && !filtered && total?.isSome &&
      memberRoots.isEmpty && noTotal?.isNone then
    if ← foldedConditional f evaluation then
      mark ← Mark.now
      if let some (name, kernel) ← inPhase "I (instantiation)" <|
          addFoldedComputes? ns evaluation index programE inputE then
        callTheorems := callTheorems.push name
        kernelHeartbeats := kernelHeartbeats.push (s!"computes {f}", kernel.heartbeats)
        push (← StepCost.since mark "computes" [name] kernel)
  -- whether `f.certified.returns` is the call route's, with the Lean definition applied as its result
  let mut returnsApplied := false
  -- The covered route after reads states no total and tries no call route (`coveredRead`).
  if total?.isNone && !(coveredRead && covered?.isSome) then
    -- After a failed call route (the line route took the body), its reason.
    if let some reason := callsReason? then
      totalReason? := some s!"calls: {reason}"
    else if let some calleeIndex ← totalCandidate? evaluation then
      mark ← Mark.now
      let before ← Before.now
      let failCalls {α : Type} (reason : String) : DecisionM α :=
        throwThe Rejection { phase := "C (calls)", reason }
      let attempt : DecisionM (Except String
          (Array Name × Array (String × Nat) × TotalScope × Option String)) :=
        tryCatchThe Rejection
          (.ok <$> callsTotal spent f configName evaluation calleeIndex recordE evaluationE
            (mkConst validName) (mkConst checksName) failCalls none
            (if returns?.isNone then some returnsName else none))
          fun rejection => pure (.error rejection.reason)
      match ← attempt with
      | .ok (theorems, heartbeats, scope, reason?) =>
        returnsReason? := reason?
        if returns?.isNone && theorems.back? == some returnsName then
          returns? := some returnsName
          returnsApplied := true
          callTheorems := theorems.pop.pop
        else
          callTheorems := theorems.pop
        kernelHeartbeats := kernelHeartbeats ++ heartbeats
        total? := some totalName
        totalScope? := some scope
        totalReason? := none
      | .error reason =>
        before.restore
        totalReason? := some s!"calls: {reason}"
  -- M with the header-table functions: the module route (above) with the C functions of the
  -- members closed under calls with the functions of `lean.h` with a header row that the C file
  -- calls, when the call route gives no total. Its reason replaces that of the members alone,
  -- and not that of the call route.
  if total?.isNone && (moduleCosts?.isSome || joinedTaken) && !headers.isEmpty then
    mark ← Mark.now
    match ← moduleAttempt (headers.map (·.row.symbol)) with
    | .ok (kernel, scope) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
      totalReason? := none
    | .error reason =>
      if (totalReason?.getD "").startsWith "module: " then
        totalReason? := some s!"module: {reason}"
    push (← StepCost.since mark "total" total?.toList totalKernel)
  -- L: `f.certified.total` through the callee route (`calleeTotalTheorem?`) for a body that no other
  -- route gives a total, whose result type is an `Option` or a product read from the final
  -- memory, in every generated runtime (`calleeGeneratedTotal?`) or else over
  -- `EndToEnd.dispatcher` only; or else, for `Nat` parameters, a `Nat` result or a result type
  -- with one value, in every runtime interface (`calleeNatTotalTheorem?`), and the same for one
  -- `Option UInt32` parameter on the input image (`calleeImageTotal?`).
  if callee && moduleCosts?.isNone && total?.isNone && totalReason?.isNone then
    mark ← Mark.now
    let before ← Before.now
    let attempt := Verdict.calleeTotalAttempt f parameters programE functionE paramsE codeE inputE
        refinesName ns totalName functionEvaluation headers
    -- no total and no reason outside the signatures of these routes, else the reason below
    match ← attempt with
    | .ok (some (kernel, scope)) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
      push (← StepCost.since mark "total" total?.toList totalKernel)
    | .ok none => before.restore
    | .error reason =>
      before.restore
      totalReason? := some s!"the callee route, {reason}"
      push (← StepCost.since mark "total" [] {})
  -- O: `f.certified.total` through the object-tag route (`objectTotalTheorem?`) from
  -- `f.certified.returns`, over `IsScalarRuntimeLayer.extend base` for every `base` without a
  -- transition of `lean_is_scalar`.
  if object && total?.isNone && totalReason?.isNone then
    if let some returnsName := returns? then
      mark ← Mark.now
      let before ← Before.now
      let attempt : TermElabM (Except String (KernelCost × TotalScope)) :=
        tryFresh
          (do
            match ← objectTotalTheorem? f programE functionE inputE (mkConst returnsName) with
            | .error reason => return .error reason
            | .ok { type, value, scope } =>
              let doc := objectTotalDoc f ns returnsName
              return .ok (← addTheorem totalName type value doc, scope))
          fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
      match ← attempt with
      | .ok (kernel, scope) =>
        kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
        totalKernel := kernel
        total? := some totalName
        totalScope? := some scope
        push (← StepCost.since mark "total" total?.toList totalKernel)
      | .error reason =>
        before.restore
        totalReason? := some s!"the object-tag route, {reason}"
        push (← StepCost.since mark "total" [] {})
  -- Why the callee and object-tag routes have no total here when neither block above ran.
  if total?.isNone && totalReason?.isNone then
    let route := if object then "object-tag" else "callee"
    -- The first reason after the erased parameters (`erasedScalarSignature?`).
    let signature ← match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => erasedScalarSignature? f definition.declaration.params.toList
      | none => pure (.error s!"{f} is not a definition of the evaluation")
    -- an `Option UInt32` parameter that the input-image routes do not take (`imageDeclined?`)
    let declined ← match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => imageDeclined? f definition.declaration.params.toList
      | none => pure none
    -- a small `Int` parameter, which the routes over the source model do not take
    -- (`LeanScalar.intParameter?`)
    let intParameter ← match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => do
        match ← parameterSignature? f definition.declaration.params.toList with
        | .ok parameterSignature => pure (LeanScalar.intParameter? parameterSignature.scalars)
        | .error _ => pure none
      | none => pure none
    totalReason? := some <| match signature with
      | .error reason => s!"the {route} route: {declined.getD reason}"
      | .ok 0 => (intParameter.map fun reason => s!"the {route} route: {reason}").getD
        s!"the {route} route states no total for a body without calls"
      | .ok _ => s!"the {route} route states no total for a function with erased parameters"
  -- V: unless `f.certified.returns` is the Lean definition applied, `f.certified.returnsValue` from a
  -- scalar total at every runtime interface (`returnsValueAttempt`), and why it fails when the
  -- kernel rejects it
  let mut returnsValue? : Option Name := none
  if !returnsApplied then
    if let some total := total? then
      mark ← Mark.now
      match ← returnsValueAttempt f total with
      | .ok (some (name, kernel)) =>
        kernelHeartbeats := kernelHeartbeats.push ("returnsValue", kernel.heartbeats)
        returnsValue? := some name
        push (← StepCost.since mark "returnsValue" [name] kernel)
      | .ok none => pure ()
      | .error reason => returnsReason? := some (returnsReason?.getD s!"returnsValue: {reason}")
  -- R: without `f.certified.returns` and `f.certified.returnsValue`, `f.certified.returnsAtCalls` from a
  -- scalar total (`returnsAtCallsAttempt`; at a total at every runtime interface `returnsValue`
  -- states it: `ReturnsAtCalls` at each runtime interface is `Returns` from a call continuation),
  -- and why it fails when the kernel rejects it
  let mut returnsAtCalls? : Option Name := none
  if returns?.isNone && returnsValue?.isNone then
    if let some total := total? then
      mark ← Mark.now
      match ← returnsAtCallsAttempt f total with
      | .ok (some (name, kernel)) =>
        kernelHeartbeats := kernelHeartbeats.push ("returnsAtCalls", kernel.heartbeats)
        returnsAtCalls? := some name
        push (← StepCost.since mark "returnsAtCalls" [name] kernel)
      | .ok none => pure ()
      | .error reason => returnsReason? := some (returnsReason?.getD s!"returnsAtCalls: {reason}")
  return ({ callTheorems, returnsValue?, returnsAtCalls? },
    { progress with kernelHeartbeats, mark, returns?, returnsReason?, total?, totalReason?, totalScope?,
                    totalKernel })

end CertiLean.Tactic.Certify.Verdict
