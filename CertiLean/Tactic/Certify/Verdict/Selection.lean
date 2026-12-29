/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.Names
public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Closure.Route
public import CertiLean.Tactic.Certify.Counted.Joins
public import CertiLean.Tactic.Certify.Covered.JoinsRoute
public import CertiLean.Tactic.Certify.Verdict.Ready
public import CertiLean.Tactic.Certify.Verdict.State

/-!
# Step S of the certification decision

`selection` settles the route of the body after K, with the call route for a body that no route selects.
`ready` adds the constants `input` and `ready` under `f.certified` for the selected route. Each may end the
decision with the claim of a route of its own (the left value). It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- S after K: the claims of the call, closure or counted join route when one of them takes the body, else the
selection of the body, with the reason of a call route that failed before the line route took it. -/
def selection (evaluated : Evaluated) (selected? : Option (Except Rejection BodySelection))
    (kernelHeartbeats : Array (String × Nat)) :
    DecisionM (Certified ⊕ BodySelection × Option String) := do
  let { spent, f, recording, recordE, object, inline, configName, flags, candidate?, lineAllowed,
        closeResidual?, memberRoots, callsFailure, evaluation, filtered, evaluationE, validName, checksName,
        holeRejection?, warmSelection?, warmFailure, .. } := evaluated
  let { closureHeader, joinDataHeader, .. } := flags
  let applies := evaluated.applies
  -- S
  let selection ← match selected? with
    | some (.error rejection) =>
      -- At a filtered input, which the call route does not take, S again with the join route with
      -- call `let`s that S left to the call route before K.
      if filtered && hasJoinPoint f evaluation then
        let attempt : TermElabM (Except Rejection BodySelection) :=
          ExceptT.run (selectBody spent f recording object evaluation (← lineAllowed evaluation)
            (joinData := joinDataHeader) (applies := applies))
        match ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection)) with
        | .ok joinSelection => pure (.ok joinSelection)
        | .error second =>
          noteDropped ((certileanNamespace (← getEnv) f).str "join route at the filtered input") second.summary
          pure (.error rejection)
      else pure (.error rejection)
    | some selection => pure selection
    | none =>
      let line ← lineAllowed evaluation
      let joinCalls := filtered || (← candidate? evaluation).isNone
      let attempt : TermElabM (Except Rejection BodySelection) :=
        ExceptT.run (selectBody spent f recording object evaluation line (!memberRoots.isEmpty) joinCalls
          joinDataHeader (joinShaped := flags.joinShaped?.isSome) (applies := applies))
      (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection))
  -- The reason of a failed call route, which the total of the line route after it reports.
  let mut callsReason? : Option String := none
  let selection ← match selection with
    | .ok selection => pure selection
    | .error rejection => do
      unless memberRoots.isEmpty do throwThe Rejection rejection
      -- C: a body with calls that no route selects, through the call route. The call route
      -- builds the inputs of the callees from `Evaluation.Checks` (`callsInputOf`), so a
      -- `filtered` input keeps the rejection of S.
      if filtered then throwThe Rejection rejection
      -- C: a root of the closure route, by `ClosureRoute.certifyClosure` or its rejection.
      if closureHeader then
        if let some (closureIndex, shape) := ClosureRoute.candidate? evaluation f then
          return .inl <| ← ClosureRoute.certifyClosure spent f evaluation closureIndex shape recordE
            evaluationE (mkConst validName) (mkConst checksName) kernelHeartbeats rejection
      let some calleeIndex ← candidate? evaluation | return .inl <| ← (CountedJoins.certify spent f
        recording evaluation inline recordE kernelHeartbeats rejection)
      let before ← Before.now
      let attempt : DecisionM Certified := certifyCalls spent f configName evaluation calleeIndex
        recordE evaluationE (mkConst validName) (mkConst checksName) kernelHeartbeats rejection
        closeResidual?
      -- A callee route body with holes keeps its rejection in G (`holeRejection?`), extended by the
      -- call route's reason, when the call route does not take it, also when the call route stops
      -- at a resource limit (the first line of its message).
      let calls : Except Rejection Certified ← if holeRejection?.isSome then
          (ExceptT.lift (tryFresh attempt.run fun error => do
            let message := ((← error.toMessageData.toString).splitOn "\n").headD ""
            pure (Except.error
              { rejection with reason := s!"{rejection.reason}\n  calls: stopped: {message}" })) :
            DecisionM _)
        else tryCatchThe Rejection (Except.ok <$> attempt) fun callsRejection =>
          pure (Except.error callsRejection)
      let callsRejection ← match calls with
        | .ok claimed =>
          noteDropped ((certileanNamespace (← getEnv) f).str "selection before the call route") rejection.summary
          return .inl claimed
        | .error callsRejection => pure callsRejection
      if holeRejection?.isSome then
        before.restore
        let some warmSelection := warmSelection? | throwThe Rejection callsRejection
        warmFailure.set (some callsRejection)
        pure warmSelection
      else
        -- The line route, which `lineAllowed` kept from S because the call route may take
        -- the body, or the join route with call `let`s, which S left to the call route at a body
        -- with a join point, when it takes the body; the call route's rejection otherwise, and as
        -- the rejection of every later phase (`certifyRecordedCostingWithMembers`).
        if (← lineAllowed evaluation) && !hasJoinPoint f evaluation then
          throwThe Rejection callsRejection
        before.restore
        let attempt : TermElabM (Except Rejection BodySelection) :=
          ExceptT.run (selectBody spent f recording object evaluation true (applies := applies))
        let lineSelection ← match ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection)) with
          | .ok lineSelection => pure lineSelection
          | .error why =>
            noteDropped ((certileanNamespace (← getEnv) f).str "selection after the call route") why.summary
            throwThe Rejection callsRejection
        callsFailure.set (some callsRejection)
        -- `certifyCalls` extends the reason of S by the call route's, or starts with `calls: `.
        callsReason? := some <|
          match callsRejection.reason.dropPrefix? s!"{rejection.reason}\n  calls: " with
          | some rest => rest.toString
          | none => match callsRejection.reason.dropPrefix? "calls: " with
            | some rest => rest.toString
            | none => callsRejection.reason
        pure lineSelection
  return .inr (selection, callsReason?)

/-- Replace the two name checks of a readiness proof by their indexed versions.
The last argument of a readiness rule checks the input with a chosen evaluation.
Abstract the input first so the equality for the original formula is checked
symbolically. A rule without these two tests keeps its original proof. -/
private def indexReadiness (proof : Expr) : MetaM Expr := do
  let .app rule truth := proof | return proof
  let .forallE _ premise _ _ ← inferType rule | return proof
  let some (_, check, rhs) := premise.eq? | return proof
  unless rhs.isConstOf ``Bool.true do return proof
  let args := check.getAppArgs
  let some i := args.findIdx? (·.isAppOf ``Closing.Input.withEvaluation) | return proof
  withLocalDeclD `input (mkConst ``Closing.Input) fun input => do
    let atInput := mkAppN check.getAppFn (args.set! i input)
    let some body ← unfoldDefinition? atInput | return proof
    withLocalDeclD `names (mkConst ``Bool) fun names =>
      withLocalDeclD `locals (mkConst ``Bool) fun locals => do
        let variableTest := mkApp (mkConst ``Closing.Input.namesCheck) input
        let localTest := mkApp (mkConst ``Closing.Input.localNamesCheck) input
        let formula := body.replace fun part =>
          if part == variableTest then some names
          else if part == localTest then some locals
          else none
        if formula == body then return proof
        let original ← if args.size == 1 then pure check.getAppFn
          else mkLambdaFVars #[input] atInput
        let test ← mkLambdaFVars #[input, names, locals] formula
        let same ← mkLambdaFVars #[input] (← mkEqRefl atInput)
        return mkApp rule (mkApp5 (mkConst ``Closing.Input.of_indexedNames)
          original test same args[i]! truth)

/-- The constants `input` and `ready` under `f.certified` for the selected body: the claims of the covered
route with reset blocks when the kernel rejects the readiness of a join route that it may replace, else the
data of the selected body. -/
def ready (evaluated : Evaluated) (selection : BodySelection) (progress : Progress) :
    DecisionM (Certified ⊕ Selected × Progress) := do
  let { spent, f, ns, recordE, object, inline, flags, wrapperCandidate?, memberRoots, evaluation, filtered,
        evaluationBits, evaluationBits_eq, evaluationE, validName, checksName, .. } := evaluated
  let { shapedCandidate?, joinDataHeader, .. } := flags
  let push := evaluated.push
  let evaluationName := ns ++ `evaluation
  let mut { kernelHeartbeats, mark, .. } := progress
  let ⟨sectionContext, index, functionEvaluation, code, names, callee, line, fragment, objectFragment,
      fragmentText, papLine⟩ := selection
  -- A body outside the callee route that `selectBody` gives the join route with call `let`s goes
  -- to the join route with object `cases` on parameters at no claim when it calls a comparison of
  -- the contract registry or Nat arithmetic (`RouteFlags.callsJoin`).
  let fragmentText := if flags.callsJoin && fragmentText == "joinCalls" then "joinShaped"
    else fragmentText
  if !memberRoots.isEmpty && !(callee && line) then
    reject "S (selection)" "with_members requires every member on the contract module route"
  let declaration := functionEvaluation.declaration
  let parameters := declaration.params.toList
  -- The join route of `selectBody` (`Closing.Input.JoinsReady`).
  let joins := fragmentText == "joins"
  -- The join route with steps of `selectBody` (`Closing.Input.JoinStepsReady`).
  let joinSteps := fragmentText == "joinSteps"
  -- The join route with call `let`s of `selectBody` (`Closing.joinCallsBodyCheck`).
  let joinCalls := fragmentText == "joinCalls"
  -- The join route with object `cases` on parameters of `selectBody`
  -- (`Closing.Input.JoinShapedReady`).
  let joinShaped := fragmentText == "joinShaped"
  let joinShapedCalls := joinShaped && !flags.coveredJoinsCalls &&
    Verdict.joinShapedCalls code flags.coveredJoins?.isSome
  let fragmentE := Verdict.fragmentExpr fragment
  let objectFragmentE := Verdict.objectFragmentExpr objectFragment
  let closing := Verdict.inputClosing selection object joinDataHeader joinShapedCalls
    (Module.members? evaluation index).isSome shapedCandidate? wrapperCandidate?
  let inputName := ns ++ `input
  let inputE := mkConst inputName
  let inputState ← Before.now
  inPhase "S (selection)" do
    let inputValue ← callsInputOf recordE evaluationE (mkConst validName)
      (mkConst checksName) index inline
    addDefinition inputName (mkConst ``Closing.Input) inputValue
      s!"The C definition of `{f}` in `{evaluationName}`{if filtered then
          " (the filtered input `Closing.Input.ofDefinedChecks`)" else ""}: the input of the \
        closing theorem `{closing}`."
  push (← StepCost.since mark "input" [inputName])
  mark ← Mark.now
  let readyName := ns ++ `ready
  -- The shape context of the join route with object `cases` on parameters.
  if joinShaped then Verdict.joinShapedShapes f ns flags.joinShaped? flags.joinFields
  -- This check concerns just one declaration. Reuse its checked evaluation
  -- directly, avoiding a second proof of the identifier conversion for every
  -- other declaration in a large linked program.
  let (readyType, readyValue, readyDoc, parts) := Verdict.readyClaim f ns selection object
    joinShapedCalls inputE evaluationE (← mkEqRefl evaluationE)
  let readyAttempt : TermElabM (Except Exception KernelCost) := do
    try
      .ok <$> addTheorem readyName readyType (← indexReadiness readyValue) readyDoc
    catch error => return .error error
  let kernel ← match ← readyAttempt with
    | .ok kernel => pure kernel
    | .error error =>
        let kernelError ← error.toMessageData.toString
        let timedOut := timedOut error
        -- The covered route with reset blocks, in the environment before the input.
        if let some budget := if joinShaped then flags.coveredJoins? else none then
          inputState.restore
          return .inl <| ← CoveredJoinsRoute.certify spent f evaluation budget (flags.joinShaped?.getD [])
            recordE evaluationE (mkConst validName) (mkConst checksName) evaluationBits
            evaluationBits_eq kernelHeartbeats
            { phase := "S (selection)", reason := s!"joinShaped: {kernelError}", timedOut }
        -- The kernel evaluates the parts without a limit, so not after the check stopped at one.
        let parts ← if timedOut then pure [] else falseReadinessParts parts inputE
        if parts.isEmpty then
          let ends := if timedOut then "does not finish" else "rejects"
          throwThe Rejection { phase := "S (selection)", timedOut
                               reason := s!"the kernel {ends} the readiness check: {kernelError}" }
        else
          reject "S (selection)" s!"{fragmentText}: {"; ".intercalate parts}"
  kernelHeartbeats := kernelHeartbeats.push ("ready", kernel.heartbeats)
  push (← StepCost.since mark "ready" [readyName] kernel)
  mark ← Mark.now
  return .inr
    ({ toEvaluated := evaluated, sectionContext, index, functionEvaluation, code, names, callee, line, fragment,
       objectFragment, fragmentText, papLine, declaration, parameters, joins, joinSteps, joinCalls,
       joinShaped, joinShapedCalls, inputE, readyName, fragmentE, objectFragmentE },
      { progress with kernelHeartbeats, mark })

end CertiLean.Tactic.Certify.Verdict
