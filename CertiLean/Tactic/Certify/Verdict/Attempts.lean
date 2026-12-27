/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Counted.Members
public import CertiLean.Tactic.Certify.Covered.JoinsWrapperRoute
public import CertiLean.Tactic.Certify.Covered.ReadRoute
public import CertiLean.Tactic.Certify.KeptMembers
public import CertiLean.Tactic.Certify.NestedCells
public import CertiLean.Tactic.Certify.Retained
public import CertiLean.Tactic.Certify.Shaped.Table
public import CertiLean.Tactic.Certify.Table.Module
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The module, contract, counted, covered, shaped and array routes of the decision

`attempts` tries the routes that state their own claim, in their order, on the body of the callee and line
routes, and `Attempts.record?` takes the claim of the first that certifies it into the progress of the
decision. It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The routes that state their own claim, each tried when no route before it takes the body. It rejects a
body that the rejections kept before K (`Kept`), or its header, leave to one of these routes only. -/
def attempts (stated : Stated) : DecisionM Attempts := do
  let { f, ns, recording, recordE, object, inline, flags, wrapperCandidate?, closeResidual?, memberRoots,
        runCases, runCasesSeen, evaluation, filtered, evaluationBits, evaluationBits_eq, evaluationE,
        validName, checksName, contractModuleRejection?, joinedRejection?, warmRejection?, taggedRejection?,
        warmFailure, index, code, callee, line, papLine, parameters, inputE, readyName, programE, functionE,
        paramsE, codeE, headers, linksName, linkedE, headerNames, headerTargets, links?,
        refinesName, .. } := stated
  let { shapedCandidate?, runCalls, runCandidateWith, runHeader, coveredRead, coveredHeader,
        coveredContract, contractModule?, contractModuleHeader, natDec, coveredCases, countedHeader,
        arrayModuleHeader, .. } := flags
  let moduleContext := stated.moduleContext
  -- The module route (`Module.certify`), for a body of the line route with calls of other
  -- functions of the C file evaluated under `Config.lp64` (its members' inputs are; under the
  -- inline-closure header the shaped route takes the calls); the single-declaration route when it
  -- does not take the body. A body that calls itself and no other function of the C file is the
  -- module of its definition alone (`Module.callsItself`). This route and the self tail, warm and
  -- contract module routes add each member's input and readiness once (`Module.keepingMembers`).
  let kept ← IO.mkRef (← getEnv)
  let moduleCosts? ← match if memberRoots.isEmpty && callee && line &&
      (!inline || flags.tableHeader) && !filtered then
      Module.members? evaluation index (flags.tableHeader || Module.callsItself evaluation index)
      else none with
    | none => pure none
    | some members =>
      let context := moduleContext members
      let attempt (hooks : Module.Hooks) : TermElabM (Option (Array (Name × Nat))) := do
        -- With a member whose body declares a join point, the joined module route with `f` of
        -- the line route (`JoinedModule.certify`).
        let joined : TermElabM (Option (Array (Name × Nat))) := do
          if members.any fun j => evaluation.definitions[j]?.any
              (hasJoinPoint ·.declaration.name evaluation) then
            match ← JoinedModule.attempt? hooks context (mkConst readyName) true with
            | .ok costs => pure (some costs)
            | .error reason =>
              noteDropped (ns.str "joined module route") reason
              pure none
          else pure none
        let joined := if flags.tableHeader then pure none else joined
        -- The module route with the calls of one runtime table (`TableModule.certify`). A limit in
        -- it leaves the routes after it.
        let table : TermElabM (Option (Array (Name × Nat))) := do
          let some table := TableModule.candidate (ArrayModule.bodies evaluation members)
            | joined
          tryFresh (some <$> TableModule.certify hooks context table flags.tableHeader)
            fun error => do
              stepFails (ns.str "table module route") error
              joined
        if flags.tableHeader then table
        else attemptOr (limits := false) (some <$> Module.certify hooks context) fun error => do
          stepFails (ns.str "module route") error
          table
      (Module.keepingMembers (α := Option (Array (Name × Nat))) ns kept Option.isSome hooks
        attempt : DecisionM _)
  if moduleCosts?.isNone then
    if flags.tableHeader then reject "G (residual)" "the projection and runtime calls did not validate"
    if let some reason := joinedRejection? then reject "G (residual)" reason
  -- The self tail module route (`SelfTail.certify`), for a body of the line route whose module
  -- (`Module.members?` with `alone`) has a self call in tail position (`SelfTail.moduleTailCalls`).
  -- Another body with a self call in tail position (`SelfTail.tailCalls`) is for the shaped,
  -- contract or contract module route (`tailAlone`, or `tailModule` in a module of several
  -- definitions or a body calling the `Array` table), `Counted.tails?`, or `SelfTail.rejection`.
  let selfTailMembers := (Module.members? evaluation index true).getD [index]
  let selfTail := callee && line && SelfTail.tailCalls evaluation index
  let selfTailAttempt? ← if memberRoots.isEmpty && moduleCosts?.isNone && callee && line &&
      SelfTail.moduleTailCalls evaluation selfTailMembers && !inline && !filtered then
      some <$> (Module.keepingMembers (α := Except String (Array (Name × Nat))) ns kept Except.isOk
        hooks <| (SelfTail.attempt · (moduleContext selfTailMembers)) :
        DecisionM _)
    else pure none
  if let some (.error reason) := selfTailAttempt? then noteDropped (ns.str "self tail route") reason
  let moduleCosts? := moduleCosts? <|> selfTailAttempt?.bind Except.toOption
  let applies := stated.applies
  let closed? ← if applies then do
      let members := (Module.members? evaluation index true).getD [index]
      let closed ← (Counted.builtMembers evaluation members headerNames countedHeader : MetaM _)
      pure (if Counted.buildsMember evaluation closed then some (moduleContext closed) else none)
    else pure none
  let countedContext : Counted.Context :=
    { f, closed?, line, papLine, applies, inputE, programE, functionE, paramsE, codeE, readyName,
      built := Counted.builtClosures evaluation
        ((Module.members? evaluation index true).getD [index]),
      bodyReadyName := ns ++ `body_ready, refinesName, headerNames, headerTargets, links?,
      header := countedHeader, scalar := EndToEnd.scalarParameters parameters,
      module? := if (line || applies && papLine && callsClosure evaluation code) &&
            (!inline || countedHeader) then
          (Module.members? evaluation index countedHeader).map fun members => moduleContext members
        else none
      papTargetsE? := Counted.papTargetsE? evaluation evaluationE index,
      comparisons? := if line && inline && countedHeader then
          some fun names namesNodup => do
            let nodes ← JoinShaped.comparisonNodes evaluation inputE names
            let (selection, sliced) ← JoinShaped.comparisonSelection nodes
              (mkApp (mkConst ``Closing.Input.program) inputE) namesNodup
            return (nodes, selection, sliced)
        else none }
  let tailsRun := moduleCosts?.isNone && selfTail && !(shapedCandidate?.any fun candidate =>
      candidate.tailCode?.isSome || candidate.selfModule) && !coveredContract &&
      !(contractModule?.isSome && (ContractModule.tailAlone evaluation index ||
        ContractModule.tailModule evaluation index))
  let tails? ← (Counted.tails? hooks countedContext tailsRun : DecisionM _)
  if tailsRun && tails?.isNone then
    reject "G (residual)" ((warmRejection? <|> taggedRejection?).getD
      s!"callee: {SelfTail.rejection f selfTailAttempt?}")
  -- The warm module route, then the counted read route (`CountedRead.certifyWarm`), for the
  -- members (`CountedRead.members?`) of a body of the line route or of the line route after partial
  -- applications, whose members read ground statics or closed terms through their once cells: one
  -- table of statics and once cells, from the caller worlds where they are placed and warm.
  let moduleCosts? ← match if memberRoots.isEmpty && moduleCosts?.isNone && callee && !inline &&
      !filtered then
      CountedRead.members? evaluation index line papLine else none with
    | none => pure moduleCosts?
    | some members =>
      let attempt (hooks : Module.Hooks) : TermElabM (Option (Array (Name × Nat))) := do
        attemptOr (limits := false) (do
          some <$> CountedRead.certifyWarm hooks
            (moduleContext members)
            recording)
          fun error => do
            stepFails (ns.str "counted read route") error
            return none
      (Module.keepingMembers (α := Option (Array (Name × Nat))) ns kept Option.isSome hooks
        attempt : DecisionM _)
  if moduleCosts?.isNone then
    if let some rejection ← warmFailure.get then throwThe Rejection rejection
    if let some reason := warmRejection? then reject "G (residual)" reason
  -- The contract module route (`ContractModule.certify`), for a candidate
  -- (`ContractModule.candidate`) of the line route that the module route does not take, with the
  -- module of the definition alone for a body that calls no other function of the C file and
  -- calls itself, fails the line test, or reads closed terms with comparisons only
  -- (`ContractModule.moduleAlone`), or at the header reads fields in front of checked drops
  -- (`ContractModule.readsAlone`). A candidate that the route does not take is rejected with the
  -- route's error, and `certifyRecordedCostingWithMembers` decides it again without the route.
  let contractModuleAttempt? ← match if callee && (line || ContractModule.readsAlone
      contractModuleHeader evaluation index) && moduleCosts?.isNone && contractModule?.isSome &&
      closeResidual?.isNone && !object then
      Module.membersWithRoots? evaluation index memberRoots
        (ContractModule.moduleAlone evaluation index) else none with
    | none => pure none
    | some members =>
      -- Beside the call route's total correctness claim at the dispatcher (`natDec`), the kernel checks
      -- the theorems of the route under the limit of the call route (`addCallsTheorem`): under
      -- the default limit, in `lake build`, it stops with deep recursion on `f.certified.body_ready`
      -- of the roots of tests/CertiLeanTest/Decide/NatDecDispatcher.lean.
      let hooks : Module.Hooks :=
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> if natDec then addCallsTheorem name type value doc
              else addTheorem name type value doc }
      let moduleLinksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
        else mkConst linksName
      let moduleLinkedE := if headers.isEmpty then Calls.externLinksNil
        else Calls.externLinked headers (mkConst linksName) linkedE
      -- At the once reads of the members (`ContractModule.moduleReads`).
      some <$> (Module.keepingMembers (α := Except String (Array (Name × Nat))) ns kept
        Except.isOk hooks (NestedCells.attemptWithRoots recording memberRoots ·
          (recorded := recording.internalized.declarations)
        { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
        inline headers moduleLinksE moduleLinkedE (ContractModule.moduleReads recording evaluation
          members) (arrayExternals? := some (Verdict.arrayExternals evaluation))) : DecisionM _)
  if let some (.error reason) := contractModuleAttempt? then
    noteDropped (ns.str "contract module route") reason
  let contractModuleCosts? := contractModuleAttempt?.bind Except.toOption
  if !memberRoots.isEmpty && contractModuleCosts?.isNone then
    reject "I (instantiation)" (ContractModule.rejection contractModuleAttempt?
      "with_members: the contract module route did not certify all requested members")
  if let some reason := contractModuleRejection? then
    if contractModuleCosts?.isNone then
      reject "G (residual)" (ContractModule.rejection contractModuleAttempt? reason)
  if contractModuleHeader && contractModuleCosts?.isNone then
    reject "I (instantiation)" (ContractModule.rejection contractModuleAttempt? "contract module: \
      the route does not take the bodies of the module at the inline-closure header")
  -- The counted route (`Counted.certify?`), for a body with nonpersistent increments, on the
  -- module route for a body of the line route with calls of other functions of the C file.
  let counted? : Option Counted.Outcome ← if tails?.isSome then pure tails? else
    if callee && moduleCosts?.isNone && contractModuleCosts?.isNone && closeResidual?.isNone &&
        !filtered && !runHeader && !coveredHeader then
      (Counted.certify? hooks countedContext : DecisionM _)
    else pure none
  -- A body of the line route after partial applications is the closure or counted read route's.
  if papLine && moduleCosts?.isNone && counted?.isNone then
    reject "K (kernel evaluation)" "papLine: the closure route of the counted route \
      (`Counted.certifyClosure`) does not take the body, which is of the line route after \
      partial applications"
  -- The run-check route (`RunCheck.certify?`), for its candidate at the inline-closure header.
  let runHooks : Module.Hooks :=
    { addDefinition := fun name type value doc => addDefinition name type value doc
      addTheorem := fun name type value doc => (·.heartbeats) <$> addTheorem name type value doc }
  let runContext : RunCheck.Context :=
    { f, inputE, functionE, declarationE := paramsE, codeE, code, readyName, refinesName,
      statics := Statics.staticReads evaluation.functions code,
      reads := Once.onceReadsWithin recording evaluation.functions code,
      calls := runCalls evaluation,
      module? := (Module.members? evaluation index).map fun members =>
        { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq } }
  let runRoute (cases : Bool) : DecisionM (Option RunCheck.Outcome) :=
    (RunCheck.certify? runHooks runContext cases : DecisionM _)
  let run? : Option RunCheck.Outcome ←
    if runHeader && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone then
      runRoute false
    else pure none
  -- The covered route (`CoveredRoute.certify?`), for its candidate at the inline-closure header,
  -- under the recursion limit `recordingRecDepth`: under the default limit the elaboration of the
  -- claim of `fieldOfOwned` (tests/CertiLeanTest/Heap/OwnedCall/Certify.lean) stops.
  let covered? : Option CoveredRoute.Outcome ← if coveredHeader && callee && line then
      (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredRoute.certify?
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
        { f, evaluation, members := selfTailMembers, recordE,
          evaluationE, validE := mkConst validName, checksE := mkConst checksName, evaluationBits,
          evaluationBitsEq := evaluationBits_eq } refinesName) : DecisionM _)
    else pure none
  -- The covered route for a wrapper of a member with reset blocks or join points
  -- (`CoveredJoinsWrapperRoute.certify?`), for its candidate at the inline-closure header.
  let covered? : Option CoveredRoute.Outcome ←
    if let (none, some (claims, budget)) := (covered?, flags.joinsWrapper?) then
      if run?.isNone && callee && line then
        (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredJoinsWrapperRoute.certify?
          ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
          { f, evaluation, members := (Module.members? evaluation index).getD [index], recordE,
            evaluationE, validE := mkConst validName, checksE := mkConst checksName,
            evaluationBits, evaluationBitsEq := evaluationBits_eq } refinesName claims budget) :
          DecisionM _)
      else pure none
    else pure covered?
  let covered? ← if covered?.isNone && run?.isNone && coveredRead && callee && line then
      (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredReadRoute.certify?
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
        { f, evaluation, members := (Module.members? evaluation index true).getD [index], recordE,
          evaluationE, validE := mkConst validName, checksE := mkConst checksName, evaluationBits,
          evaluationBitsEq := evaluationBits_eq } refinesName) : DecisionM _)
    else pure covered?
  -- The shaped route (`Shaped.certify?`), for a candidate (`Shaped.candidate?`); a candidate it
  -- does not take is rejected, and `certifyRecordedCostingWithMembers` decides it again under `Config.lp64`.
  -- The environment before the shaped route, for the run-check route below.
  let shapedState ← Before.now
  let shaped? : Option Shaped.Outcome ← match shapedCandidate? with
    | some candidate =>
      if callee && moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone then
        -- With counted members, their claims and calls (`CountedMembers.route?`); the
        -- environment before them, for a body that the route then does not take.
        let routeState ← Before.now
        let memberRoute? ← if candidate.countedMembers then (CountedMembers.route? hooks
            { f, evaluation, members := (Module.members? evaluation index).getD [], recordE,
              evaluationE, validE := mkConst validName, checksE := mkConst checksName,
              evaluationBits, evaluationBitsEq := evaluationBits_eq } inputE : DecisionM _)
          else pure none
        -- On the module route, the callees of `f` (`Module.shapedMembers`), with the header
        -- targets and links of the C file.
        let module? := if candidate.countedMembers then none else (Module.members? evaluation
          index candidate.selfModule).map fun members inputE inlineE shaped => do
          let (others, costs) ← Module.addMembers hooks (moduleContext members) true
          let result ← Module.shapedMembers hooks (moduleContext members) others inputE (mkConst readyName) inlineE
            shaped
          return { result with theorems := costs ++ result.theorems }
        let outcome? ← if candidate.countedMembers && memberRoute?.isNone then pure none else
          (ShapedTable.certify? hooks
          { f, line, candidate, inputE, functionE, declarationE := paramsE, codeE, readyName, refinesName,
            module?, memberRoute?, headerNames, headerTargets, links? } :
          DecisionM _)
        if outcome?.isNone then routeState.restore
        pure outcome?
      else pure none
    | none => pure none
  let shaped? ← if shaped?.isSome || counted?.isSome || run?.isSome || covered?.isSome ||
      contractModuleCosts?.isSome || !(callee && line) then pure shaped? else
    (Wrapper.certify? ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
      wrapperCandidate? { f, evaluation, members := [index], recordE, evaluationE,
                          validE := mkConst validName, checksE := mkConst checksName,
                          evaluationBits, evaluationBitsEq := evaluationBits_eq } : DecisionM _)
  -- The covered route for a body that begins with object `cases` (`CoveredRoute.takesCases`),
  -- when the routes above do not take it: the shaped, counted and run-check candidates among them.
  let covered? ← if covered?.isNone && shaped?.isNone && counted?.isNone && run?.isNone &&
      moduleCosts?.isNone && contractModuleCosts?.isNone && callee && line &&
      CoveredRoute.takesCases evaluation index then
      (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredRoute.certify?
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
        { f, evaluation, members := (Module.members? evaluation index true).getD [index], recordE,
          evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
        refinesName (cases := true)) : DecisionM _)
    else pure covered?
  -- The run-check route for a body of object `cases` (`RunCheck.certify?` with `cases`) that the
  -- routes above do not take: with `runCases`, in the environment before the shaped route
  -- (without the declarations of a shaped attempt); without it, `runCasesSeen` is set.
  let runCasesCandidate ← if run?.isNone && shaped?.isNone && covered?.isNone &&
      counted?.isNone && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone &&
      code matches .cases .. then runCandidateWith true
    else pure false
  if runCasesCandidate && !runCases then runCasesSeen.set true
  let run? ← if runCasesCandidate && runCases then (do shapedState.restore; runRoute true)
    else pure run?
  -- The tagged call route (`TaggedCall.certify?`) for a body that begins with a call of a member
  -- of its module whose body begins with object `cases`, which the routes above do not take: with
  -- `runCases`, in the environment before the shaped route; without it, `runCasesSeen` is set.
  let taggedCallCandidate := run?.isNone && shaped?.isNone && covered?.isNone &&
    counted?.isNone && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone &&
    TaggedCall.candidate evaluation index code
  if taggedCallCandidate && !runCases then runCasesSeen.set true
  let taggedRun? ← if taggedCallCandidate && runCases then (do
      shapedState.restore; (TaggedCall.certify? runHooks runContext : DecisionM _))
    else pure none
  let run? := taggedRun? <|> run?
  if let some reason := taggedRejection? then
    if run?.isNone && moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone &&
        covered?.isNone && shaped?.isNone then
      reject "G (residual)" reason
  if (shapedCandidate?.isSome || wrapperCandidate?.isSome) && shaped?.isNone && covered?.isNone &&
      run?.isNone then
    reject "I (instantiation)" "shaped: the kernel rejects the shaped validator on the body"
  -- A body evaluated under the inline-closure header for the counted route that neither the route
  -- nor the covered route takes is rejected, and `certifyRecordedCostingWithMembers` decides it again under
  -- `Config.lp64`.
  if countedHeader && counted?.isNone && covered?.isNone && taggedRun?.isNone then
    reject "I (instantiation)" "counted: the kernel rejects the counted validator on the bodies \
      of the module at the inline-closure header"
  -- So is a candidate of the run-check route that the route does not take.
  if runHeader && run?.isNone && covered?.isNone then
    reject "I (instantiation)" "run check: the kernel rejects the run check on the body at the \
      inline-closure header"
  if (coveredHeader || coveredCases) && covered?.isNone then
    reject "I (instantiation)" "covered: the kernel rejects the covered check on the bodies of \
      the module at the inline-closure header"
  -- The array module route (`ArrayModule.certify`), for a module of several declarations of the
  -- line route whose bodies call the operations of `Source.Model.ArrayOp`
  -- (`ArrayModule.candidate`), when no route above takes the body; at the inline-closure header
  -- when `arrayModuleHeader` holds; at header rows over the function map linked with them. The
  -- kernel checks its theorems under the limit `recordingRecDepth`.
  let arrayModuleCosts? ← match if callee && line && (!inline || arrayModuleHeader) && !filtered &&
      moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone && run?.isNone &&
      covered?.isNone && shaped?.isNone then
      Module.members? evaluation index (Module.callsItself evaluation index) else none with
    | some members =>
      if ArrayModule.candidate evaluation members then
        let attempt : TermElabM (Option (Array (Name × Nat) × Bool × String × Bool)) := do
          tryFresh (some <$> withOptions (maxRecDepth.set · recordingRecDepth)
              (ArrayModule.certify hooks (ArrayModule.withHeaders
                { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
                  checksE := mkConst checksName, evaluationBits,
                  evaluationBitsEq := evaluationBits_eq } headers linksName linkedE)
                arrayModuleHeader recording.internalized.declarations)) fun error => do
            stepFails (ns.str "array module route") error
            pure none
        (attempt : DecisionM _)
      else pure none
    | none => pure none
  return { moduleCosts?, contractModuleAttempt?, counted?, run?, covered?, shaped?, arrayModuleCosts? }

/-- The progress of the decision with the claim of the first route of `attempts` that takes the body; none
when no route takes it. -/
def Attempts.record? (attempts : Attempts) (stated : Stated) (progress : Progress) :
    DecisionM (Option Progress) := do
  let { moduleCosts?, contractModuleAttempt?, counted?, run?, covered?, shaped?,
        arrayModuleCosts? } := attempts
  let contractModuleCosts? := contractModuleAttempt?.bind Except.toOption
  let { f, ns, flags, code, parameters, refinesName, totalName, .. } := stated
  let { arrayModuleHeader, .. } := flags
  let push := stated.push
  let mut { kernelHeartbeats, mark, contractRoute, arrayRoute, total?, totalReason?, totalScope?,
            totalKernel, .. } := progress
  if let some costs := moduleCosts? then
    kernelHeartbeats := kernelHeartbeats ++ costs.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "module" (costs.toList.map (·.1))
      { heartbeats := costs.foldl (· + ·.2) 0 })
    mark ← Mark.now
  else if let some costs := contractModuleCosts? then
    -- The contract module route: `ContractModuleCallRefines`, compiler IR → C refinement under the contract
    -- scope (the fragment `contract`).
    kernelHeartbeats := kernelHeartbeats ++ costs.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "contract module" (costs.toList.map (·.1))
      { heartbeats := costs.foldl (· + ·.2) 0 })
    mark ← Mark.now
    contractRoute := true
    if totalReason?.isNone then
      totalReason? := some <|
        ContractModule.totalReason (← getEnv) ns refinesName
  else if let some outcome := counted? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "counted" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    if totalReason?.isNone then
      let attempt : TermElabM (Option (KernelCost × TotalScope)) :=
        tryFresh (do
          let some t ← retainedTotal? f ns parameters code | return none
          let doc := s!"Every represented call of `{f}` on the checked input tree returns its Lean \
            result in {t.scope.runtime.text}. Erased parameters use tagged zero. The result image is \
            read from the final memory after the increment."
          return some (← addTheorem totalName t.type t.value doc, t.scope))
          fun error => do
            if error.isInterrupt || error.isRuntime then throw error
            claimFails totalName error
            pure none
      if let some (cost, scope) ← attempt then
        total? := some totalName
        totalScope? := some scope
        totalKernel := cost
        kernelHeartbeats := kernelHeartbeats.push ("total", cost.heartbeats)
        push (← StepCost.since mark "total" [totalName] cost)
        mark ← Mark.now
    if total?.isNone then
      totalReason? := some s!"the counted route states no total; \
        {Counted.countedName refinesName outcome.theorems} has the premise {outcome.premise}"
  else if let some outcome := run? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "run check" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the run-check route states no total; {refinesName} has the \
      premise {RunCheck.premise outcome.headroom outcome.statics outcome.onces outcome.tagged}"
  else if let some outcome := covered? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "covered" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the covered route states no total; {refinesName} has the premise \
      {outcome.premise}"
  else if let some outcome := shaped? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "shaped" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some (outcome.totalReason refinesName)
  else if let some (costs, countedModule, note, staticModule) := arrayModuleCosts? then
    -- The array module route: `ArrayModuleCallRefines`, or `CountedArrayModuleCallRefines` when
    -- it is counted, compiler IR → C refinement with no `total` (the fragment `array`).
    kernelHeartbeats := kernelHeartbeats ++ costs.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "array module" (costs.toList.map (·.1))
      { heartbeats := costs.foldl (· + ·.2) 0 })
    mark ← Mark.now
    arrayRoute := true
    totalReason? := some s!"the array module route{if arrayModuleHeader then
        " at the inline-closure header" else ""} states no total; {refinesName} holds at the \
      source model with the `Array` calls under the calls of the module{if countedModule &&
          staticModule then
        s!", the array tie and the counts (`EndToEnd.CountedArrayStaticModuleCallRefines`), with \
          the premise that the caller world places the statics {ns ++ `statics} \
          (StaticValues.PlacedAt)"
        else if countedModule then
        s!", the array tie and the counts (`EndToEnd.{if arrayModuleHeader then "Header" else ""}\
          CountedArrayModuleCallRefines`)"
        else if staticModule then s!" and the array tie (`EndToEnd.ArrayStaticModuleCallRefines`), \
          with the premise that the caller world places the statics {ns ++ `statics} \
          (StaticValues.PlacedAt)"
        else s!" and the array tie (`EndToEnd.{if arrayModuleHeader then "Header" else ""}\
          ArrayModuleCallRefines`)"}, whose `Array.push` steps only in place (count one, \
      size < capacity){note}"
  else return none
  return some { progress with
    kernelHeartbeats, mark, contractRoute, arrayRoute, total?, totalReason?, totalScope?, totalKernel }

end CertiLean.Tactic.Certify.Verdict
