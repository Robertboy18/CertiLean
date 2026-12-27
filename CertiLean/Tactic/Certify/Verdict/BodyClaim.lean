/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Ground.Caller
public import CertiLean.Tactic.Certify.Contract.Cells
public import CertiLean.Tactic.Certify.Contract.Shaped
public import CertiLean.Tactic.Certify.DropsInitialClaim
public import CertiLean.Tactic.Certify.Verdict.Refines
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The claim of the callee and line routes

`bodyClaim` states `f.certified.refines` over the body certificate of `bodyReady` (`Verdict.Body`): the claim
of the ground, once, array, table or contract route that certified the body, or `EndToEnd.CallRefines`. It is
meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- Apply the same checked body at the headed digit table of each caller.
The entry, contract layer and final tie all use this particular table. -/
private def arithmeticDigits (header nat : Bool) (ns : Name)
    (program function declaration code : Expr) (args selection : Array Expr) (line : Expr) :
    MetaM KernelCost := do
  let (claim, proof) := if nat then
      (if header then ``HeaderNatArithDigits else ``NatArithDigits,
        ``Closing.Input.CalleeEntryReady.natArithCallAtRoute)
    else
      (if header then ``HeaderIntArithDigits else ``IntArithDigits,
        ``Closing.Input.CalleeEntryReady.intArithCallAtRoute)
  let type := mkApp4 (mkConst claim) program function declaration code
  let value ← forallBoundedTelescope type (some 5) fun xs _ => do
    let #[entry, runtime, data, layer, calls] := xs | throwError "expected an arithmetic claim"
    let scalar ← mkAppM ``CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.isScalar #[data]
    let ids ← ContractOnce.arithmeticIds header program
    let general := mkAppN (mkConst proof) (args ++ #[runtime, ids, scalar] ++ selection)
    let digits := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.BlockAllocation.digits) entry
    let ghost := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.DigitTable.ghost) digits
    let route := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost.digitsRoute) entry
    let ready := mkApp2 (mkConst (ns ++ `body_at_runtime)) runtime data
    let excluded := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
    mkLambdaFVars xs (mkAppN general #[entry, ghost, route, layer, calls, ready, excluded, line])
  addTheorem (ns ++ `refines_digits) type value
    "The Clight function refines the source body at the caller's digit table for any runtime meeting the arithmetic contracts."

/-- Keep the startup theorem and also certify calls after allocation of the caller's
objects. For a result that already describes the static values, recover the simpler
placement proof from the same checked body and table. -/
private def groundCaller? (stated : Stated) (ready : BodyReady) (staticsE : Expr)
    (statics : Array (Name × String)) : TermElabM (Option (Name × KernelCost)) := do
  let { inputE, programE, functionE, paramsE, codeE, parameters, ns, refinesName, .. } := stated
  unless parameters.any fun p => p.type == ImpureType.object || p.type == ImpureType.tobject do
    return none
  attemptOr (do
    let body := mkConst (ns ++ `body_ready)
    let initial ← if (← getConstInfo refinesName).type.isAppOf ``GroundInitialRefines then
        pure (mkConst refinesName)
      else do
        let (_, proof) ← Statics.initialClaim inputE ready.entryReadyE ready.calleeBodyE
          staticsE body programE functionE paramsE codeE statics
        pure proof
    let (_, general) ← Statics.refinesClaim inputE ready.entryReadyE ready.calleeBodyE
      staticsE body programE functionE paramsE codeE true
    let args := #[programE, staticsE, functionE, paramsE, codeE]
    let name := ns ++ `refines_caller
    let kernel ← addTheorem name (mkAppN (mkConst ``GroundCallerRefines) args)
      (mkAppN (mkConst ``GroundInitialRefines.caller) (args ++ #[initial, general]))
      s!"Refinement of `{stated.f}` after caller allocations. The allocation extends the \
        program's world and the memory keeps the initialized blocks. Fresh blocks can hold \
        arbitrary caller objects. The original startup claim is `{refinesName}`."
    return some (name, kernel)) fun error => do
      claimFails (ns ++ `refines_caller) error
      return none

/-- The claim `f.certified.refines` over the body certificate `ready`, with the reason for no `total` that its
route has. -/
def bodyClaim (stated : Stated) (ready : BodyReady) (progress : Progress) : DecisionM Progress := do
    let { f, ns, recording, recordE, flags, evaluation, index, code, line, inputE, readyName, programE,
          functionE, paramsE, codeE, headers, linksName, linkedE, refinesName, .. } := stated
    let { arrayHeader, contractHeader, .. } := flags
    let { kernel, entryReadyE, calleeBodyE, namesNodupE, contractSlices?, contractNatToInt,
          contractNatArith, contractIntArith, contractCounted, contractNatAbs, contractCovered,
          contractCells?, contractWarmReason?, arrayExternals?, tableProof?, arrayCounted,
          contractArray? } := ready
    let push := stated.push
    let moduleContext := stated.moduleContext
    let recordName := ns ++ `record
    let bodyReadyName := ns ++ `body_ready
    let mut { kernelHeartbeats, mark, arrayRoute, totalReason?, routeTyped?, groundFallback?,
              .. } := progress
    let { groundStatics?, onceRead?, .. } := progress
    kernelHeartbeats := kernelHeartbeats.push ("body_ready", kernel.heartbeats)
    push (← StepCost.since mark "body_ready" [bodyReadyName] kernel)
    mark ← Mark.now
    -- The contract route: `ContractCallRefines`, compiler IR → C refinement under the contract scope (the
    -- fragment `contract`, its own sub-column of the scoreboard).
    if let some (staticsE, statics, headerCalls?) := groundStatics? then
      -- The claims at the initial memory of the program or from every caller world that places
      -- the statics (`Verdict.groundRefines`).
      let (kernel, fallback?, reason) ← Verdict.groundRefines evaluation statics headerCalls? ns
        inputE entryReadyE calleeBodyE staticsE bodyReadyName programE functionE paramsE codeE f
        refinesName recordE recording code recordName
      groundFallback? := fallback?
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      if fallback?.isNone then
        if let some (name, cost) ← groundCaller? stated ready staticsE statics then
          routeTyped? := some name
          kernelHeartbeats := kernelHeartbeats.push ("refines_caller", cost.heartbeats)
          push (← StepCost.since mark "caller" [name] cost)
          mark ← Mark.now
      totalReason? := some reason
    else if let some (names, kernel, cold, staticsName?, counted) := onceRead? then
      -- The once route: its claim, `OnceCallRefines`, was added with its body (compiler IR → C refinement under the
      -- premise `OnceStatics.Warm` of the caller world; `WarmCallRefines` under
      -- `StaticValues.Placed` too at the ground statics `staticsName?`, `StaticValues.PlacedAt`
      -- when one has a scalar IR type), and at scalar once reads
      -- at the head of the body the cold claim `refines_cold` with its body
      -- (`OnceColdCallRefines`, under `OnceInitRefines`; `OnceCellsCallRefines` under
      -- `ObjectInitRefines` at an object once read), which reads every cell of `names`; a
      -- failed attempt at the cold claim is reported with its error in the reason.
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      let mut refinesCold? : Option Name := none
      if let .proved coldKernel := cold then
        refinesCold? := some (ns ++ `refines_cold)
        kernelHeartbeats := kernelHeartbeats.push ("refines_cold", coldKernel.heartbeats)
      totalReason? := some
        (Once.premise refinesName names refinesCold? cold.failure? (staticsName?.map (·.1))
          (staticsName?.any (·.2)) counted (refinesCold?.any (Once.objectCold (← getEnv))))
    else if let some externalsE := arrayExternals? then
      let (kernel, reason) ← Verdict.arrayRefines code paramsE arrayCounted arrayHeader inputE
        entryReadyE calleeBodyE programE namesNodupE externalsE bodyReadyName refinesName functionE
        codeE ns f (Verdict.closedReads evaluation recording code) recordE recording
        (if headers.isEmpty then none
          else some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE))
      totalReason? := some reason
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    else if let some (route, externalsE) := tableProof? then
      let (kernel, reason) ← Verdict.tableRefines evaluation route paramsE inputE entryReadyE calleeBodyE
        programE namesNodupE externalsE bodyReadyName refinesName functionE codeE ns f
      totalReason? := some reason
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    else if let some (linksE, selectionArgs) := contractSlices? then
      let linkedE' := if headers.isEmpty then Calls.externLinksNil
        else Calls.externLinked headers linksE linkedE
      let (claim, claimTheorem) :=
        ContractHeader.claimNames contractHeader contractNatArith contractIntArith contractCounted
          contractNatAbs contractNatToInt
      let lineE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let baseArgs ← inPhase "I (instantiation)"
        (ContractHeader.claimBaseArgs contractHeader contractNatArith programE contractIntArith)
      -- At once reads, the claim is `ContractOnceCallRefines`, under the premise
      -- `OnceStatics.Warm` of the caller world (`ContractOnce.refinesClaim`), and the reason for
      -- no `total` states the premise.
      let kernel ← inPhase "I (instantiation)" <| match contractCells? with
        | some (cellsE, reads) => do
            let (type, value) ← ContractOnce.refinesClaim inputE entryReadyE calleeBodyE linksE
              linkedE' selectionArgs (mkConst bodyReadyName) cellsE programE functionE paramsE
              codeE (intArith := contractIntArith) (header := contractHeader)
            addTheorem refinesName type value
              (ContractOnce.refinesDoc contractNatToInt ns f paramsE.constName! (reads.map (·.name))
                (intArith := contractIntArith) (header := contractHeader))
        | none => if contractCovered then do
            Verdict.addFirstClaim refinesName (← Verdict.coveredRefines ns f inputE entryReadyE
              calleeBodyE linksE linkedE' selectionArgs (mkConst bodyReadyName) programE
              functionE paramsE codeE code (Verdict.closedReads evaluation recording code)
              recording.internalized.declarations)
          else
          addTheorem refinesName
            (mkAppN (mkConst claim) #[programE, functionE, paramsE, codeE])
            (mkAppN (mkConst claimTheorem)
              (#[inputE, entryReadyE, calleeBodyE, linksE, linkedE'] ++ baseArgs ++
                selectionArgs ++
                #[mkConst bodyReadyName, mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name),
                  lineE]))
            (ContractHeader.refinesDoc contractHeader contractNatToInt ns f paramsE.constName!
              contractNatArith contractIntArith contractCounted contractNatAbs)
      if let some (_, reads) := contractCells? then
        totalReason? := some (ContractOnce.premise refinesName (reads.map (·.name)))
      else if let some reason := contractWarmReason? then
        totalReason? := some (← Verdict.warmReasonAt refinesName reason)
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      if (← getEnv).contains (ns ++ `body_at_runtime) then
        let digits ← inPhase "I (instantiation)" (arithmeticDigits contractHeader contractNatArith ns
          programE functionE paramsE codeE #[inputE, entryReadyE, calleeBodyE, linksE, linkedE']
          selectionArgs lineE)
        kernelHeartbeats := kernelHeartbeats.push ("refines_digits", digits.heartbeats)
        push (← StepCost.since mark "refines_digits" [ns ++ `refines_digits] digits)
        mark ← Mark.now
      -- At once reads: the claim from the initial memory with the cells (`ContractCells.add`).
      if let some (_, reads) := contractCells? then
        for (name, heartbeats) in ← ContractCells.add hooks (moduleContext [index]) reads inputE do
          kernelHeartbeats := kernelHeartbeats.push
            ((name.replacePrefix ns .anonymous).toString, heartbeats)
      -- A counted contract claim: its run from every reached memory (`addReached`).
      if contractCells?.isNone && !contractCovered then
        for (name, heartbeats) in ← DropsInitialClaim.addReached hooks refinesName
            (ns ++ `refines_reached) (mkAppN (mkConst claim) #[programE, functionE, paramsE, codeE]) do
          kernelHeartbeats := kernelHeartbeats.push
            ((name.replacePrefix ns .anonymous).toString, heartbeats)
      if contractCovered && contractCells?.isNone then
        if let some (typedName, typed) ← (ContractShaped.typedClaim?
            ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩ f ns refinesName
            ((← ContractShaped.treeParameters? evaluation f).getD []) : DecisionM _) then
          routeTyped? := some typedName
          kernelHeartbeats := kernelHeartbeats ++ typed.map fun (name, heartbeats) =>
            ((name.replacePrefix ns .anonymous).toString, heartbeats)
          push (← StepCost.since mark "typed" (typed.toList.map (·.1))
            { heartbeats := typed.foldl (· + ·.2) 0 })
          mark ← Mark.now
    else if let some (linksE, selectionArgs, externalsE) := contractArray? then
      arrayRoute := true
      let (kernel, reason) ← Verdict.contractArrayRefines (contractHeader || arrayHeader) paramsE
        inputE entryReadyE calleeBodyE programE namesNodupE linksE
        (if headers.isEmpty then Calls.externLinksNil
          else Calls.externLinked headers linksE linkedE)
        selectionArgs externalsE bodyReadyName refinesName functionE codeE ns f
      totalReason? := some reason
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    else
      let kernel ← inPhase "I (instantiation)" <|
        addTheorem refinesName
          (mkAppN (mkConst ``CallRefines) #[programE, functionE, paramsE, codeE])
          (if headers.isEmpty then
            mkAppN (mkConst (if line then ``Closing.Input.LineCalleeReady.callRefines
                else ``Closing.Input.CalleeReady.callRefines))
              #[inputE, mkConst readyName, mkConst bodyReadyName]
          else
            mkAppN (mkConst (if line then ``Closing.Input.LineCalleeReady.callRefines_linked
                else ``Closing.Input.CalleeReady.callRefines_linked))
              #[inputE, mkConst readyName, mkConst linksName,
                Calls.externLinked headers (mkConst linksName) linkedE, mkConst bodyReadyName])
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}` with its calls closed (`EndToEnd.CallRefines`): in the model of the top-half \
            primitives whose calls of the declaration run its body, every terminating run of \
            the body entered with arguments of the parameter types is a `ClightCallRun` of the \
            function in `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` \
            whose result has the generated type of the declaration's result type."
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    return { progress with
      kernelHeartbeats, mark, arrayRoute, totalReason?, routeTyped?, groundFallback? }

end CertiLean.Tactic.Certify.Verdict
