/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Calls
public import CertiLean.EndToEnd.Certify.ArrayClosing
public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.EndToEnd.Certify.ContractArray
public import CertiLean.EndToEnd.Closing.ArrayGroundInitial
public import CertiLean.Tactic.Certify.Array.Header
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.Tactic.Certify.Closure.Route
public import CertiLean.Tactic.Certify.Contract.Module
public import CertiLean.Tactic.Certify.Contract.Once
public import CertiLean.Tactic.Certify.Contract.Shaped
public import CertiLean.Tactic.Certify.Contract.WarmShaped
public import CertiLean.Tactic.Certify.Counted
public import CertiLean.Tactic.Certify.Covered.Contract
public import CertiLean.Tactic.Certify.Covered.ReadRoute
public import CertiLean.Tactic.Certify.Covered.Route
public import CertiLean.Tactic.Certify.Join.Data
public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.Nat.AbsCalls
public import CertiLean.Tactic.Certify.Nat.ArithCalls
public import CertiLean.Tactic.Certify.Nat.Closing
public import CertiLean.Tactic.Certify.Once.InitCalls
public import CertiLean.Tactic.Certify.RunCheck
public import CertiLean.Tactic.Certify.SelfTail
public import CertiLean.Tactic.Certify.Table.Route
public import CertiLean.Tactic.Certify.Total.Option
public import CertiLean.Tactic.Certify.Total.Values
public import CertiLean.Tactic.Certify.Warm.Module
public import CertiLean.Tactic.Certify.Wrapper

/-!
# Steps of the certification decision

The definitions of this module are the steps of the validator, contract, array, once, ground and
total routes of `certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`): each is the body of one
local closure of that decision, and takes the values of the decision that it reads as explicit
parameters, in the order of their first use. They are meta code; they state no theorem of their own:
they add the declarations that the decision documents (`f.certified.holes`, `residual`, `body_ready`,
`statics`, `cells`, `refines`, `total` and the others), and the decision checks them as it checks
its other steps.

The definitions: `addResidual`, `bodyAttempt`, `ground`, `once`, `residualPath`,
`arrayAttempt`, `contractArrayProfile`, `contractArrayDoc`, `contractAttempt`,
`coveredRefines`, `addFirstClaim`, `warmReasonAt`, `Last`, `contractArrayOr`,
`contractArrayRefines`, `totalAttempt`, `moduleAttempt`, `calleeTotalAttempt`.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/--
`let addResidual` of `certifyRecordedCostingWithRoots`: G of the validator route: adds `f.certified.holes`,
the bodies under the holes `holes` of the witness `witnessText`, and `f.certified.residual`, the
obligation that each of them is certified over the generated callee (`CalleeBodyReady`), and returns
the residual.
-/
def addResidual (holesName : Name) (codeType : Expr) (ns : Name) (f : Name)
    (readyOf : Expr → TermElabM Expr) (residualName : Name) (holes : Array Expr)
    (witnessText : String) : TermElabM Expr := do
  addDefinition holesName (mkApp (mkConst ``List [.zero]) codeType)
    (← mkListLit codeType holes.toList)
    s!"The bodies under the holes of the witness `{witnessText}` of the body \
      `{ns ++ `code}` of `{f}`, in order: the nodes the body validator has no case for, or \
      whose check fails, under the profile `BodyProfile.dispatcher`."
  let statement ← withLocalDeclD `hole codeType fun hole => do
    let member ← mkAppM ``Membership.mem #[mkConst holesName, hole]
    withLocalDeclD `member member fun memberFVar => do
      mkForallFVars #[hole, memberFVar] (← readyOf hole)
  addDefinition residualName (mkSort .zero) statement
    s!"The residual obligation of the validator route for `{f}`: every body under a \
      hole of the witness of `{ns ++ `code}` (`{holesName}`) is certified over the \
      generated callee of the declaration (`CalleeBodyReady`), for the program, \
      runtime and primitives of `{ns ++ `body_ready}`."
  pure statement

/--
`let attempt` of `certifyRecordedCostingWithRoots`: I of the validator route: when the search left no
hole (or a closing tactic is given), adds `f.certified.body_ready` from one kernel evaluation of
`BodyModule.validate` under the profile of the input on the witness (`BodyModule.validate_sound`);
returns its kernel cost or the error.
-/
def bodyAttempt (holes : Array Expr) (closeResidual? : Option (MVarId → TermElabM Bool))
    (witness : CompCert.V318.Concrete.Runtime.BodyWitness) (profileE : Expr) (moduleE : Expr)
    (declarations : Expr) (calleeE : Expr) (codeE : Expr) (inputE : Expr) (programE : Expr)
    (runtimeE : Expr) (primitivesE : Expr) (functionsE : Expr) (bodyReadyName : Name) (ns : Name)
    (f : Name) : TermElabM (Except String KernelCost) := do
  try
    unless holes.isEmpty && closeResidual?.isNone do
      throwError "the witness {Body.witnessFormat witness} has holes"
    let witnessE ← Body.witnessExpr witness
    let valid ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validate
      #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
    let validEq ← mkEq valid (mkConst ``Bool.true)
    let type ← mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
      #[mkApp (mkConst ``Closing.Input.programCertificate) inputE, programE, runtimeE,
        mkConst ``EndToEnd.dispatcherIds, declarations, primitivesE, functionsE, calleeE,
        codeE]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId!
      ``CompCert.V318.Concrete.Runtime.BodyModule.validate_sound
      #[← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        validEq]
    let value ← instantiateMVars goal
    .ok <$> addTheorem bodyReadyName type value
      s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of its \
        declaration (`CalleeBodyReady`), for the runtime of the closed theorems \
        `EndToEnd.dispatcher {ns ++ `program}` and the top-half primitives with the \
        partial applications at the arities of the declaration: one kernel evaluation of \
        `BodyModule.validate` under the profile `BodyProfile.dispatcher` on the witness \
        `{Body.witnessFormat witness}` (`BodyModule.validate_sound`)."
  catch error => return .error (← error.toMessageData.toString)

/--
`let ground` of `certifyRecordedCostingWithRoots`: The ground route: adds the ground statics
`f.certified.statics` that the body reads and `f.certified.body_ready` over them (`Statics.bodyReady`),
and returns the statics and the kernel cost; `none`, with the environment restored, when the kernel
rejects either.
-/
def ground (ns : Name) (statics : Array (Name × String)) (f : Name) (inputE : Expr)
    (programE : Expr) (runtimeE : Expr) (declarations : Expr) (primitivesE : Expr) (calleeE : Expr)
    (profileE : Expr) (codeE : Expr) (headerCalls? : Option Statics.HeaderCalls)
    (addResidual : Array Expr → String → TermElabM Expr) (bodyReadyName : Name) (filtered : Bool) :
    TermElabM (Option (Expr × KernelCost)) := do
  attemptOr (limits := false) (do
    let staticsName := ns ++ `statics
    let staticsE ← Statics.staticsExpr statics
    addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
    let (type, value, witnessText) ← Statics.bodyReady
      (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE runtimeE
      declarations primitivesE calleeE profileE (mkConst staticsName) codeE headerCalls?
    discard <| addResidual #[] witnessText
    let kernel ← addTheorem bodyReadyName type value
      (Statics.bodyReadyDoc ns f witnessText headerCalls?.isSome ++
        Module.profileDoc filtered "BodyProfile.dispatcher")
    return some (mkConst staticsName, kernel))
    fun error => do
      stepFails (ns.str "route of the ground statics") error
      return none

/--
`let once` of `certifyRecordedCostingWithRoots`: The once route (`Tactic.Certify.Once`): `none` without
once reads; else the names of the closed terms read, the kernel costs of `body_ready` and `refines`,
the outcome of the cold claim, the statics with whether they are scalar, and whether the body is
counted. After the cold claim and `refines_initial`, `closed` of the closed terms read adds the
claim with no premise (`Once.addNoPremiseClaim`), whose cost the outcome adds; after the cold claim
of an object once read, `closed` of its closed term adds the cold claim at its initializer. At a
body that is a tree of `cases` with no once read at its head, or whose object once read at its head
is followed by other once reads, `cases` adds the claim with no premise at the once reads of its
leaves.
-/
def once (recording : Recording) (evaluation : Evaluation) (code : Code Purity.impure)
    (statics : Array (Name × String)) (ns : Name) (f : Name) (onceHeader : Bool) (inputE : Expr)
    (entryReadyE : Expr) (calleeBodyE : Expr) (programE : Expr) (globalsE : Expr) (runtimeE : Expr)
    (profileE : Expr) (calleeE : Expr) (declarations : Expr) (primitivesE : Expr) (codeE : Expr)
    (headerCalls? : Option Statics.HeaderCalls) (addResidual : Array Expr → String → TermElabM Expr)
    (bodyReadyName : Name) (filtered : Bool) (functionE : Expr) (paramsE : Expr)
    (refinesName : Name) (closed : List Name → TermElabM KernelCost := fun _ => pure {})
    (cases : TermElabM KernelCost := pure {}) :
    TermElabM
    (Option (List Name × KernelCost × KernelCost × Once.ColdOutcome × Option (Name × Bool) × Bool)) :=
    withOptions (maxRecDepth.set · recordingRecDepth) do
  let reads := Once.onceReadsWithin recording evaluation.functions code
  if reads.isEmpty then return none
  let names := reads.map (·.name)
  attemptOr (limits := false) (do
    let staticsName? ← if statics.isEmpty then pure none else do
      let staticsName := ns ++ `statics
      let staticsE ← Statics.staticsExpr statics
      addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
      pure (some staticsName)
    let staticsE? := staticsName?.map mkConst
    let counted := onceHeader || Counted.codeCountedIncs code > 0
    let cellsName := ns ++ `cells
    let cellsE ← Once.cellsE reads
    addDefinition cellsName (← inferType cellsE) cellsE (Once.cellsDoc f names)
    let (onceRuntimeE, onceIdsE, onceProfileE, onceCalleeE) ←
      if onceHeader then
        ContractOnce.countedHeaderAt inputE entryReadyE calleeBodyE programE globalsE
      else do
        pure (runtimeE, mkConst ``EndToEnd.dispatcherIds, ← Once.profileInline inputE profileE,
          calleeE)
    let inline ← Module.inputInline inputE
    let inlineDoc := if onceHeader then "" else Once.inlineDoc inline
    let (type, value, witnessText) ← Once.bodyReady
      (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE onceRuntimeE
      declarations primitivesE onceCalleeE onceProfileE inputE (mkConst cellsName) codeE
      reads headerCalls? staticsE? counted onceIdsE
    discard <| addResidual #[] witnessText
    let (runtimeDoc, profileDoc, idsDoc) := ContractOnce.onceDocAt onceHeader
    let kernel ← addTheorem bodyReadyName type value
      (Once.bodyReadyDoc ns f witnessText runtimeDoc profileDoc
          (linked := headerCalls?.isSome) (statics := staticsE?.isSome)
          (counted := counted) ++ Module.profileDoc filtered profileDoc ++ idsDoc ++ inlineDoc)
    -- A static at a scalar IR type, or a counted body: the claim under
    -- `StaticValues.PlacedAt` (`Statics.scalarValued`).
    let scalar := counted || Statics.scalarValued evaluation.functions statics
    let (claimType, claimValue) ← Once.refinesClaim inputE entryReadyE calleeBodyE
      (mkConst bodyReadyName) (mkConst cellsName) programE functionE paramsE codeE
      headerCalls? staticsE? scalar counted
      (if onceHeader then some (onceRuntimeE, onceIdsE) else none)
    let claimKernel ← addTheorem refinesName claimType claimValue
      (Once.refinesDoc ns f paramsE.constName! names headerCalls?.isSome
        staticsE?.isSome scalar counted (if onceHeader then some runtimeDoc
          else none) ++ idsDoc)
    -- Not applicable (none) at a body with ground statics, at a recording without the
    -- chains of its closed terms (`Recording.isCut`), without a head chain of
    -- scalar once reads or an object once read at its head with no once read after it; an error
    -- of the attempt, also that the heartbeats left do not fit (`needHeartbeats`), is a failure, kept
    -- with its message for the reason (`Once.tryCold`).
    let cold : TermElabM Once.ColdOutcome := Once.tryCold (ns ++ `refines_cold) do
      if staticsE?.isSome || counted then return none
      -- A recording without the chains of its closed terms declares their
      -- initializers without defining them, and the cold claim runs them.
      if recording.isCut then return none
      let (chain, rest, nextE) ← Once.headReads evaluation.functions code codeE
      -- With no scalar read at the head, an object once read there (`Once.headObjectRead?`).
      let object? ← if chain.isEmpty then Once.headObjectRead? evaluation.functions code codeE
        else pure none
      let (rest, nextE) := match object? with
        | some (_, _, objectRest, objectNextE) => (objectRest, objectNextE)
        | none => (rest, nextE)
      -- A body that is a tree of `cases` with no once read at its head, or whose object once
      -- read at its head is followed by other once reads: the claim with no premise at the
      -- once reads of its leaves (`cases`, `Once.addCasesClaim`), whose theorems stay, and no
      -- cold claim.
      if chain.isEmpty && ((object?.isNone && (code matches .cases _)) ||
          (object?.isSome && !(Once.codeReads evaluation.functions rest).isEmpty)) then
        discard cases
        return none
      if (chain.isEmpty && object?.isNone) ||
          !(Once.codeReads evaluation.functions rest).isEmpty then
        return none
      -- The cold claim costs about the kernel time of the body and of the warm claim
      -- again: it is tried only when that fits in the heartbeats left.
      needHeartbeats (2 * 1000 * (kernel.heartbeats + claimKernel.heartbeats))
      let coldRuntimeE := mkApp (mkConst ``EndToEnd.onceColdDispatcher) programE
      let coldCalleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
        #[inputE, entryReadyE, calleeBodyE, programE, coldRuntimeE,
          ← Module.sameInputE inputE programE]
      -- At a filtered input, the cold profile at the header of its certificate too
      -- (`Module.profileAtInput`).
      let coldProfileE ← Once.profileInline inputE (← Module.profileAtInput inputE (mkApp2
        (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceCold)
        programE globalsE))
      let (coldType, coldValue, coldWitness) ← Once.bodyReady
        (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE
        coldRuntimeE declarations primitivesE coldCalleeE coldProfileE inputE
        (← Once.cellsE []) nextE [] headerCalls?
      let coldBodyName := ns ++ `body_ready_cold
      let coldBodyKernel ← addTheorem coldBodyName coldType coldValue
        (Once.bodyReadyDoc ns f coldWitness "EndToEnd.onceColdDispatcher"
          "BodyProfile.onceCold" true headerCalls?.isSome ++
          Module.profileDoc filtered "BodyProfile.onceCold" ++ inlineDoc)
      -- At an object once read, the claim `refines_cold` alone
      -- (`Once.refinesObjectColdClaim`, `OnceCellsCallRefines`).
      if let some (read, letE, _, _) := object? then
        let (type, value) ← Once.refinesObjectColdClaim inputE entryReadyE calleeBodyE nextE
          (mkConst coldBodyName) programE functionE paramsE codeE letE read headerCalls?
        let coldKernel ← addTheorem (ns ++ `refines_cold) type value
          (Once.refinesObjectColdDoc ns f paramsE.constName! read.name headerCalls?.isSome)
        -- The cold claim at the initializer of the closed term, `refines_cold_closed`, when
        -- its body is built from constructors (`closed`).
        let closedKernel ← closed [read.name]
        return some { heartbeats := coldBodyKernel.heartbeats + coldKernel.heartbeats +
                        closedKernel.heartbeats
                      milliseconds := coldBodyKernel.milliseconds + coldKernel.milliseconds +
                        closedKernel.milliseconds }
      let claim (initial? : Option Expr) := Once.refinesColdClaim inputE entryReadyE
        calleeBodyE nextE (mkConst coldBodyName) programE functionE paramsE codeE chain
        headerCalls? (initial? := initial?)
      let (type, value) ← claim none
      let coldKernel ← addTheorem (ns ++ `refines_cold) type value
        (Once.refinesColdDoc ns f paramsE.constName! (chain.map (·.1.name))
          headerCalls?.isSome)
      -- The claim from the initial memory, `refines_initial`, after the cold claim.
      let initialKernel ← Once.addInitialClaim ns
        (Once.refinesInitialDoc ns f paramsE.constName! (chain.map (·.1.name))) coldKernel claim
      -- The claim from the initial memory with no premise, `refines_initial_closed`, when the
      -- call route certifies every initializer (`closed`).
      let closedKernel ← closed (chain.map (·.1.name))
      return some { heartbeats := coldBodyKernel.heartbeats + coldKernel.heartbeats +
                      initialKernel.heartbeats + closedKernel.heartbeats
                    milliseconds := coldBodyKernel.milliseconds +
                      coldKernel.milliseconds + initialKernel.milliseconds +
                      closedKernel.milliseconds }
    return some (names, kernel, claimKernel, ← cold, staticsName?.map (·, scalar),
      counted))
    fun error => do
      stepFails (ns.str "once route") error
      return none

/--
`let residualPath` of `certifyRecordedCostingWithRoots`: G of the validator route after the checked
search: rejects in S when the checked search leaves no hole and there is no closing tactic; else
adds the residual of the holes and proves `f.certified.body_ready` by the closing tactic
(`BodyModule.check_sound_of_holes`), or rejects with the residual when there is none.
-/
def residualPath (checkedHoles : Array Expr) (closeResidual? : Option (MVarId → TermElabM Bool))
    (kernelError : String) (addResidual : Array Expr → String → TermElabM Expr)
    (checkedWitness : CompCert.V318.Concrete.Runtime.BodyWitness) (code : Code Purity.impure)
    (names : List (FVarId × Name)) (leftHoleReason? : Option String) (f : Name)
    (residualName : Name) (profileE : Expr) (moduleE : Expr) (declarations : Expr) (calleeE : Expr)
    (codeE : Expr) (holesName : Name) (readyOf : Expr → TermElabM Expr) (bodyReadyName : Name)
    (ns : Name) : DecisionM KernelCost := do
  if checkedHoles.isEmpty && closeResidual?.isNone then
    reject "S (selection)" s!"callee: the kernel rejects the body validator: \
      {kernelError}"
  -- G
  let residualE ← inPhase "G (residual)"
    (addResidual checkedHoles (toString (Body.witnessFormat checkedWitness)))
  let some closeResidual := closeResidual?
    | let statement ← inPhase "G (residual)" do
          return (← ppExpr residualE).pretty 1000000
      let holeTexts := (checkedWitness.holes code).toArray.map (codeText names)
      let count := if checkedHoles.size == 1 then "1 hole" else
        s!"{checkedHoles.size} holes"
      let left := (leftHoleReason?.map ("; " ++ ·)).getD ""
      throwThe Rejection {
        phase := "G (residual)"
        reason := s!"callee: the body validator leaves {count} in the body of {f} \
          (witness {Body.witnessFormat checkedWitness}): \
          {"; ".intercalate holeTexts.toList}{left}; \
          the residual {residualName} is open: {statement}"
        residual? := some
          { name := residualName, statement,
            witness := toString (Body.witnessFormat checkedWitness),
            holes := holeTexts } }
  let closing : TermElabM (Except String KernelCost) := do
    try
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst residualName)
      unless ← closeResidual goal.mvarId! do
        throwError "the tactic leaves {residualName} open"
      let residualProof ← instantiateMVars goal
      if residualProof.hasMVar then
        throwError "the proof of {residualName} has metavariables"
      let witnessE ← Body.witnessExpr checkedWitness
      let checked ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.check
        #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
      let holesOf ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyWitness.holes
        #[witnessE, codeE]
      let holesEq ← mkExpectedTypeHint (← mkEqRefl holesOf)
        (← mkEq holesOf (mkConst holesName))
      let checkedEq ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        (← mkEq checked (mkConst ``Bool.true))
      let type ← readyOf codeE
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId!
        ``CompCert.V318.Concrete.Runtime.BodyModule.check_sound_of_holes
        #[holesEq, checkedEq, residualProof]
      let value ← instantiateMVars goal
      .ok <$> addTheorem bodyReadyName type value
        s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of \
          its declaration (`CalleeBodyReady`), for the runtime of the closed theorems \
          `EndToEnd.dispatcher {ns ++ `program}` and the top-half primitives with the \
          partial applications at the arities of the declaration: one kernel \
          evaluation of `BodyModule.check` under the profile `BodyProfile.dispatcher` \
          on the witness `{Body.witnessFormat checkedWitness}` and of its holes \
          `{holesName}`, and the proof of the residual `{residualName}` \
          (`BodyModule.check_sound_of_holes`)."
    catch error => return .error (← error.toMessageData.toString)
  match ← closing with
  | .ok kernel => pure kernel
  | .error reason => reject "G (residual)" s!"callee: {reason}"

/-- Prove `ArrayCallees.Externals` in constructor order. The lowered definitions
select a disjunct, and the kernel verifies the full equation for every operation
against the assembled program when the theorem is added. -/
def arrayExternals (evaluation : Evaluation) (programE namesNodupE : Expr) : TermElabM Expr := do
  let calleesE := mkApp2
    (mkConst ``CompCert.V318.Concrete.Runtime.ArrayCallees.ofNodup) programE
    namesNodupE
  let fundefType := mkConst ``CompCert.V318.Clight.Fundef
  let fundefOf (op : Expr) := mkApp3
    (mkConst ``CompCert.V318.Concrete.Runtime.ArrayCallees.fundef) programE calleesE op
  let symbols := Source.Model.ArrayOp.all.map Source.Model.ArrayOp.symbol
  let field (op : Name) (symbol : String) : TermElabM Expr := do
    let fundefE := fundefOf (mkConst op)
    let noneE := mkApp (mkConst ``Option.none [Level.zero]) fundefType
    let someE := mkApp2 (mkConst ``Option.some [Level.zero]) fundefType
      (mkApp (mkConst ``Tactic.Certify.ArrayCall.callee) (mkConst op))
    let isNone ← mkEq fundefE noneE
    let isSome ← mkEq fundefE someE
    if !hasExtern evaluation symbol then
      let proof ← mkExpectedTypeHint (← mkEqRefl noneE) isNone
      return mkApp3 (mkConst ``Or.inl) isNone isSome proof
    let proof ← mkExpectedTypeHint (← mkEqRefl someE) isSome
    return mkApp3 (mkConst ``Or.inr) isNone isSome proof
  -- one field of `ArrayCallees.Externals` per operation, in constructor order
  let some (.inductInfo table) := (← getEnv).find? ``Source.Model.ArrayOp
    | throwError "no table of the array route"
  unless table.ctors.length == symbols.length do throwError "unexpected number of array operations"
  let fields ← (table.ctors.zip symbols).toArray.mapM fun (op, symbol) => field op symbol
  return mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.ArrayCallees.Externals.mk)
    (#[programE, calleesE] ++ fields)

/--
The note `note` of a verdict of the array route on the source step of the operation `op` of
`Source.Model.ArrayOp`, when the proof `externalsE` of `ArrayCallees.Externals`
(`arrayExternals`) proves that the program defines the C function of `op` (its field of `op` is
`Or.inr`); else the empty string.
-/
def operationNote (externalsE : Expr) (op : Name) (note : String) : CoreM String := do
  let some (.inductInfo table) := (← getEnv).find? ``Source.Model.ArrayOp | return ""
  let some i := table.ctors.findIdx? (· == op) | return ""
  return if (externalsE.getAppArgs[2 + i]?).any (·.isAppOf ``Or.inr) then note else ""

/--
The note of a verdict of the array route on the source step of `Array.replicate`: when the proof
`externalsE` of `ArrayCallees.Externals` (`arrayExternals`) proves that the program defines
`lean_mk_array` (its field of `ArrayOp.replicate` is `Or.inr`), the note says that the step takes
a heap element only at 1 to 65,537 copies (`lean_inc_ref_n` of at most `LEAN_RC_INC_MAX`); else it
is empty.
-/
def replicateNote (externalsE : Expr) : CoreM String :=
  operationNote externalsE ``Source.Model.ArrayOp.replicate
    ", and `Array.replicate` steps on a heap element only at 1 to 65,537 copies"

/--
The note of a verdict of the array route on the source step of `Array.pop`: when the proof
`externalsE` of `ArrayCallees.Externals` proves that the program defines `lean_array_pop`, the
note says that the step pops only in place, on an array object with the single-threaded count one
that is empty or whose last element is a scalar; else it is empty.
-/
def popNote (externalsE : Expr) : CoreM String :=
  operationNote externalsE ``Source.Model.ArrayOp.pop
    ", and `Array.pop` steps only in place (count one, empty or a scalar last element)"

/--
The note of a verdict of the array route on the source steps of `Array.swap` and
`Array.swapIfInBounds`: when the proof `externalsE` of `ArrayCallees.Externals` proves that the
program defines `lean_array_fswap`, the note says that the step exchanges the two elements only in
place, on an array object with the single-threaded count one; when it proves that the program
defines `lean_array_swap`, the note says the same of the exchange at two indices below the size;
else it is empty.
-/
def swapNote (externalsE : Expr) : CoreM String :=
  return (← operationNote externalsE ``Source.Model.ArrayOp.swap
      ", and `Array.swap` steps only in place (count one)") ++
    (← operationNote externalsE ``Source.Model.ArrayOp.swapIfInBounds
      ", and `Array.swapIfInBounds` steps in bounds only in place (count one)")

/--
The note of a verdict of the array route on the source step of `Thunk.get`: when the proof
`externalsE` of `ArrayCallees.Externals` proves that the program defines `lean_thunk_get_own`, the
note says that the step reads only a forced thunk; else it is empty.
-/
def thunkGetNote (externalsE : Expr) : CoreM String :=
  operationNote externalsE ``Source.Model.ArrayOp.thunkGet
    ", and `Thunk.get` steps only on a forced thunk"

/-- `hole` is a `let` of a read of one of the ground statics `statics` (an application of its name):
a hole of the search without the statics that the array route searches with them. -/
def arrayStaticHole (statics : Array (Name × String)) : Code .impure → Bool
  | .let declaration _ => match declaration.value with
    | .fap name _ => statics.any (·.1 == name)
    | _ => false
  | _ => false

/-- The ground statics of the array route at the body `code`: the statics that `code` reads
(`Statics.staticReads`) closed under the fields of their constructor statics
(`Statics.closeReads`) at the declarations of the recording `recording`, by the function table of
`evaluation`. -/
def closedReads (evaluation : Evaluation) (recording : Recording) (code : Code Purity.impure) :
    Array (Name × String) :=
  Statics.closeReads evaluation.functions recording.internalized.declarations
    (Statics.staticReads evaluation.functions code)

/--
`let arrayAttempt` of `certifyRecordedCostingWithRoots`: The array route (`EndToEnd.arrayRuntime`):
`none` when the holes are not all calls of the array operations (`arrayRouteHole`) or reads of the
ground statics of the body (`arrayStaticHole`), the body has once reads, header rows together
with ground statics, the inline-closure header or a standalone table, or it has ground statics
and calls no operation of the table (`ArrayHeader.callsArray`); else
`body_ready` under `BodyProfile.array` at every ghost, the proof of `ArrayCallees.Externals` and
whether the route is counted, or the error. The ground statics `statics` are those of
`closedReads evaluation recording code`: the statics the body reads and the closed terms that the
fields of their constructor statics name. At these statics the body is searched
with the table `f.certified.statics` (`BodyModule.mk targets statics []`), which must pass the
kernel's check `Closing.Input.staticTableCheck`, and `body_ready` is `CalleeBodyReadyAt` at the
table and `counted = false`; such a body is not counted, and when the route does not take it, it
keeps the residual of the body validator (`none`), as before the route took such bodies. The route
is counted at a body with count steps (`countedLine`) and at a program that defines the C function
of an owned operation (`ArrayCall.OwnedDefined`, decided by the kernel's reduction of
`ArrayCall.definesOps ArrayCall.ownedOp`), whose calls write the count of the element. At the
inline-closure header (`header`, `ArrayHeader.candidate`) the runtime is
`EndToEnd.headerArrayRuntime`, the profile `BodyProfile.headerArray`, which takes the projections,
and the projection identifiers those of the generated-main inline header; there the holes may be
any node (the projections the search under the profile of the dispatcher leaves among them).
When `table?` is set, the holes all call one table. We check the body under its profile at each
ghost, verify the program's definitions and keep the selected table with the proof.
At header rows (`headers`) the body is searched over the function map linked with them (`functionsE`,
`Closing.Input.linkedFunctions`), and a body that the route does not take keeps the residual of the
body validator (`none`).
-/
def arrayAttempt (closeResidual? : Option (MVarId → TermElabM Bool)) (checkedHoles : Array Expr)
    (headers : List Calls.HeaderNode) (evaluation : Evaluation) (recording : Recording)
    (cellReads : List Once.Read)
    (contractHeader : Bool) (holes : List (Code Purity.impure)) (countedLine : Bool)
    (declaration : Decl Purity.impure) (code : Code Purity.impure) (inputE : Expr) (programE : Expr)
    (entryReadyE : Expr) (calleeBodyE : Expr) (globalsE : Expr) (namesNodupE : Expr)
    (context : Body.SearchContext) (codeE : Expr) (names : List (FVarId × Name)) (moduleE : Expr)
    (declarations : Expr) (primitivesE : Expr) (functionsE : Expr)
    (addResidual : Array Expr → String → TermElabM Expr) (bodyReadyName : Name) (ns : Name)
    (f : Name) (filtered : Bool) (header : Bool := false) (table? : Option TableRoute := none) :
    TermElabM (Option (Except String (KernelCost × Expr × Bool))) := do
  let statics := closedReads evaluation recording code
  let standalone := table?.isSome
  -- Only propose the release proof for unlinked bodies with owned drops.
  -- The kernel repeats this check when constructing the refinement theorem.
  let drops := !standalone && headers.isEmpty && statics.isEmpty &&
    ArrayHeader.callsArray code && !(CompCert.V318.Concrete.Runtime.countedDecIds code).isEmpty &&
    CompCert.V318.Concrete.Runtime.readDropModuleCheckWith true true [declaration] (code.size + 1)
  unless closeResidual?.isNone && !checkedHoles.isEmpty &&
      (headers.isEmpty || !standalone && !header && statics.isEmpty) &&
      (statics.isEmpty || !standalone && !header && !countedLine && ArrayHeader.callsArray code) &&
      cellReads.isEmpty && !contractHeader &&
      (standalone || holes.all (fun hole => header || arrayRouteHole hole ||
        arrayStaticHole statics hole || drops && (hole matches .dec ..) ||
        (countedLine || drops) && ContractHeader.countStep hole)) &&
      (CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code ||
        !standalone && countedLine || drops) do
    return none
  attemptOr (limits := false) (do
    let counted ← if standalone then pure false else do
      pure (drops || countedLine || (← Body.kernelTrue (mkApp2
        (mkConst ``Tactic.Certify.ArrayCall.definesOps)
        (mkConst ``Tactic.Certify.ArrayCall.ownedOp) programE)))
    if !statics.isEmpty && counted then
      return none
    -- At ground statics: the table `f.certified.statics`, checked by the kernel.
    let staticsE? ← if statics.isEmpty then pure none else do
      let staticsName := ns ++ `statics
      let staticsE ← Statics.staticsExpr statics
      addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
      unless ← Body.kernelTrue
          (mkApp2 (mkConst ``Closing.Input.staticTableCheck) inputE (mkConst staticsName)) do
        throwError "the statics {staticsName} fail Closing.Input.staticTableCheck"
      pure (some (mkConst staticsName))
    let moduleE := match staticsE? with
      | some staticsE => mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk) programE
          functionsE (moduleE.getAppArgs[2]?.getD moduleE) staticsE
          (mkApp (mkConst ``List.nil [.zero])
            (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) programE))
      | none => moduleE
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
    let sameE ← Module.sameInputE inputE programE
    let ghostType := mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost
    let runtimeName := (table?.map (·.runtime)).getD
      (if header then ``EndToEnd.headerArrayRuntime else ``EndToEnd.arrayRuntime)
    let profileName := (table?.map (·.profile)).getD
      (if header then ``CompCert.V318.Concrete.Runtime.BodyProfile.headerArray
       else ``CompCert.V318.Concrete.Runtime.BodyProfile.array)
    let profileText := s!"BodyProfile.{profileName.getString!}"
    let idsE ← if header then
        mkProjection
          (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
          `projection
      else pure (mkConst ``EndToEnd.dispatcherIds)
    let (type, value, witnessText) ← withLocalDeclD `ghost ghostType fun ghost => do
      let arrayRuntimeE := mkApp2 (mkConst runtimeName) programE ghost
      let arrayCalleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
        #[inputE, entryReadyE, calleeBodyE, programE, arrayRuntimeE, sameE]
      -- At the header the profile is stated at the header of the input's certificate itself.
      let arrayProfileE ← if header then
          pure (mkAppN (mkConst profileName)
            #[inputE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true),
              globalsE, ghost, namesNodupE])
        else
          Module.profileAtInput inputE
            (mkAppN (mkConst profileName) #[programE, globalsE, ghost, namesNodupE])
      let arrayContext := { context with
        profile := arrayProfileE, module := moduleE, callee := arrayCalleeE, checkNodes := true,
        counted, drops }
      let (arrayWitness, arrayHoles) ← (Body.search arrayContext codeE).run #[]
      unless arrayHoles.isEmpty do
        let holeTexts := (arrayWitness.holes code).map (codeText names)
        throwError "the search with node checks under {profileText} leaves \
          {if holeTexts.length == 1 then "1 hole" else s!"{holeTexts.length} holes"} \
          (witness {Body.witnessFormat arrayWitness}): {"; ".intercalate holeTexts}"
      let witnessE ← Body.witnessExpr arrayWitness
      let joinedE ← Body.joinedCallee arrayCalleeE
      let valid ← if drops then
          mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validateAtWith
            #[arrayProfileE, moduleE, declarations, joinedE, toExpr true, toExpr true,
              witnessE, codeE]
        else if counted then
          mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validateAt
            #[arrayProfileE, moduleE, declarations, arrayCalleeE, mkConst ``Bool.true,
              witnessE, codeE]
        else
          mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validate
            #[arrayProfileE, moduleE, declarations, arrayCalleeE, witnessE, codeE]
      let validEq ← mkEq valid (mkConst ``Bool.true)
      let noPointers ← mkListLit
        (← mkAppM ``Prod #[mkConst ``Name, mkConst ``CompCert.V318.Clight.Ident]) []
      let type ← if drops then
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith
            #[certificateE, programE, arrayRuntimeE, idsE, declarations, primitivesE,
              functionsE, joinedE, toExpr true, noPointers,
              ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.cells #[moduleE],
              toExpr false, toExpr true, codeE]
        else if counted || staticsE?.isSome then
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt
            #[certificateE, programE, arrayRuntimeE, idsE,
              declarations, primitivesE, functionsE, arrayCalleeE, toExpr counted,
              staticsE?.getD noPointers, codeE]
        else
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
            #[certificateE, programE, arrayRuntimeE, idsE,
              declarations, primitivesE, functionsE, arrayCalleeE, codeE]
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId!
        (if drops then ``CompCert.V318.Concrete.Runtime.BodyModule.validateAtWith_sound
          else if counted then ``CompCert.V318.Concrete.Runtime.BodyModule.validateAt_sound
          else ``CompCert.V318.Concrete.Runtime.BodyModule.validate_sound)
        #[← mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          validEq]
      let value ← instantiateMVars goal
      return (← mkForallFVars #[ghost] type, ← mkLambdaFVars #[ghost] value,
        toString (Body.witnessFormat arrayWitness))
    let externalsE ← match table? with
      | some table => table.check evaluation inputE programE namesNodupE
      | none => arrayExternals evaluation programE namesNodupE
    discard <| addResidual #[] witnessText
    let kernel ← addTheorem bodyReadyName type value
      (if drops then s!"The body of `{f}` passes `BodyModule.validateAtWith` with reference counts and releases enabled for every ghost."
       else s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of \
        its declaration ({if counted then "`CalleeBodyReadyAt` at `counted = true`"
          else if staticsE?.isSome then s!"`CalleeBodyReadyAt` at the ground statics \
            `{ns ++ `statics}`" else "`CalleeBodyReady`"}), at every ghost `ghost`, for the \
        runtime `EndToEnd.{runtimeName.getString!} \
        {ns ++ `program} ghost` of the {if header then "data runtime layers at the \
        generated-main projection identifiers" else "closed theorems"} with \
        {(table?.map (·.calls)).getD "the calls of the `Array` table"} and the \
        top-half primitives with the partial applications at the arities of the declaration: one \
        kernel \
        evaluation of {if counted then "`BodyModule.validateAt` at `counted = true`"
          else "`BodyModule.validate`"} under the profile `{profileText}` on \
        the witness `{witnessText}` ({if counted then "`BodyModule.validateAt_sound`"
          else "`BodyModule.validate_sound`"})." ++
        (if header then "" else Module.profileDoc filtered profileText))
    return some (.ok (kernel, externalsE, counted)))
    fun error => do
      if !statics.isEmpty || !headers.isEmpty then
        stepFails (ns.str "array route") error
        return none
      return some (.error (← error.toMessageData.toString))

/-- The runtime `EndToEnd.contractArrayRuntime program ghost` and the profile
`BodyProfile.contractArray program globals ghost namesNodup` at the input `inputE`
(`Module.profileAtInput`), at the ghost `MpzGhost.withWord entry entryHeap` of the entry world
`entry` and the entry heap `entryHeap`; at the inline-closure header (`header`, for an input
evaluated with it, which has no filtered input) `EndToEnd.headerContractArrayRuntime program ghost`
and `BodyProfile.headerContractArray input rfl globals ghost namesNodup`. -/
def contractArrayProfile (header : Bool)
    (inputE programE globalsE namesNodupE entry entryHeap : Expr) : MetaM (Expr × Expr) := do
  let ghost := mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost.withWord) entry entryHeap
  if header then
    return (mkApp2 (mkConst ``EndToEnd.headerContractArrayRuntime) programE ghost,
      mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.headerContractArray)
        #[inputE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true),
          globalsE, ghost, namesNodupE])
  return (mkApp2 (mkConst ``EndToEnd.contractArrayRuntime) programE ghost,
    ← Module.profileAtInput inputE
      (mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.contractArray)
        #[programE, globalsE, ghost, namesNodupE]))

/-- The documentation of the theorem `f.certified.body_ready` of the contract route at the reads of
the `Array` table, of the body of `f` in the namespace `ns`, on the witness `witness`, at the
inline-closure header when `header`. -/
def contractArrayDoc (header : Bool) (ns f : Name) (witness : String) : String :=
  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of its declaration \
    (`CalleeBodyReady`) at every entry world `entry` and entry heap `entryHeap`, for the runtime \
    `EndToEnd.{if header then "headerContractArrayRuntime" else "contractArrayRuntime"} \
    {ns ++ `program} (MpzGhost.withWord entry entryHeap)` with \
    the contracts of the registry comparisons, of the `Array` table and of the Nat arithmetic \
    and the top-half primitives with the partial applications at the arities of the declaration \
    (`Closing.Input.contractFunctionsNat`): one kernel evaluation of `BodyModule.validate` \
    with node checks under the profile \
    `BodyProfile.{if header then "headerContractArray" else "contractArray"}` on the witness \
    `{witness}` \
    (`BodyModule.validate_sound`)."

/--
`let contractAttempt` of `certifyRecordedCostingWithRoots`: The contract route: the selections and slices
of the comparisons, of `lean_nat_to_int` and of the Nat or Int arithmetic that the holes call,
and with `natAbs` (with count steps) the lowered `lean_nat_abs` and its program facts
(`Calls.natAbsNode?`), `body_ready` under the contract profile (with the once cells at once reads),
and returns its kernel cost, the links, the selection arguments of the claim and the cells, or the
error. With `array`, the runtime and the profile are those of the contract route at the reads of
the `Array` table (`contractArrayProfile`, at the inline-closure header when `arrayHeader`), whose
search checks each node, the function map is `Closing.Input.contractFunctionsNat` (at the selection
of the Nat arithmetic, empty or not), and the selection arguments end with the selection, the
slices and `noMod` of the Nat arithmetic. With the ground statics `statics` of the body
(`closedReads`), a candidate of `ContractShaped.candidate?` that reads them is taken at the warm
claim at the table `f.certified.statics` of these statics, with no once cell.
-/
def contractAttempt (natToIntNode? : Option Calls.NatToIntNode) (programE : Expr)
    (evaluation : Evaluation) (inputE : Expr) (inline : Bool) (namesNodupE : Expr)
    (natArithNodes : List Calls.NatArithNode) (intArithNodes : List Calls.IntArithNode)
    (headers : List Calls.HeaderNode) (linksName : Name) (countedLine : Bool)
    (cellReads : List Once.Read) (ns : Name) (f : Name) (coveredContract : Bool)
    (entryReadyE : Expr) (calleeBodyE : Expr) (code : Code Purity.impure)
    (addResidual : Array Expr → String → TermElabM Expr) (bodyReadyName : Name)
    (contractHeader : Bool) (globalsE : Expr) (declarations : Expr) (primitivesE : Expr)
    (codeE : Expr) (filtered : Bool) (newShapes : Bool) (natAbs : Bool := false)
    (array : Bool := false) (arrayHeader : Bool := false)
    (statics : Array (Name × String) := #[]) :
    DecisionM (Except String (KernelCost × Expr × Array Expr × Option Expr)) := do
  let natToIntNodes := natToIntNode?.toList
  let (intSelectedE, intSlicedE) ← inPhase "I (instantiation)"
    (Calls.natToIntSelection programE natToIntNode?)
  let nodes ← inPhase "I (instantiation)"
    (Calls.contractNodes evaluation inputE inline)
  let ofNatNodes ← inPhase "I (instantiation)"
    (Calls.ofNatNodes evaluation inputE inline)
  let ofIntNodes ← inPhase "I (instantiation)"
    (Calls.ofIntNodes evaluation inputE inline)
  let (selectedE, idsE, slicesE) ← inPhase "I (instantiation)"
    (Calls.contractSelection nodes programE namesNodupE
      (ofNat := !ofNatNodes.isEmpty || !ofIntNodes.isEmpty || natToIntNode?.isSome ||
        !natArithNodes.isEmpty || !intArithNodes.isEmpty))
  let (ofNatSelectedE, ofNatIdsE, ofNatSlicesE) ← inPhase "I (instantiation)"
    (Calls.ofNatSelection ofNatNodes programE namesNodupE)
  let natAbsNode? ← inPhase "I (instantiation)" do
    if natAbs then Calls.natAbsNode? evaluation inputE namesNodupE inline nodes slicesE
    else pure none
  if natAbs && natAbsNode?.isNone then
    return .error "the lowered file defines no `lean_nat_abs` with the program facts of \
      `NatAbs.Targets` at the LP64 header (`Calls.natAbsNode?`)"
  let (ofIntSelectedE, ofIntIdsE, scalarToInt64E, ofIntSlicesE) ←
    inPhase "I (instantiation)" (Calls.ofIntSelection ofIntNodes programE namesNodupE)
  let linksE := if headers.isEmpty then
      mkApp (mkConst ``List.nil [0]) Calls.linkType
    else mkConst linksName
  -- No `ofBitVec` conversion: the counted route takes a body that calls one.
  let (ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE, ofBitVecSlicesE) ←
    inPhase "I (instantiation)" (Calls.noOfBitVecSelection programE)
  let selectionE := mkAppN (mkConst ``Closing.ContractSelection.mk)
    #[selectedE, idsE, ofNatSelectedE, ofNatIdsE, ofIntSelectedE, ofIntIdsE,
      scalarToInt64E, ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE]
  let (natSelectedE, natSlicedE) ← inPhase "I (instantiation)"
    (Calls.natArithSelection inputE natArithNodes)
  let (arithSelectedE, arithSlicedE) ← inPhase "I (instantiation)"
    (Calls.intArithSelection inputE intArithNodes (core := countedLine))
  let contractFunctionsE := if natAbsNode?.isSome then
      mkAppN (mkConst ``Closing.Input.contractFunctionsNatAbs)
        #[inputE, linksE, selectionE, Calls.natToIntIdsE, arithSelectedE,
          mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatAbs.lp64Identifiers, intSelectedE]
    else if array || !natArithNodes.isEmpty then
      mkAppN (mkConst ``Closing.Input.contractFunctionsNat)
        #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE]
    else if !intArithNodes.isEmpty then
      mkAppN (mkConst ``Closing.Input.contractFunctionsInt)
        #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE]
    else mkAppN (mkConst ``Closing.Input.contractFunctionsTied)
      #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE]
  -- At once reads: the table `f.certified.cells` of the reads, the function map without
  -- the names of the cells (`Closing.Input.contractCellFunctions`, with the functions
  -- of the selected `Int` arithmetic as its further map) and the once targets of the
  -- reads (`Once.targetE`).
  let cellsE? : Option Expr ← if cellReads.isEmpty then pure none else do
    let cellsName := ns ++ `cells
    let cellsE ← Once.cellsE cellReads
    addDefinition cellsName (← inferType cellsE) cellsE
      (Once.cellsDoc f (cellReads.map (·.name)))
    pure (some (mkConst cellsName))
  -- For a candidate of `ContractShaped.candidate?` (`shapedTail`): `ContractShaped.functionsE`, or
  -- with self calls outside tail position (`shapedSelf`), `ContractShaped.memberFunctionsE`, or
  -- at once reads or ground statics (`warm`) `ContractShaped.warmFunctionsE` at the statics
  -- `f.certified.statics` (`Statics.staticsExpr`) and the cells.
  let shaped? ← if coveredContract then inPhase "I (instantiation)" do
      match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition =>
        ContractShaped.candidate? definition.declaration (cellReads.map (·.name)).toArray
          (statics.map (·.1))
      | none => pure none
    else pure none
  let shapedTail := shaped?.isSome
  let pointType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkConst ``CompCert.V318.Clight.Ident)
  let staticsE? : Option Expr ← if shapedTail && !statics.isEmpty then do
      let staticsName := ns ++ `statics
      let staticsE ← Statics.staticsExpr statics
      addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
      pure (some (mkConst staticsName))
    else pure none
  let warm := cellsE?.isSome || staticsE?.isSome
  let warmStaticsE := staticsE?.getD (mkApp (mkConst ``List.nil [.zero]) pointType)
  let warmCellsE ← match cellsE? with
    | some cellsE => pure cellsE
    | none => Once.cellsE []
  let shapedSelf := shaped?.any (·.selfCalls) && !warm
  let functionsE ← if shapedSelf then
      ContractShaped.memberFunctionsE inputE linksE selectionE intSelectedE Calls.natToIntIdsE
    else if shapedTail && warm then
      ContractShaped.warmFunctionsE inputE linksE selectionE Calls.natToIntIdsE warmStaticsE
        warmCellsE
    else if shapedTail && cellsE?.isNone then
      ContractShaped.functionsE inputE linksE selectionE intSelectedE Calls.natToIntIdsE
    else pure <| match cellsE? with
    | some cellsE => mkAppN (mkConst ``Closing.Input.contractCellFunctions)
        #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE,
          if !intArithNodes.isEmpty then
            mkApp (mkConst ``Tactic.Header.IntArithRun.selectedFunctions) arithSelectedE
          else mkLambda `_ .default (mkConst ``Name)
            (mkApp (mkConst ``Option.none [Level.zero])
              (mkConst ``CompCert.V318.Clight.Function)),
          cellsE]
    | none => contractFunctionsE
  -- With `shapedSelf`, the target of the declaration itself first (`Module.memberTargets`).
  let ownTargets ← if shapedSelf then
      Module.memberTargets
        #[{ name := f, input := inputE, ready := entryReadyE, bodyReady := .anonymous }]
        functionsE namesNodupE
    else pure fun _ => []
  let targets := ownTargets programE ++ headers.map (·.target programE functionsE namesNodupE) ++
    nodes.flatMap (·.targets programE functionsE namesNodupE) ++
    ofNatNodes.flatMap (·.targets programE functionsE namesNodupE) ++
    ofIntNodes.flatMap (·.targets programE functionsE namesNodupE) ++
    natToIntNodes.flatMap (·.targets programE functionsE namesNodupE) ++
    natArithNodes.flatMap (·.targets programE functionsE namesNodupE) ++
    intArithNodes.flatMap (·.targets programE functionsE namesNodupE) ++
    natAbsNode?.toList.flatMap (·.targets programE functionsE namesNodupE)
  let targetNames := ((if shapedSelf then [some f] else []) ++
    headers.map (fun header => some header.row.function) ++
    (nodes.flatMap fun node => node.names.map some) ++
    (ofNatNodes.flatMap fun node => node.names.map some) ++
    (ofIntNodes.flatMap fun node => node.names.map some) ++
    (natToIntNodes.flatMap fun _ => Calls.natToIntNames.map some) ++
    (natArithNodes.flatMap fun node =>
      (Calls.natArithNames node.kind).map some) ++
    (intArithNodes.flatMap fun node =>
      (Calls.intArithNames node.kind).map some) ++
    (natAbsNode?.toList.flatMap fun _ => Calls.natAbsNames.map some)).toArray
  -- Before a covered run: `f.certified.body_ready` is the check of
  -- `CoveredContract.bodyReady` at the call table of the targets, which the selection
  -- arguments carry last, with `Int.ofNat` not selected. For a candidate of
  -- `ContractShaped.candidate?` (`shapedTail`), without `Int.ofNat`, the `Nat` or `Int` arithmetic
  -- and once reads:
  -- `f.certified.shapes` of `ContractShaped.shapesE` and the check of `ContractShaped.bodyReady`
  -- at that table, whose signature and witness the selection arguments carry after it. With once
  -- reads and no self call outside tail position: the check of `ContractShaped.warmBodyReady` at
  -- the table with the once targets of the reads, with the cells last.
  if coveredContract then
    let moduleE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets)
      programE functionsE (← mkListLit
        (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget) programE
          functionsE) targets)
    let slicedE := mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
      #[selectionE, programE, slicesE, ofNatSlicesE, ofIntSlicesE, ofBitVecSlicesE]
    if let some candidate := shaped? then
      unless natToIntNode?.isNone && natAbsNode?.isNone && natArithNodes.isEmpty &&
          intArithNodes.isEmpty do
        return .error "the counted shaped body of the contract route calls `Int.ofNat` or the \
          `Nat` or `Int` arithmetic"
      if warm && candidate.selfCalls then
        return .error s!"the counted shaped body of the contract route reads \
          {if cellsE?.isSome then "once cells" else "ground statics"} and calls itself outside \
          tail position"
      let shapesName := ns ++ `shapes
      addDefinition shapesName ContractShaped.shapesType
        (← inPhase "I (instantiation)" (ContractShaped.shapesE candidate))
        (ContractShaped.shapesDoc f candidate)
      if warm then
        let onceTargetsE ← inPhase "I (instantiation)" do
          mkListLit (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) programE)
            (← (cellReads.mapM (Once.targetE inputE) : MetaM (List Expr)))
        let moduleE := mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk) programE
          functionsE (← mkListLit
            (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget) programE
              functionsE) targets) warmStaticsE onceTargetsE
        let (signatureE, type, value, witnessE, text) ← inPhase "I (instantiation)" do
          let signatureE ← ContractShaped.signatureE (mkConst shapesName)
          let (type, value, witnessE, text) ← ContractShaped.warmBodyReady
            (SelfTail.tailCall f code) inputE entryReadyE
            calleeBodyE signatureE moduleE warmStaticsE warmCellsE targetNames
            (cellReads.map (·.name)).toArray
            (candidate.trees.map (·.1) ++ candidate.objectShapes.map (·.1)) f code
          pure (signatureE, type, value, witnessE, text)
        discard <| inPhase "G (residual)" (addResidual #[] (toString text))
        let kernel ← inPhase "K (kernel evaluation)"
          (addTheorem bodyReadyName type value
            (ContractShaped.warmBodyReadyDoc (SelfTail.tailCall f code) ns f text
              (statics := staticsE?.isSome) (cells := cellsE?.isSome)))
        return .ok (kernel, linksE,
          #[selectionE, slicedE, Calls.natToIntIdsE, moduleE, signatureE, witnessE, warmCellsE,
            warmStaticsE], none)
      let (signatureE, type, value, witnessE, text) ← inPhase "I (instantiation)" do
        let signatureE ← ContractShaped.signatureE (mkConst shapesName)
        let (type, value, witnessE, text) ← ContractShaped.bodyReady inputE entryReadyE
          calleeBodyE signatureE moduleE targetNames
          (candidate.trees.map (·.1) ++ candidate.objectShapes.map (·.1)) f code
        pure (signatureE, type, value, witnessE, text)
      discard <| inPhase "G (residual)" (addResidual #[] (toString text))
      let kernel ← inPhase "K (kernel evaluation)"
        (addTheorem bodyReadyName type value
          (ContractShaped.bodyReadyDoc ns f text (selfCalls := candidate.selfCalls)))
      return .ok (kernel, linksE,
        #[selectionE, slicedE, Calls.natToIntIdsE, moduleE, signatureE, witnessE], none)
    let (type, value) ← inPhase "I (instantiation)"
      (CoveredContract.bodyReady inputE entryReadyE calleeBodyE moduleE code)
    discard <| inPhase "G (residual)" (addResidual #[] "checkCoveredContract")
    let kernel ← inPhase "K (kernel evaluation)"
      (addTheorem bodyReadyName type value (CoveredContract.bodyReadyDoc ns f))
    return .ok (kernel, linksE, #[selectionE, slicedE, Calls.natToIntIdsE, moduleE],
      none)
  let contractReady : MetaM (Except String (Expr × Expr × String)) :=
    ContractOnce.bodyReady contractHeader inputE programE globalsE entryReadyE
      calleeBodyE declarations primitivesE functionsE codeE targets targetNames
      (cellsE?.map (·, cellReads)) (natArith := !natArithNodes.isEmpty)
      (intArith := !intArithNodes.isEmpty) (counted := countedLine)
      (natAbs := natAbsNode?.isSome)
      (runtimeProfile? := if array then
          some (contractArrayProfile arrayHeader inputE programE globalsE namesNodupE)
        else none)
  match ← contractReady with
  | .ok (type, value, witnessText) =>
      discard <| inPhase "G (residual)" (addResidual #[] witnessText)
      let doc := (if array then contractArrayDoc arrayHeader ns f witnessText
        else if cellsE?.isSome then
          ContractOnce.bodyReadyDoc natToIntNode?.isSome ns f witnessText
            (intArith := !intArithNodes.isEmpty) (header := contractHeader)
        else ContractHeader.bodyReadyDoc contractHeader natToIntNode?.isSome ns f
          witnessText (natArith := !natArithNodes.isEmpty)
          (intArith := !intArithNodes.isEmpty) (counted := countedLine)
          (natAbs := natAbsNode?.isSome)) ++
        Module.profileDoc (filtered && !contractHeader)
          (if array then
              (if arrayHeader then "BodyProfile.headerContractArray"
                else "BodyProfile.contractArray")
            else if natAbsNode?.isSome then "BodyProfile.natAbs"
            else if !natArithNodes.isEmpty then "BodyProfile.natArith"
            else if !intArithNodes.isEmpty then "BodyProfile.intArith"
            else "BodyProfile.contract")
      -- Validate a plain arithmetic body once. Preserve the public body theorem
      -- by specializing that proof at the entry-heap model.
      let publish : MetaM KernelCost := do
        unless type.isForall && type.bindingDomain!.isConstOf ``CompCert.V318.Concrete.Runtime.Interface do
          return ← addTheorem bodyReadyName type value doc
        let generic := ns ++ `body_at_runtime
        let cost ← addTheorem generic type value
          s!"The checked body of `{f}` at every runtime with the data layers."
        let ids ← ContractOnce.arithmeticIds contractHeader programE
        let family := if natArithNodes.isEmpty then ``CompCert.V318.Concrete.Runtime.Contract.IntArith.family
          else ``CompCert.V318.Concrete.Runtime.Contract.NatArith.family
        let entries ← mkAppM ``CompCert.V318.Concrete.Runtime.Contract.Family.entries #[mkConst family]
        let proof ← withLocalDeclD `entry (mkConst ``CompCert.V318.Concrete.Runtime.BlockAllocation)
            fun entry => withLocalDeclD `entryHeap (mkConst ``CertiLean.Runtime.Heap) fun heap => do
              let ghost := mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost.withWord) entry heap
              let data := mkApp4 (mkConst ``arithModelData) programE ids entries ghost
              let model ← whnf (← inferType data)
              mkLambdaFVars #[entry, heap] (mkApp2 (mkConst generic) model.getAppArgs[0]! data)
        let small ← addTheorem bodyReadyName (← inferType proof) proof doc
        return ⟨cost.heartbeats + small.heartbeats, cost.milliseconds + small.milliseconds⟩
      let kernel ← if newShapes then inPhase "K (kernel evaluation)" publish else liftM publish
      let slicedE := mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
        #[selectionE, programE, slicesE, ofNatSlicesE, ofIntSlicesE, ofBitVecSlicesE]
      -- With count steps and `Int.ofNat`, the selection of `Int.ofNat` and its slice (the
      -- premises of the theorems `_withInt` of `ContractHeader.claimNames`). With the calls of
      -- `Int.natAbs`, the `Int` arithmetic and then the identifiers and the program facts of
      -- `lean_nat_abs`.
      if countedLine then
        let intArgs := if natToIntNode?.isSome then
            #[intSelectedE, Calls.natToIntIdsE, intSlicedE]
          else #[Calls.natToIntIdsE]
        return .ok (kernel, linksE, #[selectionE, slicedE] ++ intArgs ++
          (if let some node := natAbsNode? then #[arithSelectedE, arithSlicedE] ++ node.claimArgs
            else if !natArithNodes.isEmpty then #[natSelectedE, natSlicedE]
            else if !intArithNodes.isEmpty then #[arithSelectedE, arithSlicedE]
            else #[]),
          cellsE?)
      -- Without count steps, no kind is `.mod`: the premise `noMod` by `decide`.
      let noModE ← inPhase "I (instantiation)" do
        mkDecideProof (mkNot (← mkAppM ``Membership.mem
          #[natSelectedE, mkConst ``CertiLean.EmitC.NatArithClight.Kind.mod]))
      return .ok (kernel, linksE,
        #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE] ++
        (if array || !natArithNodes.isEmpty then #[natSelectedE, natSlicedE, noModE]
          else if !intArithNodes.isEmpty then #[arithSelectedE, arithSlicedE]
          else #[]),
        cellsE?)
  | .error reason => return .error reason

/-- The reason for no `total` of the contract route with its own body check at the selection
arguments `selectionArgs` of `contractAttempt` of a shaped body that reads once cells or ground
statics (eight arguments), for the claim `refinesName` of `f` in the namespace `ns` and the once
reads `names`: the premises of the caller world on the statics `f.certified.statics`, when the
table of statics is not empty, and on the cells; `none` at other selection arguments. -/
def warmReason? (ns refinesName : Name) (selectionArgs : Array Expr) (names : List Name) :
    Option String :=
  if let #[_, _, _, _, _, _, _, statics] := selectionArgs then
    some (if statics.isAppOf ``List.nil then ContractOnce.premise refinesName names
      else ContractShaped.warmPremise refinesName (ns ++ `statics) names)
  else none

/-- The statements, the proofs and the documentations of `f.certified.refines` of the contract route
with its own body check (`coveredContract`), for `f` in the namespace `ns`, from the selection
arguments `selectionArgs` of `contractAttempt`, in the order `addFirstClaim` tries them: with a
signature and a witness after the call table (a counted self tail body), `ContractShaped.refines`
at the shape context `f.certified.shapes`, or with the once cells and the ground statics after the
witness (a shaped body that reads once cells or ground statics), `ContractShaped.warmRefines`,
after its claim from the initial memory (`ContractShaped.staticInitial`) at the ground statics
`statics` and no once cell, with the strings of the string statics by the recorded declarations
`declarations` (`Statics.strings?`); otherwise `CoveredContract.refines`. -/
def coveredRefines (ns f : Name) (input entryReady calleeBody links linked : Expr)
    (selectionArgs : Array Expr) (bodyReady program function declaration codeE : Expr)
    (code : Code .impure) (statics : Array (Name × String) := #[])
    (declarations : Array (Decl .impure) := #[]) : MetaM (List (Expr × Expr × String)) := do
  if let #[selection, sliced, intIds, table, signature, witness, cells, staticsE] :=
      selectionArgs then
    let tails := SelfTail.tailCall f code
    let (type, value) ← ContractShaped.warmRefines tails input entryReady
      calleeBody links linked selection sliced intIds signature table staticsE cells witness
      bodyReady program (mkConst (ns ++ `shapes)) function declaration codeE
    let warm := (type, value, ContractShaped.warmRefinesDoc tails ns f
      (statics := !staticsE.isAppOf ``List.nil) (cells := !cells.isAppOf ``List.nil))
    unless cells.isAppOf ``List.nil && !staticsE.isAppOf ``List.nil && !statics.isEmpty do
      return [warm]
    let strings := statics.toList.filterMap fun entry =>
      (Statics.strings? declarations #[entry]).bind List.head?
    let (initialType, initialValue) ←
      ContractShaped.staticInitial input statics.toList strings type value
    return [(initialType, initialValue, ContractShaped.staticInitialDoc tails ns f), warm]
  if let #[selection, sliced, intIds, table, signature, witness] := selectionArgs then
    let (type, value) ← ContractShaped.refines input entryReady calleeBody links linked selection
      sliced intIds signature table witness bodyReady program (mkConst (ns ++ `shapes)) function
      declaration codeE
    return [(type, value,
      ContractShaped.refinesDoc ns f (selfCalls := ContractShaped.memberTable table))]
  let (type, value) ← CoveredContract.refines input entryReady calleeBody links linked
    selectionArgs[0]! selectionArgs[1]! selectionArgs[2]! selectionArgs[3]! bodyReady program
    function declaration codeE code
  return [(type, value, CoveredContract.refinesDoc ns f)]

/-- Add the theorem `name` at the first of the claims `claims` (statement, proof and
documentation) that the kernel accepts, the next one after each rejection, the last one without
that fallback: the kernel's cost. -/
def addFirstClaim (name : Name) : List (Expr × Expr × String) → MetaM KernelCost
  | [] => throwError "no claim for {name}"
  | [(type, value, doc)] => addTheorem name type value doc
  | (type, value, doc) :: rest =>
      attemptOr (addTheorem name type value doc) fun error => do
        stepFails (name.appendAfter " (from the initial memory)") error
        addFirstClaim name rest

/-- The reason `reason` for no `total` of the contract route with its own body check, or, when
the theorem `refinesName` is the claim from the initial memory
(`EndToEnd.HeaderWarmShapedStaticInitialRuns`), the reason of that claim. -/
def warmReasonAt (refinesName : Name) (reason : String) : CoreM String := do
  let some info := (← getEnv).find? refinesName | return reason
  return if info.type.getAppFn.isConstOf ``HeaderWarmShapedStaticInitialRuns then
      ContractShaped.staticInitialPremise refinesName
    else reason

/-- The last passes of the decision (`Declaration.certifyRecordedWithMembers`), in their
order: the shaped candidate at `fieldMembers` (`Shaped.candidate?`), the contract module route at
the `ofNat` and `ofInt` conversions of the registry (`registry` of
`routeFlagsWithRoots`), the contract route at the reads of the `Array` table widened at header
rows, those conversions and a body that the array route leaves to the residual (`arrays` of
`contractArrayOr`), the counted route (`counted`: `CountedRoute.build`), and the older counted route
with closure applications between the other nodes of the bodies of a module (`applied`:
`Counted.certifyApplied`, and the closure route of `Counted.certifyClosure` at calls after partial
applications). The decision without them is the one before them; a body that it rejects is decided
again at each pass that it marked with a test that holds (`see`). -/
inductive Last where
  | fieldMembers | registry | arrays | counted | applied
  deriving BEq

/-- The name of a last pass in the reports of certify. -/
def Last.text : Last → String
  | .fieldMembers => "fieldMembers"
  | .registry => "registry"
  | .arrays => "arrays"
  | .counted => "counted"
  | .applied => "applied"

/-- A pass that a decision marks, with its test, which is evaluated only after the decision before
the last passes rejected the body, and once: none when the pass takes the body, else the reason why
it does not, the empty text when the test gives none. -/
abbrev Last.Mark := Last × Thunk (Option String)

/-- Whether the test of a mark holds: its pass takes the body. -/
def Last.Mark.holds (mark : Last.Mark) : Bool := mark.2.get.isNone

/-- The passes that a decision marks. -/
abbrev Last.Seen := IO.Ref (List Last.Mark)

/-- Marks the pass `last` in `seen?` with a test that gives the reason why the pass does not take
the body, if it does not. -/
def Last.seeUnless (seen? : Option Last.Seen) (last : Last) (untaken? : Unit → Option String) :
    IO Unit := do
  if let some seen := seen? then seen.modify ((last, Thunk.mk untaken?) :: ·)

/-- Marks the pass `last` in `seen?` with the test `applies`, which gives no reason. -/
def Last.see (seen? : Option Last.Seen) (last : Last) (applies : Unit → Bool := fun _ => true) :
    IO Unit :=
  Last.seeUnless seen? last fun _ => if applies () then none else some ""

/-- The passes of `marks` that do not take the body, with the first reason that a test gives; no
entry for a pass whose tests give none. -/
def Last.untaken (marks : List Last.Mark) : Array PassRejection :=
  (marks.map (·.1)).eraseDups.toArray.filterMap fun last => do
    let marks := marks.filter (·.1 == last)
    guard (!marks.any (·.holds))
    let reason ← marks.findSome? fun mark => mark.2.get.filter (!·.isEmpty)
    return { pass := last.text, phase := "S (selection)", reason }

/--
`let contractArrayOr` of `certifyRecordedCostingWithRoots`: The contract route at the reads of the
`Array` table (`EndToEnd.contractArrayRuntime`, at the inline-closure header
`EndToEnd.headerContractArrayRuntime` when `contractHeader` or `arrayHeader`), for a body that the
array route or the contract route does not take (`late`: that the array route leaves to the
residual): `otherwise` unless each hole is a call of an
operation of the table (`arrayRouteHole`), of the contract registry (`Contract.contractCallee?`) or
of the Nat arithmetic (`Calls.natArithCall?`) (any hole at the inline-closure header, whose profile
takes the projections the search with node checks leaves holes at), the body calls a comparison of
the contract registry (`ContractHeader.callsContract`) or a kind of the Nat arithmetic, and an
operation of the table (`ArrayHeader.callsArray`), every kind of the Nat arithmetic that it calls
(`Calls.callsNatArith`) is one of the nodes `natArithNodes` and none is `.mod`, it calls no
function of the `Int` arithmetic (`Calls.callsIntArith`), it has no header row, static, once read,
count step or covered run, it passes `ContractLine.check`, it is not `late`, and the program defines
the C function of no operation of the table other than the reads (`ArrayCall.keptOp`, decided by
the kernel's reduction of `ArrayCall.definesOps`). At the pass `Last.arrays` the body may also be
`late`, have header rows (the functions of `lean.h` with a header row that it calls,
`Calls.lineHeaders`, call targets of its search as on the contract route) and call an `ofNat`
or `ofInt` extern of the registry instead (`Contract.callsRegistry`); before it, a body
with no residual, statics, once reads, count steps or covered run and with checked holes that the
route does not take marks that pass in `seen?` with the other tests at that pass. Else
`contractAttempt` with `array` at `natArithNodes` and the
header rows `headers`: on success `found` holds the links, the selection arguments of the claim and
the proof of `ArrayCallees.Externals` (`arrayExternals`) and the result is its kernel cost, on an
error `otherwise`.
-/
def contractArrayOr (closeResidual? : Option (MVarId → TermElabM Bool))
    (checkedHoles : Array Expr) (headers : List Calls.HeaderNode) (statics : Array (Name × String))
    (cellReads : List Once.Read) (contractHeader arrayHeader : Bool)
    (holes : List (Code Purity.impure)) (countedLine coveredContract : Bool)
    (declaration : Decl Purity.impure)
    (code : Code Purity.impure) (programE : Expr) (evaluation : Evaluation) (inputE : Expr)
    (inline : Bool) (namesNodupE : Expr) (natArithNodes : List Calls.NatArithNode)
    (linksName ns f : Name) (entryReadyE calleeBodyE : Expr)
    (addResidual : Array Expr → String → TermElabM Expr) (bodyReadyName : Name)
    (globalsE declarations primitivesE codeE : Expr) (filtered : Bool) (last? : Option Last)
    (seen? : Option Last.Seen) (found : IO.Ref (Option (Expr × Array Expr × Expr)))
    (late : Bool) (otherwise : DecisionM KernelCost) : DecisionM KernelCost := do
  let arrays := last? == some .arrays
  let plain := closeResidual?.isNone && !checkedHoles.isEmpty && statics.isEmpty &&
    cellReads.isEmpty && !countedLine && !coveredContract
  -- The other tests, at the pass `Last.arrays` with `arrays`.
  let others (arrays : Bool) : Bool :=
    (contractHeader || arrayHeader || holes.all (fun hole => arrayRouteHole hole ||
        (Contract.contractCallee? hole).isSome || (Calls.natArithCall? hole).isSome)) &&
      (ContractHeader.callsContract code || !natArithNodes.isEmpty ||
        arrays && Contract.callsRegistry code) &&
      ArrayHeader.callsArray code &&
      natArithNodes.all (·.kind != .mod) &&
      CertiLean.EmitC.NatArithClight.Kind.all.all (fun kind =>
        !Calls.callsNatArith kind code || natArithNodes.any (·.kind == kind)) &&
      CertiLean.EmitC.IntArithClight.Kind.all.all (!Calls.callsIntArith · code) &&
      CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code
  unless (arrays || !late) && plain && (arrays || headers.isEmpty) && others arrays do
    if plain then Last.see seen? .arrays fun _ => others true
    return ← otherwise
  let changesE := mkApp2 (mkConst ``Tactic.Certify.ArrayCall.definesOps)
    (mkLambda `op .default (mkConst ``Source.Model.ArrayOp)
      (mkApp (mkConst ``Bool.not) (mkApp (mkConst ``Tactic.Certify.ArrayCall.keptOp) (.bvar 0))))
    programE
  let kept ← tryCatchThe Rejection
    (inPhase "I (instantiation)" (Body.kernelTrue (mkApp (mkConst ``Bool.not) changesE)))
    fun why => do
      noteDropped (ns.str "contract route with array reads") why.summary
      return false
  unless kept do return ← otherwise
  let before ← Before.now
  let attempt ← tryCatchThe Rejection
    (do
      match ← contractAttempt none programE evaluation inputE inline namesNodupE natArithNodes []
          headers linksName false [] ns f false entryReadyE calleeBodyE code addResidual
          bodyReadyName false
          globalsE declarations primitivesE codeE filtered (newShapes := true) (array := true)
          (arrayHeader := contractHeader || arrayHeader) with
      | .ok (kernel, linksE, selectionArgs, _) =>
          return some (kernel, linksE, selectionArgs,
            ← inPhase "I (instantiation)" (arrayExternals evaluation programE namesNodupE))
      | .error reason =>
          noteDropped (ns.str "contract route with array reads") reason
          return none)
    fun why => do
      noteDropped (ns.str "contract route with array reads") why.summary
      return none
  let some (kernel, linksE, selectionArgs, externalsE) := attempt
    | before.restore; otherwise
  found.set (some (linksE, selectionArgs, externalsE))
  pure kernel

/--
The branch of the contract route at the reads of the `Array` table of `certifyRecordedCostingWithRoots`:
adds `refines` (`refinesName`) of the declaration `paramsE` of `f`,
`EndToEnd.ArrayContractCallRefines` (`Closing.Input.CalleeEntryReady.contractArrayCallRefines`), at
the inline-closure header (`header`) `EndToEnd.HeaderArrayContractCallRefines`
(`Closing.Input.CalleeEntryReady.contractArrayCallRefinesAt` over the data runtime at the
generated-main projection identifiers, with its `lean_is_scalar` layer from
`DataRuntimeIncludes.dataRuntime`), at the links `linksE` of the header rows with their proof
`linkedE` (`Header.ExternLink` of each), which name no operation of the table
(`Closing.Input.notLinked_of_all`, by kernel evaluation of the lookups), the selection arguments
`selectionArgs` of `contractAttempt` with `array`
(the contract selection and its slices, the identifiers of `Int.ofNat`, and the selection, the
slices and `noMod` of the Nat arithmetic, from index 5) and the externals `externalsE` of the
`Array` table in the program `programE` (`ArrayCallees.Externals` from the mask `namesNodupE`), and
returns its kernel cost and the reason why the route states no total.
-/
def contractArrayRefines (header : Bool)
    (paramsE inputE entryReadyE calleeBodyE programE namesNodupE : Expr)
    (linksE linkedE : Expr) (selectionArgs : Array Expr) (externalsE : Expr)
    (bodyReadyName refinesName : Name) (functionE codeE : Expr) (ns f : Name) :
    DecisionM (KernelCost × String) := do
  let kernel ← inPhase "I (instantiation)" do
    let names ← mkAppM ``List.map
      #[mkConst ``Source.Model.ArrayOp.name, mkConst ``Source.Model.ArrayOp.all]
    let notArray ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
      #[names, ← mkProjection paramsE `name]))
    let boolRefl (value : Name) := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
      (mkConst value)
    -- With no link, `fun _ => rfl`, as before the header rows.
    let unlinked ← if linksE.isAppOfArity ``List.nil 1 then
        withLocalDeclD `op (mkConst ``Source.Model.ArrayOp) fun op => do
          mkLambdaFVars #[op] (← mkEqRefl
            (mkApp (mkConst ``Option.none [0]) (mkConst ``CompCert.V318.Clight.Function)))
      else pure (mkApp2 (mkConst ``EndToEnd.Closing.Input.notLinked_of_all) linksE
        (boolRefl ``Bool.true))
    -- At the header: the base runtime, its `lean_is_scalar` layer and the projection identifiers
    -- of `contractArrayCallRefinesAt`.
    let headerArgs ← if header then do
        let idsE ← mkProjection
          (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
          `projection
        let baseE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.DataRuntime)
          (mkConst ``EndToEnd.dispatcherBase) programE idsE
        let includesE := mkApp3
          (mkConst ``CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.dataRuntime)
          (mkConst ``EndToEnd.dispatcherBase) programE idsE
        pure #[baseE, ← mkAppM
          ``CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.isScalar #[includesE], idsE]
      else pure #[]
    addTheorem refinesName
      (mkAppN (mkConst (if header then ``EndToEnd.HeaderArrayContractCallRefines
          else ``EndToEnd.ArrayContractCallRefines)) #[programE, functionE, paramsE, codeE])
      (mkAppN (mkConst (if header then
            ``Closing.Input.CalleeEntryReady.contractArrayCallRefinesAt
          else ``Closing.Input.CalleeEntryReady.contractArrayCallRefines))
        (#[inputE, entryReadyE, calleeBodyE, linksE, linkedE, unlinked] ++
          headerArgs ++ #[
          selectionArgs[0]!, selectionArgs[1]!, selectionArgs[3]!, namesNodupE, externalsE,
          boolRefl ``Bool.false, notArray, selectionArgs[5]!, selectionArgs[6]!, selectionArgs[7]!,
          mkConst bodyReadyName,
          mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name), boolRefl ``Bool.true]))
      s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
        the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
        `{f}` at the source model with the `Array` calls under the contracts of the registry, \
        of the `Array` table and of the Nat arithmetic \
        (`EndToEnd.{if header then "HeaderArrayContractCallRefines"
          else "ArrayContractCallRefines"}`): \
        at every entry world \
        `entry` and entry heap `entryHeap`, in the model of the top-half primitives with the \
        calls of the `Array` table whose calls of the declaration run its body, every \
        terminating run of the body entered with arguments of the parameter types is a \
        `ClightCallRunAt` of the function in `clightModel {ns ++ `program} \
        (EndToEnd.{if header then "headerContractArrayRuntime" else "contractArrayRuntime"} \
        {ns ++ `program} (MpzGhost.withWord entry entryHeap))` \
        whose result has the generated type of the declaration's result type, from every \
        caller world whose memory the ghost ties to the source heap (`MpzTied`) and whose \
        array objects, and its string and forced thunk objects when the program defines a \
        `String` extern (`ArrayCall.StringsDefined`), are tied to memory \
        (`ArrayCall.RouteTie`; every forced thunk object of the heap then holds at byte 8 of \
        its block a word related to its value, `ThunkCall.ThunkTie`). The \
        definitions of the program at the C names of the operations are the externals of the \
        table (`ArrayCallees.Externals`, by kernel reduction), and the program defines the C \
        function of no operation of the table other than the reads (`ArrayCall.keptOp`, by \
        kernel reduction of `ArrayCall.definesOps`)."
  return (kernel, s!"the contract route at the reads of the `Array` table\
    {if header then " at the inline-closure header" else ""} states no total; \
    {refinesName} holds at the source model with the `Array` calls under the contracts of the \
    registry, of the table and of the Nat arithmetic and the array tie \
    (`EndToEnd.{if header then "HeaderArrayContractCallRefines"
      else "ArrayContractCallRefines"}`)")

/--
`let attempt` of `certifyRecordedCostingWithRoots`: T of the plain fragments: `f.certified.total` from
`totalTheorem?` (with the readback equation rewritten by `Tactic.Certify.readbackLemmas` when
`normalize` holds), with its kernel cost and scope, or the reason.
-/
def totalAttempt (f : Name) (parameters : List (Param Purity.impure))
    (functionEvaluation : FunctionEvaluation) (programE : Expr) (functionE : Expr) (paramsE : Expr)
    (codeE : Expr) (fragmentE : Expr) (refinesName : Name) (ns : Name) (totalName : Name)
    (normalize : Bool) : TermElabM (Except String (KernelCost × TotalScope)) := do
  tryFresh
    (do
      match ← totalTheorem? f parameters functionEvaluation.lowered.function.body.callFree
          programE functionE paramsE codeE fragmentE (mkConst refinesName) normalize with
      | .error reason => return .error reason
      | .ok { type, value, scope } =>
        let rewritten := if normalize then ", after rewriting its right side with \
          `Tactic.Certify.readbackLemmas`" else ""
        let readback := s!"the readback equation of `{ns ++ `code}` (checked by the kernel \
          on each constructor of the `Bool` and enumeration parameters{rewritten})"
        let (outcome, source) := if scope.output == .taggedNat then
          (s!"`.long (taggedWord n)` (`lean_box(n)`) for the value `n < 2 ^ 63` of `{f}` on \
            `a` (`Source.Claim.MemRep.nat`)", s!"From `{refinesName}` and {readback}: the \
            run at the runtime interface without external calls is the only execution \
            (`Source.Claim.totalCorrect_of_refines_denote_nat`).")
          else if scope.output == .single then
          ("`lean_box(0)`, representing the unique source result", s!"From `{refinesName}`, \
            {readback} and uniqueness of the result \
            (`Source.Claim.totalCorrect_of_refines_denote_single`).")
          else (s!"the Clight value of the scalar of `{f}` on `a`", s!"From \
            `{refinesName}`, {readback} and the call-free Clight body \
            (`Source.Claim.totalCorrect_of_refines_denote`).")
        let doc := s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over \
          `Source.Claim.clightSystem`): for every runtime interface `runtime`, every \
          execution of `clightSystem {ns ++ `program} runtime {ns ++ `function}` from a \
          call on the Clight values of the scalars of the arguments `a` of `{f}` \
          (`Tactic.Certify.LeanScalar.encode`) with a call continuation, from every \
          memory, ends, and every outcome at which it ends is {outcome}. {source}"
        return .ok (← addTheorem totalName type value doc, scope))
    fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"

/--
`let moduleAttempt` of `certifyRecordedCostingWithRoots`: M: `f.certified.total` through the module route
over `EndToEnd.dispatcher`, then in every generated runtime when the kernel accepts it there
(`moduleGeneratedTotal?`).
-/
def moduleAttempt (f : Name) (parameters : List (Param Purity.impure)) (refinesName : Name)
    (ns : Name) (totalName : Name) (symbols : List String) : TermElabM
    (Except String (KernelCost × TotalScope)) := do
  let moduleEnv ← getEnv
  let dispatcherAttempt : TermElabM (Except String (KernelCost × TotalScope)) :=
    tryFresh
      (do
        match ← moduleTotalTheorem? f parameters (mkConst refinesName) symbols with
        | .error reason =>
          -- one `Option UInt32` parameter, on the input image (`moduleImageTotal?`)
          match ← moduleImageTotal? f ns totalName refinesName parameters symbols with
          | .ok (some outcome) => return .ok outcome
          | .ok none => return .error reason
          | .error imageReason => return .error imageReason
        | .ok { type, value, scope } =>
          let doc := moduleTotalDoc f ns refinesName scope
          return .ok (← addTheorem totalName type value doc, scope))
      fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
  match ← dispatcherAttempt with
  | .error reason => return .error reason
  | .ok outcome =>
    -- the statement in every generated runtime, from the environment before the module route
    let dispatcherEnv ← getEnv
    setEnv moduleEnv
    let generated ← moduleGeneratedTotal? f ns totalName refinesName parameters symbols
    match generated with
    | some generatedOutcome => return .ok generatedOutcome
    | none =>
      setEnv dispatcherEnv
      return .ok outcome

/--
`let attempt` of `certifyRecordedCostingWithRoots`: L: `f.certified.total` through the callee route
(`calleeTotalTheorem?`), or for `Nat` parameters (`calleeNatTotalTheorem?`) or one `Option UInt32`
parameter on the input image (`calleeImageTotal?`); `none` when none applies.
-/
def calleeTotalAttempt (f : Name) (parameters : List (Param Purity.impure)) (programE : Expr)
    (functionE : Expr) (paramsE : Expr) (codeE : Expr) (inputE : Expr) (refinesName : Name)
    (ns : Name) (totalName : Name) (functionEvaluation : FunctionEvaluation)
    (headers : List Calls.HeaderNode) : TermElabM (Except String (Option (KernelCost × TotalScope))) :=
  tryFresh
    (do
      match ← calleeTotalTheorem? f parameters programE functionE paramsE codeE inputE
          (mkConst refinesName) with
      | .error reason => return .error reason
      | .ok none =>
        -- `Nat` parameters, in every runtime interface (`calleeNatTotalTheorem?`): by
        -- `Eq.refl` first; when the kernel rejects that, with the rewritten readback equation
        let nat (normalize : Bool) :
            TermElabM (Except String (Option (KernelCost × TotalScope))) :=
          tryFresh
            (do
              match ← calleeNatTotalTheorem? f parameters programE functionE
                  (mkConst refinesName) normalize with
              | .error reason => return .error reason
              | .ok none => return .ok none
              | .ok (some { type, value, scope }) =>
                let doc := calleeNatTotalDoc f ns refinesName scope normalize
                return .ok (some (← addTheorem totalName type value doc, scope)))
            fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
        match ← nat false with
        | .error reason =>
          if reason.startsWith kernelRejects then
            nat true
          else return .error reason
        | .ok none =>
          -- one `Option UInt32` parameter, on the input image (`calleeImageTotal?`)
          calleeImageTotal? f ns totalName refinesName parameters
            functionEvaluation.lowered.function.body.callFree (headers.map (·.row.symbol))
            programE functionE
        | outcome => return outcome
      | .ok (some { type, value, scope }) =>
        -- in every generated runtime first (`calleeGeneratedTotal?`)
        if let some outcome ← calleeGeneratedTotal? f ns totalName refinesName parameters
            programE functionE paramsE codeE inputE then
          return .ok (some outcome)
        let doc := calleeTotalDoc f ns refinesName scope
        return .ok (some (← addTheorem totalName type value doc, scope)))
    fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"

end CertiLean.Tactic.Certify.Verdict
