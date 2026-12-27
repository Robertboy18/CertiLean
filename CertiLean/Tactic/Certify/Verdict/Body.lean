/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.CasesInitial
public import CertiLean.Tactic.Certify.Contract.Cells
public import CertiLean.Tactic.Certify.Ground
public import CertiLean.Tactic.Certify.NestedCells
public import CertiLean.Tactic.Certify.Verdict.State
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The body certificate of the callee and line routes

`bodyReady` certifies the body of a callee or line route by the body validator, or at its holes by the ground,
once, contract or array route, and adds `f.certified.body_ready` with the holes and the residual. The claim
over it is `bodyClaim` (`Verdict.BodyClaim`). It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The certificate `f.certified.body_ready` of a body of the callee or line route, with the choices of the
route that certifies it (`BodyReady`). -/
def bodyReady (stated : Stated) (contractModuleAttempt? : Option (Except String (Array (Name × Nat))))
    (progress : Progress) : DecisionM (BodyReady × Progress) := do
    let { spent, f, ns, recording, recordE, inline, configName, flags, closeResidual?, last?, seen?,
          evaluation, filtered, evaluationE, validName, checksName, onceRejection?, leftHoleReason?, index,
          code, names, line, declaration, inputE, readyName, programE, functionE, paramsE, codeE, headers,
          linksName, linkedE, refinesName, .. } := stated
    let { arrayHeader, contractHeader, coveredContract, onceHeader, .. } := flags
    let moduleContext := stated.moduleContext
    let mut { contractRoute, arrayRoute, groundStatics?, onceRead?, .. } := progress
    let bodyReadyName := ns ++ `body_ready
    let declarations ← inPhase "I (instantiation)" <|
      mkListLit (← inferType paramsE) [paramsE]
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
      (mkConst ``CertiLean.Source.Model.prims) globalsE
    -- The header targets (`headers`) are linked to the declaration's function.
    let functionsE := if headers.isEmpty then mkApp (mkConst ``Closing.Input.functions) inputE
      else mkApp2 (mkConst ``Closing.Input.linkedFunctions) inputE (mkConst linksName)
    let calleeE ← Module.generatedCalleeE line inputE (mkConst readyName) programE runtimeE
    -- At a filtered input, the profile at the header of its certificate (`Module.profileAtInput`).
    let profileE ← Module.profileAtInput inputE
      (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher)
        programE globalsE)
    let namesNodupE ← inPhase "I (instantiation)" do
      mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
        #[none, none, none, none, none, none, none, none,
          mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let moduleE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets)
      programE functionsE
      (← mkListLit (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget) programE
          functionsE) (headers.map (·.target programE functionsE namesNodupE)))
    -- The ground and once routes take the header targets at the function map of the links alone
    -- (`Statics.HeaderCalls`), as `Closing.Input.CalleeEntryReady.groundLinkedCallRefines` and
    -- `onceCellsLinkedCallRefines` state their claims.
    let headerCalls? : Option Statics.HeaderCalls ← if headers.isEmpty then pure none else
      inPhase "I (instantiation)" do
        let linkedFunctionsE ← Statics.linkedFunctionsExpr (mkConst linksName)
        pure (some { links := mkConst linksName,
                     linked := Calls.externLinked headers (mkConst linksName) linkedE,
                     functions := linkedFunctionsE,
                     targets := headers.map (·.target programE linkedFunctionsE namesNodupE),
                     names := (headers.map fun header => some header.row.function).toArray })
    let context : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
        targetNames := (headers.map fun header => some header.row.function).toArray,
        checkNodes := false }
    let (witness, holes) ← inPhase "I (instantiation)" ((Body.search context codeE).run #[])
    let readyOf (hole : Expr) : TermElabM Expr :=
      mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
        #[mkApp (mkConst ``Closing.Input.programCertificate) inputE, programE, runtimeE,
          mkConst ``EndToEnd.dispatcherIds, declarations, primitivesE, functionsE, calleeE, hole]
    let holesName := ns ++ `holes
    let residualName := ns ++ `residual
    let codeType := mkApp (mkConst ``Code) (mkConst ``Purity.impure)
    -- G: `f.certified.holes`, the bodies under the holes `holes` of the witness, and the residual
    -- `f.certified.residual` over them, whose statement is the result. Both ways of certifying the
    -- body state them, so that with no hole `certilean f by tac` and `certilean f`
    -- add the same declarations.
    let addResidual := Verdict.addResidual holesName codeType ns f readyOf residualName
    let attempt := Verdict.bodyAttempt holes closeResidual? witness profileE moduleE declarations
        calleeE codeE inputE programE runtimeE primitivesE functionsE bodyReadyName ns f
    -- The contract route: the links of its header rows, then the selection of its comparisons,
    -- of its `ofNat` functions and of its `ofInt` functions with their identifiers
    -- (`Closing.ContractSelection`) and its slices (`ContractSelection.Slices`), then the
    -- selection of `lean_nat_to_int`, its identifiers and its slice (`Calls.natToIntSelection`),
    -- in the order of the premises of the claim theorem.
    let mut contractSlices? : Option (Expr × Array Expr) := none
    -- Whether the contract route calls the lowered `lean_nat_to_int` (`Calls.natToIntNode?`).
    let mut contractNatToInt := false
    -- Whether the contract route calls the lowered `lean_nat_add` or `lean_nat_sub`
    -- (`Calls.natArithNode?`): its claim is `EndToEnd.NatArithCallRefines`, or
    -- `EndToEnd.HeaderNatArithCallRefines` at the inline-closure header.
    let mut contractNatArith := false
    -- Whether the contract route calls the lowered `lean_int_neg`, `lean_int_add`, `lean_int_sub`
    -- or `lean_int_mul` (`Calls.intArithNode?`): its claim is `EndToEnd.IntArithCallRefines`, or
    -- `EndToEnd.HeaderIntArithCallRefines` at the inline-closure header.
    let mut contractIntArith := false
    -- Whether the contract route takes the body with its count steps
    -- (`ContractHeader.countedLine`): its claim is `EndToEnd.CountedContractCallRefines`, or
    -- `EndToEnd.CountedNatArithCallRefines` with the Nat arithmetic, or
    -- `EndToEnd.CountedIntArithCallRefines` with the `Int` arithmetic.
    let mut contractCounted := false
    -- With `Int.natAbs` calls (`Calls.callsNatAbs`): `EndToEnd.CountedNatAbsCallRefines`.
    let mut contractNatAbs := false
    -- Whether the contract route takes the body with its own body check: its claim is that of
    -- `Verdict.coveredRefines`.
    let mut contractCovered := false
    -- The table `f.certified.cells` of the contract route at once reads and the closed terms read
    -- (`Tactic.Certify.ContractOnce`).
    let mut contractCells? : Option (Expr × List Once.Read) := none
    -- The reason for no `total` of a shaped body that the contract route takes with its own body
    -- check at once reads or ground statics (`ContractShaped.warmRefines`, `Verdict.warmReason?`).
    let mut contractWarmReason? : Option String := none
    -- The proof of `ArrayCallees.Externals` of the array route.
    let mut arrayExternals? : Option Expr := none
    -- Links, selection arguments, externals of `Verdict.contractArrayOr` (fragment `array`).
    let contractArrayFound ← IO.mkRef (none : Option (Expr × Array Expr × Expr))
    -- Keep the table selected by the search with its checked definition evidence.
    let mut tableProof? : Option (Verdict.TableRoute × Expr) := none
    -- Whether the claim of the array route is counted (`EndToEnd.CountedArrayCallRefines`).
    let mut arrayCounted := false
    let entryReadyE := mkApp2 (mkConst (if line then
        ``Closing.Input.LineCalleeReady.toCalleeEntryReady
      else ``Closing.Input.CalleeReady.toCalleeEntryReady)) inputE (mkConst readyName)
    let calleeBodyE := mkApp2 (mkConst (if line then ``Closing.Input.LineCalleeReady.calleeBody
      else ``Closing.Input.CalleeReady.calleeBody)) inputE (mkConst readyName)
    let kernel ← match ← attempt with
      | .ok kernel =>
          -- The witness has no hole: the same holes and residual as with a closing tactic.
          discard <| inPhase "G (residual)" (addResidual #[] (toString (Body.witnessFormat witness)))
          pure kernel
      | .error kernelError =>
          let checkedContext := { context with checkNodes := true }
          let (checkedWitness, checkedHoles) ←
            inPhase "I (instantiation)" ((Body.search checkedContext codeE).run #[])
          -- The contract route: every hole calls a
          -- comparison of the registry (`Contract.contractCallee?`), the lowered file defines
          -- its `dec` wrapper, and the body passes `ContractLine.check`. The body is then
          -- searched again under `BodyProfile.contract` over
          -- `Closing.Input.contractFunctionsTied` with the comparisons as call targets, at every
          -- entry world and entry heap, and `refines` states `ContractCallRefines` (compiler IR → C refinement under
          -- the contract scope), at `ContractLine.check []`. When a hole calls `Int.ofNat` and the
          -- lowered file defines `lean_nat_to_int` (`Calls.natToIntNode?`), its calls are call
          -- targets too (`contractFunctionsTied` at `intSelected := true`). At once reads
          -- (`cellReads` below) the search has their once targets, at the cells `f.certified.cells`
          -- (`ContractOnce.bodyReady`), and `refines` states `ContractOnceCallRefines`.
          -- The ground route: the body reads ground statics; `f.certified.statics` adds the closed
          -- terms their fields name (`Verdict.closedReads`); `refines` states `GroundCallRefines`.
          let statics := Verdict.closedReads evaluation recording code
          let ground := Verdict.ground ns statics f inputE programE runtimeE declarations
              primitivesE calleeE profileE codeE headerCalls? addResidual bodyReadyName filtered
          -- The ground and once routes are tried at a body with header calls too: they search it
          -- with the header targets at the function map of the links (`headerCalls?`).
          let ground? ← if closeResidual?.isNone && !statics.isEmpty then
              ground else pure none
          -- The once route: the body reads closed terms through their once cells at any `let`
          -- (`Once.onceReadsWithin`), it has no hole at the table `f.certified.cells` of these
          -- cells with no static, and `refines` states `OnceCallRefines` under the premise
          -- `OnceStatics.Warm` of the caller world, with the calls of the header links closed at a
          -- body with header calls. A body that also reads ground statics has no hole at the
          -- statics `f.certified.statics` and the cells, and `refines` states `WarmCallRefines`
          -- under the premises `StaticValues.Placed` (`StaticValues.PlacedAt` at a static of a
          -- scalar IR type) and `OnceStatics.Warm`. When the kernel
          -- rejects its body or its claim, the body keeps its rejection before K
          -- (`onceRejection?`). At a body without ground statics whose once reads are scalar
          -- once reads at its head (`Once.headReads`), it also states `refines_cold`,
          -- `OnceColdCallRefines` under the premise `OnceInitRefines` of each initializer
          -- (`Once.refinesColdClaim`), with the header links of the body, when the kernel accepts
          -- it within the heartbeats left, and keeps the warm claim alone otherwise, with the error
          -- of a failed attempt in the reason (`Once.tryCold`); a body with a once read after its
          -- head keeps the warm claim alone. A body with ground statics, header calls or both
          -- that has nonpersistent increments (`Counted.codeCountedIncs`), and every body at the
          -- inline-closure header (`onceHeader`), is certified at `counted = true`, at its ground
          -- statics and header links too, and its
          -- claim is `WarmCountedRefines`, under `StaticValues.PlacedAt` and `CountsReady 0` of
          -- the caller world too, with no cold claim. Its kernel checks run under the recursion
          -- limit `recordingRecDepth`, as the steps of K (`inKernel`).
          let once := Verdict.once recording evaluation code statics ns f onceHeader inputE
              entryReadyE calleeBodyE programE globalsE runtimeE profileE calleeE declarations
              primitivesE codeE headerCalls? addResidual bodyReadyName filtered functionE paramsE
              refinesName (NestedCells.addNoPremise (Once.addNoPremiseClaim spent configName
                evaluation recordE evaluationE (mkConst validName) (mkConst checksName) ns f) hooks
                (moduleContext [index]) recording inline (some (Verdict.arrayExternals evaluation)))
              (Once.addCasesClaim spent configName evaluation recordE evaluationE
                (mkConst validName) (mkConst checksName) ns f)
          let once? ← if ground?.isNone && closeResidual?.isNone then once else pure none
          let holes := checkedWitness.holes code
          -- The contract route at once reads (`Tactic.Certify.ContractOnce`): the once reads of a
          -- body without ground statics that the once route does not take, whose once targets the
          -- contract route searches the body with; the holes at them (`ContractOnce.readsCell`)
          -- are no holes of the contract route, at the inline-closure header too
          -- (`HeaderContractOnceCallRefines`, `HeaderIntArithOnceCallRefines`).
          let cellReads := if !statics.isEmpty || once?.isSome then []
            else Once.onceReadsWithin recording evaluation.functions code
          let cellIntArith := !cellReads.isEmpty &&
            CertiLean.EmitC.IntArithClight.Kind.all.any (Calls.callsIntArith · code)
          -- At the inline-closure header the profile of the route takes the projections that the
          -- search with node checks leaves holes at (`BodyProfile.headerContract`).
          let contractHoles := holes.filter fun hole => !ContractOnce.readsCell cellReads hole &&
            !(contractHeader && !cellReads.isEmpty && match hole with
              | .let declaration _ => (declaration.value matches .oproj ..)
              | _ => false)
          -- A body whose rejection before K the once route keeps (`onceRejection?`) keeps it here,
          -- unless its other holes call comparisons of the registry, `Int.ofNat` or the `Int`
          -- arithmetic and it passes `ContractLine.check` or the contract route with its own body
          -- check may take it (`coveredContract`): it is then tried on the contract route at once
          -- reads, and keeps the rejection when that route does not take it. The search
          -- with node checks leaves the hole of a body that calls the `Int` arithmetic after a once
          -- read at the read (`cellIntArith`): such a body is tried too, and so is a body at the
          -- inline-closure header whose only holes are its once reads and projections.
          let keptOnce? := if once?.isNone then onceRejection? else none
          if let some reason := keptOnce? then
            unless !cellReads.isEmpty &&
                (!contractHoles.isEmpty || cellIntArith || contractHeader) &&
                closeResidual?.isNone &&
                contractHoles.all (fun hole =>
                  (Contract.contractCallee? hole <|> Calls.natToIntCallee? hole).isSome ||
                    (Calls.intArithCall? hole).any (·.1.builds)) &&
                (CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code ||
                  coveredContract) do
              reject "G (residual)" reason
          let natToInt? ← tryCatchThe Rejection
            (if closeResidual?.isNone && !checkedHoles.isEmpty && !inline then
              inPhase "I (instantiation)"
                (Calls.natToIntNode? evaluation inputE programE namesNodupE inline)
            else pure none)
            fun rejection => match keptOnce? with
              | some reason => do
                noteDropped (ns.str "calls of Int.ofNat") rejection.summary
                reject "G (residual)" reason
              | none => throwThe Rejection rejection
          let natToIntNode? := if Verdict.callsNatToInt code then natToInt? else none
          -- The kinds of the Nat arithmetic of `lean.h` that the holes or the body call (a hole
          -- at a comparison leaves the arms of its `cases` unsearched), with the lowered
          -- functions and slices (`Calls.natArithNode?`), without once reads. `Nat.mod` may
          -- return its first argument after one more reference, so it is a kind only on the
          -- contract route with count steps (`modCounted`).
          let modCounted := !contractHeader && cellReads.isEmpty &&
            CompCert.V318.Concrete.Runtime.ContractLine.checkCounted [] [declaration] code
          let natArithKinds := CertiLean.EmitC.NatArithClight.Kind.all.filter fun kind =>
            (holes.any (fun hole => (Calls.natArithCall? hole).any (·.1 == kind)) ||
              Calls.callsNatArith kind code) &&
            (kind != .mod || modCounted)
          let natArithNodes ← if closeResidual?.isNone && !checkedHoles.isEmpty &&
              cellReads.isEmpty then
              inPhase "I (instantiation)" (natArithKinds.filterMapM
                fun kind => Calls.natArithNode? evaluation inputE namesNodupE inline kind)
            else pure []
          -- The kinds of the `Int` arithmetic that the holes call, or at the inline-closure
          -- header, at once reads or with a hole at a callee of the registry
          -- (`Contract.contractCallee?`, whose arms the search leaves unsearched) the body, with
          -- the lowered functions and slices (`Calls.intArithNode?`), without Nat arithmetic: the
          -- claim has the contracts of one of the families. At once reads the claim is
          -- `EndToEnd.IntArithOnceCallRefines` (`ContractOnce.refinesClaim`).
          let comparisonHole := holes.any fun hole => (Contract.contractCallee? hole).isSome
          let intArithKinds := CertiLean.EmitC.IntArithClight.Kind.all.filter fun kind =>
            (holes.any (fun hole => (Calls.intArithCall? hole).any (·.1 == kind)) ||
              ((contractHeader || cellIntArith || comparisonHole) &&
                Calls.callsIntArith kind code)) &&
            (kind.builds || modCounted)
          let intArithNodes ← if closeResidual?.isNone && !checkedHoles.isEmpty &&
              natArithNodes.isEmpty then
              inPhase "I (instantiation)" (intArithKinds.filterMapM
                fun kind => Calls.intArithNode? evaluation inputE namesNodupE inline kind)
            else pure []
          -- The contract route with count steps (`ContractHeader.countedLine`): at the LP64
          -- header, without once reads, with `Int.ofNat`, the Nat arithmetic or the `Int`
          -- arithmetic or without them, the increments of a body that passes
          -- `ContractLine.checkCounted` are no holes of the contract route. A body that calls
          -- `Nat.mod`, or a remainder of the `Int` arithmetic, or `Int.natAbs` without Nat
          -- arithmetic at the LP64 header, takes it as well.
          let intRemainder := intArithNodes.any (!·.kind.builds)
          let natAbs := modCounted && !inline && natArithNodes.isEmpty && Calls.callsNatAbs holes
          let countedLine := !contractHeader && cellReads.isEmpty &&
            (ContractHeader.countedLine declaration code ||
              natArithNodes.any (·.kind == .mod) || intRemainder || natAbs)
          let contractHoles := if countedLine then
              contractHoles.filter (!ContractHeader.countStep ·)
            else contractHoles
          let holeCallees := contractHoles.mapM fun hole => Contract.contractCallee? hole <|>
            (if natToIntNode?.isSome then Calls.natToIntCallee? hole else none) <|>
            ((Calls.natArithCall? hole).filter fun call =>
              natArithNodes.any (·.kind == call.1)).map (·.2) <|>
            ((Calls.intArithCall? hole).filter fun call =>
              intArithNodes.any (·.kind == call.1)).map (·.2) <|>
            (if natAbs then Calls.natAbsCallee? hole else none)
          -- G: the residual of the body validator, or its proof by the closing tactic.
          let residualPath := Verdict.residualPath checkedHoles closeResidual? kernelError
              addResidual checkedWitness code names leftHoleReason? f residualName profileE moduleE
              declarations calleeE codeE holesName readyOf bodyReadyName ns
          -- The array route: every hole is a `let` of a call of `Array.mkEmpty`,
          -- `Array.emptyWithCapacity`, `Array.push`, `Array.size`, `String.utf8ByteSize`,
          -- `String.decEq` or `String.Pos.Raw.get` (`arrayRouteHole`), the body has no once read
          -- and no header row together with ground statics (`Verdict.arrayAttempt`; at header
          -- rows over the linked function map), passes `ContractLine.check` and
          -- is searched again with node checks under `BodyProfile.array` at every ghost, without
          -- hole, and the definitions of the program at the C names of the operations are the
          -- externals of the table (`ArrayCallees.Externals`, by kernel reduction of each):
          -- `refines` states `ArrayCallRefines`
          -- (`Closing.Input.CalleeEntryReady.arrayCallRefines`). A body of the route that it does
          -- not take is rejected in G with the reason; another keeps the residual of the body
          -- validator. A body with increments that passes `ContractLine.checkCounted`
          -- (`countedLine`), whose holes call the operations or increment, or whose program
          -- defines an owned read (`ArrayCall.OwnedDefined`), is searched at
          -- `counted = true` (`BodyModule.validateAt`), and `refines` states
          -- `CountedArrayCallRefines` (`Closing.Input.CalleeEntryReady.countedArrayCallRefines`).
          -- At the inline-closure header (`arrayHeader`) under `BodyProfile.headerArray`.
          let arrayAttempt := Verdict.arrayAttempt closeResidual? checkedHoles headers evaluation
              recording cellReads contractHeader holes countedLine declaration code inputE programE
              entryReadyE calleeBodyE globalsE namesNodupE context codeE names moduleE declarations
              primitivesE functionsE addResidual bodyReadyName ns f filtered arrayHeader
          let contractArrayOr := Verdict.contractArrayOr closeResidual? checkedHoles headers
              statics cellReads contractHeader arrayHeader holes countedLine coveredContract
              declaration code programE evaluation inputE inline namesNodupE natArithNodes
              linksName ns f entryReadyE calleeBodyE addResidual bodyReadyName globalsE
              declarations primitivesE codeE filtered last? seen? contractArrayFound
          -- Each standalone table shares the body validator and its closing argument order.
          let tableAttempt (route : Verdict.TableRoute) :=
            Verdict.arrayAttempt closeResidual? checkedHoles headers evaluation
              recording cellReads contractHeader holes countedLine declaration code inputE programE
              entryReadyE calleeBodyE globalsE namesNodupE context codeE names moduleE declarations
              primitivesE functionsE addResidual bodyReadyName ns f filtered (table? := some route)
          if let some (staticsE, kernel) := ground? then
            groundStatics? := some (staticsE, statics, headerCalls?)
            pure kernel
          else if let some (names, kernel, claimKernel, cold, staticsName?, counted) := once? then
            onceRead? := some (names, claimKernel, cold, staticsName?, counted)
            pure kernel
          else if closeResidual?.isNone && !checkedHoles.isEmpty &&
              (cellReads.isEmpty || !contractHoles.isEmpty || !intArithNodes.isEmpty ||
                contractHeader) &&
              (contractHeader || holeCallees.isSome) &&
              (CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code ||
                countedLine || coveredContract) then
            -- A body taken at once reads or for its constructors or persistent increments
            -- (`ContractOnce.heapShapes`) keeps the residual of the body validator when the route
            -- does not take it, as before the route took such bodies.
            let newShapes := !cellReads.isEmpty || ContractOnce.heapShapes code || countedLine ||
              coveredContract
            let before ← Before.now
            let contractAttempt := Verdict.contractAttempt natToIntNode? programE evaluation inputE
                inline namesNodupE natArithNodes intArithNodes headers linksName countedLine
                cellReads ns f coveredContract entryReadyE calleeBodyE code addResidual
                bodyReadyName contractHeader globalsE declarations primitivesE codeE filtered
                newShapes natAbs (statics := statics)
            let attempt ← tryCatchThe Rejection contractAttempt fun rejection =>
              if newShapes then pure (.error rejection.reason) else throwThe Rejection rejection
            match attempt with
            | .ok (kernel, linksE, selectionArgs, cellsE?) =>
                contractSlices? := some (linksE, selectionArgs)
                contractCells? := cellsE?.map (·, cellReads)
                contractRoute := true
                contractNatToInt := natToIntNode?.isSome
                contractNatArith := !natArithNodes.isEmpty
                contractIntArith := !intArithNodes.isEmpty
                contractCounted := countedLine
                contractNatAbs := natAbs
                contractCovered := coveredContract
                if coveredContract then
                  contractWarmReason? :=
                    Verdict.warmReason? ns refinesName selectionArgs (cellReads.map (·.name))
                pure kernel
            | .error reason =>
                before.restore
                noteDropped (ns.str "contract route") reason
                if let some kept := keptOnce? then
                  reject "G (residual)" kept
                contractArrayOr false do
                  if newShapes then residualPath
                  else reject "S (selection)" (ContractModule.rejection contractModuleAttempt?
                    s!"callee: the contract route: {reason}")
          else
            if let some reason := keptOnce? then
              reject "G (residual)" reason
            match ← arrayAttempt with
            | some (.ok (kernel, externalsE, counted)) =>
                arrayExternals? := some externalsE
                arrayRoute := true
                arrayCounted := counted
                pure kernel
            | some (.error reason) =>
              noteDropped (ns.str "array route") reason
              contractArrayOr false (reject "G (residual)" s!"callee: the array route: {reason}")
            | none =>
              let some route := Verdict.TableRoute.ofBody? holes code
                | contractArrayOr true residualPath
              match ← tableAttempt route with
              | some (.ok (kernel, externalsE, _)) =>
                  tableProof? := some (route, externalsE)
                  arrayRoute := true
                  pure kernel
              | some (.error reason) =>
                  reject "G (residual)" s!"callee: the array route with {route.calls}: {reason}"
              | none => contractArrayOr true residualPath
    return ({ kernel, entryReadyE, calleeBodyE, namesNodupE, contractSlices?, contractNatToInt,
              contractNatArith, contractIntArith, contractCounted, contractNatAbs, contractCovered,
              contractCells?, contractWarmReason?, arrayExternals?, tableProof?, arrayCounted,
              contractArray? := ← contractArrayFound.get },
      { progress with contractRoute, arrayRoute, groundStatics?, onceRead? })

end CertiLean.Tactic.Certify.Verdict
