/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.ContractModule.Table
import CertiLean.Tactic.Certify.Contract.ModuleDocs

/-!
# The body certificates of the contract module route

`certifyBodies` certifies the body of every member at every entry world and entry heap, by the body validator
or, with members that have object `cases` on a parameter, by the counted shaped validator. It is meta code and
states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The certificates of the bodies: the kernel cost of every theorem so far, the signature of the shapes when
the shaped validator is used, and the members that it certifies alone. -/
structure Bodies where
  /-- The theorems with the heartbeats of the kernel. -/
  costs : Array (Name × Nat)
  /-- The signature of the shapes of the members. -/
  signatureE? : Option Expr
  /-- Whether a member is certified alone, at the table without its own name. -/
  alone : Name → Bool

/-- The certificate of the body of every member of `plan` over `table`, with the shaped validator when
`shapedOnce`. It throws when a validator leaves a hole in a body. -/
def certifyBodies (request : Request) (plan : Plan) (table : Table) (shapedOnce : Bool) :
    TermElabM Bodies := do
  let { hooks, context, header, .. } := request
  let { declarations, declarationsE, ns, costs, inputE, members, globalsE, primitivesE, namesNodupE,
        arrayNodup?, array, counted, drops, natArith, intArith, natCalls, absExternal, objectTags, fields,
        tails, tailMembers, selfTails, reads, countedReads, once, tables, readsDropsRoute, .. } := plan
  let { calleeMembers, noPointers, staticsName, staticsE, cellsE, mixed?, natAbsTables, functionsE,
        otherTargets, targets, targetNames, otherNames, .. } := table
  let mut costs := plan.costs
  let onceNames := (reads.map (·.name)).toArray
  -- With members that have an object `cases` on a parameter at once reads, or at none, at the
  -- inline-closure header (`shapedOnce`): the signature of their shapes (`Module.addSignature`),
  -- and every member certified by the counted shaped validator (`ContractOnceShaped`).
  -- With count steps and no once reads: the members with self tail calls that call no other
  -- member (`ContractOnceShaped.tailLeaves`, at the targets other than the members), each
  -- certified alone; the route needs one.
  let shapedFlags := shapedOnce && header && once && !drops && !natArith && !intArith &&
    !fields && !array && !selfTails
  let leaves ← if shapedFlags && counted && !countedReads then
      ContractOnceShaped.tailLeaves declarations otherNames
    else pure []
  let shapedOnce := shapedFlags && (!counted || !leaves.isEmpty)
  let shaped ← if shapedOnce then
      pure ((← ContractOnceShaped.members declarations targetNames onceNames leaves) ++ leaves)
    else pure []
  let alone (name : Name) : Bool := leaves.any (·.declaration.name == name)
  if shapedOnce && shaped.isEmpty then
    throwError "no member of the module of {context.f} has an object `cases` on a parameter \
      that the shaped validator takes (`Shaped.memberShape?`); members with an increment or a \
      decrement that is not persistent: {ContractOnceShaped.countedNames declarations}"
  -- The members that pass a parameter to a shaped member claim it too (`claimMembers`).
  let claims ← if shapedOnce then ContractOnceShaped.claimMembers declarations shaped
    else pure []
  if shapedOnce then
    if let some (caller, callee, localId) :=
        ContractOnceShaped.unclaimedCall? declarations (shaped ++ claims) then
      throwError "the call of {callee} in the body of {caller} passes the local \
        {localId.name} at a parameter whose shape the signature of the module claims, and the \
        shape context of {caller} claims no shape for that local, so the shape checker \
        (`checkModule`) rejects the call (`argumentsFit`)"
  let signatureE? ← if shapedOnce then
      some <$> Module.addSignature hooks context.f (shaped ++ claims)
    else pure none
  -- `CalleeBodyReady` of each member at every entry world and entry heap.
  for member in members do
    if let some signatureE := signatureE? then
      let programM := mkApp (mkConst ``Closing.Input.program) member.input
      let codeM := mkApp (mkConst ``Closing.Input.code) member.input
      -- A leaf with self tail calls: alone, at the table without its own name.
      let leaf := alone member.name
      let declarationM := mkApp (mkConst ``Closing.Input.declaration) member.input
      let memberFunctionsE ← if leaf then
          mkAppM ``EndToEnd.functionsWithout
            #[← mkAppM ``Signature.name #[← mkAppM ``Decl.toSignature #[declarationM]], functionsE]
        else pure functionsE
      let memberP ← if leaf then
          mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) [declarationM]
        else pure declarationsE
      let targetsM ← mkListLit (mkApp2 (mkConst ``CallTarget) programM memberFunctionsE)
        (if leaf then otherTargets programM memberFunctionsE else targets programM)
      let moduleE := mkApp5 (mkConst ``BodyModule.mk) programM memberFunctionsE targetsM staticsE
        (← mkListLit (mkApp (mkConst ``OnceTarget) programM)
          (← reads.mapM fun read => Once.targetE member.input read))
      let some declaration := declarations.find? (·.name == member.name)
        | throwError "no declaration of the member {member.name}"
      let .code code := declaration.value
        | throwError "the member {member.name} has no body"
      let parameters? := (shaped.find? (·.declaration.name == member.name)).map fun shapedMember =>
        shapedMember.parameter :: shapedMember.others.map (·.1)
      let shapesE := Module.memberShapesE signatureE member
      let (type, value, witness) ←
        withLocalDeclD `entry blockAllocation fun entry =>
        withLocalDeclD `entryHeap heapType fun entryHeap => do
          let (runtimeE, profileE) ← memberRuntimeProfile drops header member.input programM
            (if leaf then mkApp (mkConst ``GlobalInfo.ofDecls) memberP else globalsE) entry
            entryHeap natArith intArith
          let calleeE ← Module.generatedCalleeE true member.input member.ready programM runtimeE
          let search : Body.SearchContext :=
            { profile := profileE, module := moduleE, P := memberP, callee := calleeE,
              targetNames := if leaf then otherNames else targetNames, checkNodes := false,
              onceNames, counted := true }
          let some (witnessE, text) ←
              ContractOnceShaped.witness search member.name parameters? code codeM
            | throwError "the counted shaped search leaves holes in the body of the member \
                {member.name}"
          let inline := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
            (mkConst ``Bool.true)
          let layerE ← mkAppM ``Option.some #[mkAppN
            (mkConst ``Closing.Input.headerContractObjectTagLayer)
            #[member.input, inline, entry, entryHeap]]
          let validE ← mkAppM ``BodyModule.validateCountedShapedAtWith
            #[mkConst ``checkObjectCases, toExpr leaf, ContractOnceShaped.leafE,
              profileE, moduleE, layerE, shapesE, memberP, calleeE, witnessE, codeM]
          let (type, value) ← ContractOnceShaped.bodyReady
            (mkApp (mkConst ``Closing.Input.programCertificate) member.input) validE
          return (← mkForallFVars #[entry, entryHeap] type,
            ← mkLambdaFVars #[entry, entryHeap] value, text)
      let aloneText := s!", alone (the declaration list `[{member.name}]`, the table without \
        `{member.name}` (`EndToEnd.functionsWithout`), its self calls in tail position as holes)"
      let heartbeats ← hooks.addTheorem member.bodyReady type value
        s!"The body of the member `{member.name}` of the module of `{context.f}` passes at every \
          entry world and entry heap `BodyModule.validateCountedShapedAtWith checkObjectCases \
          {leaf}` with the leaf check `ContractLine.checkCounted [] []`, at the shape context of \
          its name in `{ns ++ `signature}`, on the witness {witness}, with the once reads of \
          `{ns ++ `cells}`{if leaf then aloneText else ""}."
      costs := costs.push (member.bodyReady, heartbeats)
      continue
    let programM := mkApp (mkConst ``Closing.Input.program) member.input
    let certificateM := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    -- At `readsDropsRoute`, the rest of the body after its field reads.
    let codeM := mkApp (mkConst ``Closing.Input.code) member.input
    let codeM := if readsDropsRoute then mkApp (mkConst ``ContractLine.readPrefixRest) codeM
      else codeM
    let targetType := mkApp2 (mkConst ``CallTarget) programM functionsE
    let targetsM ← mkListLit targetType (targets programM)
    -- At once reads, the once targets of the reads (`Once.targetE`), with the ground statics.
    let moduleE ← if once || tables then
        pure (mkApp5 (mkConst ``BodyModule.mk) programM functionsE targetsM staticsE
          (← mkListLit (mkApp (mkConst ``OnceTarget) programM)
            (← reads.mapM fun read => Once.targetE member.input read)))
      else pure (mkApp3 (mkConst ``BodyModule.ofTargets) programM functionsE targetsM)
    -- The inline-closure header has no filtered input (`Closing.Input.unfiltered_of_inline`).
    let filteredText ← if header then pure "" else
      pure (Module.profileDoc (← Module.inputFiltered member.input)
        (if array then "BodyProfile.contractArray"
          else if drops then
            (if absExternal then "BodyProfile.natAbsCallAt"
              else if natAbsTables && natArith then "BodyProfile.natArithNatAbsAt"
              else if natAbsTables then "BodyProfile.natAbsAt"
              else if natCalls && intArith then "BodyProfile.natCallIntArithAt"
              else if mixed?.isSome then "BodyProfile.natCallMixedAt"
              else if natCalls then "BodyProfile.natCallAt"
              else if natArith && intArith then "BodyProfile.natIntArithAt"
              else if natArith then "BodyProfile.natArithAt"
              else if intArith then "BodyProfile.intArithAt" else "BodyProfile.contractWith")
          else if natArith then "BodyProfile.natArith"
          else if intArith then "BodyProfile.intArith" else "BodyProfile.contract"))
    let cellsText := if tables then s!" The body reads the ground statics of `{staticsName}`\
        {if reads.isEmpty then "" else s!" and the once cells of `{ns ++ `cells}`"} \
        (`CalleeBodyReadyWith` at those tables), over the function map \
        `Closing.Input.{if natArith && natAbsTables then "contractModuleTableFunctionsNatNatAbs"
          else if natAbsTables then "contractModuleTableFunctionsNatAbs"
          else if natArith && intArith then "contractModuleTableFunctionsNatInt"
          else if natArith then "contractModuleTableFunctionsNat"
          else if intArith then "contractModuleTableFunctionsInt"
          else "contractModuleTableFunctions"}`, which has no function at their names."
      else if once then s!" The body reads the once cells of `{ns ++ `cells}` through \
        their once targets (`CalleeBodyReadyWith` at that table), over the function map \
        `Closing.Input.{if natArith then "contractModuleCellFunctionsNat"
          else if intArith then "contractModuleCellFunctionsInt"
          else "contractModuleCellFunctions"}`, which has no function at their names."
      else ""
    -- The witness without node checks, else with them: the kernel's evaluation of the validator
    -- checks the nodes, so it may reject the first (as in `Module.memberShapedReady`). With the
    -- calls of the table only with them: the search yields their `arrayCall` nodes only then. With
    -- drops the node checks take the decrements of `BodyModule.validateAtWith` (`drops`).
    let mut heartbeats? : Option Nat := none
    -- With an absolute value or a mixed decrement, first try the whole witness using the
    -- predicted Nat operations. Without prediction an unchecked search stops at the
    -- first table call, before validation can retry with per-node checks.
    for checkNodes in (if array || (natCalls && !absExternal && mixed?.isNone) || objectTags then [true]
        else [false, true]) do
      let (type, value, witness) ←
        withLocalDeclD `entry blockAllocation fun entry =>
        withLocalDeclD `entryHeap heapType fun entryHeap => do
          -- At a filtered input, the profile at the header of its certificate
          -- (`ContractHeader.runtimeProfileOf`, `Module.profileAtInput`).
          let (runtimeE, profileE) ← match mixed? with
            | some node =>
              node.mixedRuntimeProfile inputE member.input programM globalsE
                entry entryHeap namesNodupE
            | none =>
              memberRuntimeProfileWithObjectTags drops header member.input programM
                globalsE entry entryHeap natArith intArith natCalls
                (← arrayNodup? member.input) natAbsTables objectTags
          let calleeE ← Module.generatedCalleeE (!calleeMembers.contains member.name) member.input
            member.ready programM runtimeE
          let searchContext : Body.SearchContext :=
            { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE, targetNames,
              checkNodes, onceNames, counted, drops, predictNat := natCalls }
          let (witness, holes) ← (Body.search searchContext codeM).run #[]
          -- With self calls in tail position the holes are those self calls
          -- (`BodyProfile.checkSelfTails`); in a module of several definitions a hole that is not
          -- one is the module route's rejection of the witness.
          let holesError : MetaM Unit := do
            let nodes := if checkNodes then
                " with node checks" ++ memberHolesText context.evaluation member.name witness
              else ""
            throwError "the witness {Body.witnessFormat witness} of the member {member.name} has \
              holes under the contract profile{nodes}"
          unless holes.isEmpty || selfTails do holesError
          let witnessE ← Body.witnessExpr witness
          let tailsChecked ← if selfTails then
              mkAppM ``BodyProfile.checkSelfTails #[profileE, calleeE, witnessE, codeM]
            else pure (mkConst ``Bool.true)
          if tailMembers then
            unless ← Body.kernelTrue tailsChecked do holesError
          if tails then
            unless ← Body.kernelTrue tailsChecked do
              throwError "a body under a hole of the witness {Body.witnessFormat witness} of the \
                member {member.name} is not a self call in tail position that the emitter writes \
                in place with the parameters assigned in order (`selfTailCheck`) or through \
                temporaries (`selfTailBufferedCheck`)"
          let joinedE ← Body.joinedCallee calleeE
          let valid ← if selfTails then
              mkAppM ``BodyModule.checkAtWith
                #[profileE, moduleE, declarationsE, joinedE, mkConst ``Bool.true,
                  mkConst ``Bool.true, witnessE, codeM]
            else if drops then
              mkAppM ``BodyModule.validateAtWith
                #[profileE, moduleE, declarationsE, joinedE, mkConst ``Bool.true,
                  mkConst ``Bool.true, witnessE, codeM]
            else if counted then
              mkAppM ``BodyModule.validateAt
                #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeM]
            else
              mkAppM ``BodyModule.validate
                #[profileE, moduleE, declarationsE, calleeE, witnessE, codeM]
          let idsE := (← inferType profileE).getAppArgs[2]!
          let identPair ← mkAppM ``Prod #[mkConst ``Clight.Ident, mkConst ``Clight.Ident]
          let noCells ← mkListLit (← mkAppM ``Prod
            #[mkConst ``Name, ← mkAppM ``Prod #[mkConst ``Lean.Expr, identPair]]) []
          let type ← if drops then
              mkAppM ``CalleeBodyReadyWith
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  joinedE, mkConst ``Bool.true, if tables then staticsE else noPointers,
                  if tables then cellsE else noCells, toExpr selfTails, mkConst ``Bool.true,
                  codeM]
            else if once || tables then
              mkAppM ``CalleeBodyReadyWith
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  joinedE, toExpr counted, staticsE, cellsE, mkConst ``Bool.false,
                  mkConst ``Bool.false, codeM]
            else if counted then
              mkAppM ``CalleeBodyReadyAt
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  calleeE, mkConst ``Bool.true, noPointers, codeM]
            else
              mkAppM ``CalleeBodyReady
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  calleeE, codeM]
          let goal ← mkFreshExprMVar type
          let trueProof (check : Expr) : MetaM Expr := do
            mkExpectedTypeHint
              (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
              (← mkEq check (mkConst ``Bool.true))
          let proofs ← if selfTails then pure #[← trueProof valid, ← trueProof tailsChecked]
            else pure #[← trueProof valid]
          Body.applyWith goal.mvarId!
            (if selfTails then ``BodyModule.checkAtWith_sound_selfTails
              else if drops then ``BodyModule.validateAtWith_sound
              else if counted then ``BodyModule.validateAt_sound else ``BodyModule.validate_sound)
            proofs
          let value ← instantiateMVars goal
          return (← mkForallFVars #[entry, entryHeap] type,
            ← mkLambdaFVars #[entry, entryHeap] value, Body.witnessFormat witness)
      -- The kernel's rejection may be a runtime exception (deep recursion), which `catch` skips.
      let added? ← attemptOr
        (some <$> hooks.addTheorem member.bodyReady type value
          ((if absExternal then
              s!"The counted body of `{member.name}` at `BodyProfile.natAbsCallAt` over \
                the selected arithmetic map and absolute-value header with empty tables, \
                checked with drops on witness `{witness}`."
            else if tails then tailBodyReadyDoc context.f witness
            else if tailMembers && !array then
              tailMemberBodyReadyDoc context.f member.name witness natCalls
            else bodyReadyDoc header context.f member.name witness natArith counted intArith drops
              natCalls array tailMembers) ++ cellsText ++ filteredText ++
            (if readsDropsRoute then " The witness is the one of the rest of the body after its \
              field reads (`ContractLine.readPrefixRest`)." else "")))
        fun e => do
          if checkNodes then throw e else pure none
      if let some heartbeats := added? then
        heartbeats? := some heartbeats
        break
    let some heartbeats := heartbeats?
      | throwError "the body validator does not certify the body of the member {member.name}"
    costs := costs.push (member.bodyReady, heartbeats)
  return { costs, signatureE?, alone }

end CertiLean.Tactic.Certify.ContractModule
