/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.ContractModule.TailClaim
public import CertiLean.Tactic.Certify.Warm.Module

/-!
# The premises of the claim of the contract module route

`callees` proves that every member is a callee of its generated body, and `premises` builds the arguments of
the claim theorem: the runtime, the selection, the tables, the callees and the checks that the kernel decides.
It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- At every entry world and entry heap, the callee of every member at the premise of the claim theorem after
`arguments`, from the body certificates `bodies`, with the shaped validator when `shapedOnce`. -/
def callees (request : Request) (plan : Plan) (table : Table) (bodies : Bodies) (shapedOnce : Bool)
    (claimType : Expr) (arguments : Array Expr) : TermElabM Expr := do
  let { header, .. } := request
  let { declarationsE, inputType, members, membersE, globalsE, primitivesE, arrayNodup?, counted, drops,
        natArith, intArith, natCalls, objectTags, tailMembers, once, tables,
        readsDropsRoute, .. } := plan
  let { calleeMembers, entryReadyOf, calleeBodyOf, staticsE, cellsE, natAbsTables, functionsE, .. } := table
  let { alone, .. } := bodies
  let calleesType ← binderAt claimType arguments
  let declarationOf := mkConst ``Closing.Input.declaration
  let calleesE ←
    withLocalDeclD `entry blockAllocation fun entry =>
    withLocalDeclD `entryHeap heapType fun entryHeap => do
      let p ← Module.memPredicate (← Meta.instantiateForall calleesType #[entry, entryHeap])
      let pMember ← withLocalDeclD `member inputType fun member =>
        mkLambdaFVars #[member] (mkApp p (mkApp declarationOf member)).headBeta
      let proofs ← members.toList.mapIdxM fun index member => do
        let programM := mkApp (mkConst ``Closing.Input.program) member.input
        let (runtimeM, profileM) ← memberRuntimeProfileWithObjectTags drops header member.input programM
          globalsE entry entryHeap natArith intArith natCalls (← arrayNodup? member.input) natAbsTables
            objectTags
        let idsM := (← inferType profileM).getAppArgs[2]!
        -- Reuse the partial-application proof in the generated callee.
        -- This avoids reducing the linked function map twice per member.
        let direct := counted && !tailMembers && !readsDropsRoute &&
          !calleeMembers.contains member.name
        if once || tables || direct then
          -- The callee of the line route (`LineCalleeReady.callee`, unfolded), with the premise
          -- on the cells of `Closing.Input.of_onceCellsCheck` by the kernel's check.
          let some callee ← unfoldDefinition?
              (← Module.generatedCalleeE true member.input member.ready programM runtimeM)
            | throwError "unexpected callee of {member.name}"
          let calleeArguments := callee.getAppArgs
          unless calleeArguments.size == 6 do throwError "unexpected callee {callee}"
          -- With the ground statics: the member of `members` and both tables' checks.
          if direct && !tables && !once then
            return (member.input, mkAppN (mkConst ``Closing.Input.CalleeEntryReady.countedCallee)
              #[member.input, calleeArguments[1]!, calleeArguments[2]!, programM, runtimeM,
                calleeArguments[5]!, idsM, declarationsE, primitivesE, functionsE,
                Module.lookupOf member, toExpr drops, mkApp2 (mkConst member.bodyReady) entry entryHeap])
          if tables then
            return (member.input, mkAppN
              (mkConst ``Closing.Input.CalleeEntryReady.tablesModuleCallee)
              #[member.input, calleeArguments[1]!, calleeArguments[2]!, membersE,
                ← Module.memOf membersE index, programM, runtimeM,
                calleeArguments[5]!, idsM, declarationsE, primitivesE, functionsE, staticsE,
                cellsE, toExpr counted, toExpr drops, Module.lookupOf member,
                ← WarmModule.boolCheck
                  (mkApp2 (mkConst ``Closing.Input.staticTableCheck) member.input staticsE),
                ← WarmModule.boolCheck
                  (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) member.input cellsE),
                mkApp2 (mkConst member.bodyReady) entry entryHeap])
          let checkedType ← mkEq (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) member.input
            cellsE) (mkConst ``Bool.true)
          let checked ← mkExpectedTypeHint
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
            checkedType
          let externs ← mkAppM ``And.right
            #[mkApp3 (mkConst ``Closing.Input.of_onceCellsCheck) member.input cellsE checked]
          -- With shaped members: the callee of the line route with its counted shaped body.
          if shapedOnce then
            let input ← Module.memOf membersE index
            return (member.input, ← ContractOnceShaped.callee (mkApp pMember member.input).headBeta
              callee (Module.lookupOf member) externs
              (mkApp2 (mkConst member.bodyReady) entry entryHeap)
              (if alone member.name then some input else none))
          return (member.input, mkAppN (mkConst ``Closing.Input.CalleeEntryReady.onceCallee)
            #[member.input, calleeArguments[1]!, calleeArguments[2]!, programM, runtimeM,
              calleeArguments[5]!, idsM, declarationsE, primitivesE, functionsE, cellsE,
              toExpr counted, Module.lookupOf member, externs,
              mkApp2 (mkConst member.bodyReady) entry entryHeap])
        if counted then
          let entryReadyM := entryReadyOf member
          let bodyM := calleeBodyOf member
          if readsDropsRoute then
            return (member.input, ← Module.existsCallee (mkApp pMember member.input).headBeta
              (Module.lookupOf member) (mkApp2 (mkConst member.bodyReady) entry entryHeap))
          -- With self calls in tail position at `tails = true` (`countedCalleeWith`).
          return (member.input, ← mkAppOptM
            (if tailMembers then ``Closing.Input.CalleeEntryReady.countedCalleeWith
              else ``Closing.Input.CalleeEntryReady.countedCallee)
            (#[none, some entryReadyM, some bodyM, some programM, some runtimeM, none, some idsM,
              some declarationsE, some primitivesE, some functionsE,
              some (Module.lookupOf member)] ++ (if tailMembers then #[none] else #[]) ++
              #[none, some (mkApp2 (mkConst member.bodyReady) entry entryHeap)]))
        let readyCallee := mkAppN (mkConst ``Closing.Input.LineCalleeReady.readyCallee)
          #[member.input, member.ready, programM, runtimeM, idsM, declarationsE, primitivesE,
            functionsE, Module.lookupOf member, mkApp2 (mkConst member.bodyReady) entry entryHeap]
        let .app (.const ``Nonempty _) type := (mkApp pMember member.input).headBeta
          | throwError "unexpected premise {calleesType}"
        return (member.input, mkApp2 (mkConst ``Nonempty.intro [1]) type readyCallee)
      let mapped ← mkAppOptM ``List.forall_mem_map
        #[none, none, some declarationOf, some membersE, some p]
      mkLambdaFVars #[entry, entryHeap]
        (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType pMember proofs])
  return calleesE

/-- The arguments of the claim theorem before the declaration of `f`. -/
structure Premises where
  /-- The type of the claim theorem. -/
  claimType : Expr
  /-- The arguments of the claim theorem up to the declaration of `f`. -/
  arguments : Array Expr
  /-- `Eq.refl true`. -/
  trueE : Expr
  /-- The kernel's check of the results that the bodies drop. -/
  bigLetsE : Expr
  /-- The lists of projected fields. -/
  setsE : Expr
  /-- The marking of the call positions. -/
  marksE : Expr

/-- The readiness of the value of a member at its entry. -/
def Table.value (table : Table) (member : Module.Member) : Expr :=
  mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) member.input (table.entryReadyOf member)

/-- The premises of the claim `names` of `plan`, with the shaped validator when `shapedOnce`. -/
def premises (request : Request) (plan : Plan) (table : Table) (bodies : Bodies) (names : Names)
    (shapedOnce : Bool) : TermElabM Premises := do
  let { context, header, linksE, linkedE, arrayExternals?, released, .. } := request
  let { declarationsE, inputType, inputE, programE, members, membersE, namesNodupE, arrays, array, counted,
        drops, natArith, natSelectedE, natSlicedE, intArith, arithSelectedE, arithSlicedE, natCalls, fields,
        sets, markEntries, markedNamesList, markedTables, tailMembers, once, tables,
        readsDropsRoute, .. } := plan
  let { entryReadyOf, staticsE, cellsE, noModE, selectionE, slicedE, intSelectedE, intSlicedE, natAbsNode?,
        natAbsTables, .. } := table
  let { claimTheorem, entryReadyE, excludedE, checkedE, .. } := names
  let { signatureE?, .. } := bodies
  let claimType ← inferType (mkConst claimTheorem)
  -- `callees`: at every entry world and entry heap, `Nonempty (ReadyCallee ...)` of every
  -- declaration of the module, at the predicate of the premise of the claim theorem, from the
  -- proof for every member over the program of `f` (`Closing.Input.LineCalleeReady.readyCallee`)
  -- by `List.forall_mem_map`.
  let runtimeArguments ←
    if tables && drops && intArith && !natArith && !natAbsTables then
      if header then headerRuntime programE else baseArgs false programE
    else if (drops && (natArith || intArith) && !header && !fields) || tables then pure #[]
    else if drops && !header then baseArgs false programE
    else if counted && natArith then baseArgs header programE
    else if header && natArith then ContractHeader.claimBaseArgs true true programE
    else if header then headerRuntime programE
    else if once && !natArith && !intArith && !fields then baseArgs false programE
    else pure #[]
  -- With the Nat arithmetic at once reads, at the inline-closure header or with count steps
  -- (`natArithOnceModuleCallRefinesOver_linked`): `counted` with the premises `noMod` and
  -- `intFree`, decided by the kernel.
  let overOnce := once && natArith && (header || counted)
  let readiness := members.toList.map fun member => (member.input, member.ready)
  -- At the reads of the `Array` table: the arguments of
  -- `countedContractArrayModuleCallRefinesOver_linked` before `callees`, with `unlinked` (no link
  -- names an operation of the table, `Closing.Input.notLinked_of_all` by `decide`) and `changes` by
  -- `rfl`, the base runtime, the projection
  -- identifiers and the `lean_is_scalar` layer of `baseArgs false` at the LP64 header and of
  -- `headerRuntime` at the inline-closure header, the externals of the table from the hook
  -- `arrayExternals?`, `notArray` and `membersNotArray` by `decide` and `notExtern` from the entry facts, at
  -- `drops = true`; with self calls in tail position (`tailMembers`) those of
  -- `countedContractArrayModuleCallRefinesOverWith_linked` at `tails = true`.
  let arrayArguments ← if released then
      ReleasedRoute.arguments #[inputE, entryReadyE, membersE, linksE, linkedE]
        (← if header then headerRuntime programE else baseArgs false programE)
        #[selectionE, slicedE, Calls.natToIntIdsE, natSelectedE, natSlicedE] namesNodupE linksE
        arrays tailMembers (arrayExternals?.map (· programE namesNodupE))
    else if !array then pure #[] else do
    let some externalsOf := arrayExternals? | throwError "array: no proof of the externals"
    let notLinkedE := mkApp (mkConst ``CertiLean.EndToEnd.Closing.Input.notLinked_of_all) linksE
    let unlinked := mkApp notLinkedE
      (← mkDecideProof (← whnf (← inferType notLinkedE)).bindingDomain!)
    let base ← if header then headerRuntime programE else baseArgs false programE
    let mut arguments := #[inputE, entryReadyE, membersE, linksE, linkedE, unlinked, base[0]!,
      base[2]!, base[1]!, selectionE, slicedE, Calls.natToIntIdsE, natSelectedE, natSlicedE,
      namesNodupE, ← externalsOf programE namesNodupE,
      mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)]
    arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
    arguments := arguments.push (← Module.notExterns (← binderAt claimType arguments) readiness)
    arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
    arguments := arguments.push (mkConst ``Bool.true)
    pure (if tailMembers then arguments.push (mkConst ``Bool.true) else arguments)
  let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let arguments ← if array then pure arrayArguments
    else if readsDropsRoute then
      pure #[inputE, entryReadyE, trueE, membersE, linksE, linkedE, selectionE, slicedE,
        intSelectedE, Calls.natToIntIdsE, intSlicedE, natSelectedE, natSlicedE]
    else if let some signatureE := signatureE? then do
      -- With shaped members: the signature, `moduleChecked` and `primResults`, decided by the
      -- kernel.
      let arguments := #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
        #[selectionE, slicedE, Calls.natToIntIdsE, signatureE]
      let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
      pure (arguments.push (← mkDecideProof (← binderAt claimType arguments)))
    else if overOnce then do
      let arguments := #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
        #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE, natSelectedE,
          natSlicedE, toExpr counted]
      let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
      pure (arguments.push (← mkDecideProof (← binderAt claimType arguments)))
    else pure <| if counted then
      #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
        (if drops && (natArith || intArith || natAbsTables) && !fields then
          #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE]
        else #[selectionE, slicedE, Calls.natToIntIdsE]) ++
        ((natAbsNode?.map (·.claimArgs)).getD #[]) ++
        (if natArith && intArith then #[natSelectedE, natSlicedE, arithSelectedE, arithSlicedE]
          else if natArith then #[natSelectedE, natSlicedE]
          else if drops && (intArith || natAbsTables) then #[arithSelectedE, arithSlicedE]
          else #[]) ++
        (if drops && (((!natArith || header || fields) && !intArith) || tables) then
          #[mkConst ``Bool.true]
          else #[])
    else #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
      #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE] ++
      (if natArith then #[natSelectedE, natSlicedE, noModE]
        else if intArith then #[arithSelectedE, arithSlicedE] else #[])
  -- At once reads: the table and `undeclared`, decided by the kernel; with the ground statics,
  -- both tables.
  let arguments ← if once || tables then do
      let arguments := if tables then arguments ++ #[staticsE, cellsE] else arguments.push cellsE
      let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
      -- With shaped members: `cellResults`, decided by the kernel, and no excluded name.
      if shapedOnce then
        let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
        pure (arguments ++ #[excludedE, checkedE])
      else pure arguments
    else pure arguments
  let calleesE ← callees request plan table bodies shapedOnce claimType arguments
  -- `notExtern` (at the reads of the `Array` table before `callees`), from the entry facts of the members;
  -- `lines` by `Closing.Input.contractModuleLines` from the bodies of the members (`rfl`) and the
  -- readiness of each member (`values`).
  let arguments := arguments.push calleesE
  -- At the reads of the `Array` table with self calls in tail position, and with releases of
  -- objects of any kind: `nodups`, the distinct names of the declarations and of the parameters of
  -- each, decided by the kernel.
  let arguments ← if array then do
      let nodups ← if tailMembers || released then
          pure #[← mkDecideProof (← binderAt claimType arguments)]
        else pure #[]
      pure (arguments ++ nodups ++ #[checkedE, excludedE])
    else do
    let notExtern ← Module.notExterns (← binderAt claimType arguments) readiness
    -- With self calls in tail position: the distinct names of the declarations and of the
    -- parameters of each (`namesNodup`, `parameterNamesNodup`), decided by the kernel.
    let decided ← if tailMembers then do
        let namesNodup ← mkDecideProof (← binderAt claimType (arguments.push notExtern))
        pure #[notExtern, namesNodup,
          ← mkDecideProof (← binderAt claimType (arguments ++ #[notExtern, namesNodup]))]
      else pure #[notExtern]
    pure (arguments ++ decided ++
      (if shapedOnce then #[] else if counted && !once then #[checkedE, excludedE]
        else #[excludedE]))
  let codeType := mkApp (mkConst ``Lean.Compiler.LCNF.Code)
    (mkConst ``Lean.Compiler.LCNF.Purity.impure)
  let testE ← if readsDropsRoute then
      withLocalDeclD `code codeType fun code => mkLambdaFVars #[code]
        (mkApp4 (mkConst ``ContractLine.checkCountedWith) (mkConst ``Bool.true) excludedE checkedE
          (mkApp (mkConst ``ContractLine.readPrefixRest) code))
    else if drops then
      pure (mkApp3 (mkConst ``ContractLine.checkCountedWith) (mkConst ``Bool.true) excludedE
        checkedE)
    else pure (mkApp2 (mkConst (if counted then ``ContractLine.checkCounted
      else ``ContractLine.check)) excludedE checkedE)
  let value := table.value
  -- `Closing.Input.contractModuleLines` at the test `test` of the bodies: `rfl` at each member,
  -- with the readiness of each member (`values`).
  let moduleLines (test : Expr) : TermElabM Expr := do
    let linesOf := mkApp2 (mkConst ``Closing.Input.contractModuleLines) membersE test
    let linesOfType ← inferType linesOf
    let memberLines ← Module.forallMem inputType
      (← Module.memPredicate (← binderAt linesOfType #[]))
      (members.toList.map fun member =>
        (member.input, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
          (mkConst ``Bool.true)))
    let values ← Module.forallMem inputType
      (← Module.memPredicate (← binderAt linesOfType #[memberLines]))
      (members.toList.map fun member => (member.input, value member))
    return mkApp2 linesOf memberLines values
  let arguments ← if shapedOnce then pure arguments else
    pure (arguments.push (← moduleLines testE))
  -- With drops: the names `bigResultNames` of the module and the bodies of its names
  -- (`bigResultMembers_sound (bigResultNames_members _)`, for every module; away from the header
  -- the drops claim with the Nat arithmetic fixes them), then `bigLets`, `countedBigLetsModule` at
  -- those names (with projected fields `fields`, `deepSetsModule` at the lists `sets`), decided
  -- by the kernel.
  let namesE := mkApp (mkConst ``bigResultNames) declarationsE
  let bigLetsE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let setsE := toExpr sets
  -- At the marked route and at the reads of the `Array` table: the names `markedNames` and
  -- the marking `marksOf (closingMarks P)` as literals.
  let marksE := mkApp (mkConst ``marksOf) (toExpr markEntries)
  let markedNamesE := toExpr markedNamesList
  -- At the reads of the `Array` table: `immediateBigLets` of every body at the locals that it drops
  -- or passes at a marked position of a call, by `Closing.Input.contractModuleLines`.
  let immediateE ← if !array || released then pure bigLetsE else do
    moduleLines (← withLocalDeclD `code codeType fun code => do
      mkLambdaFVars #[code] (mkApp3 (mkConst ``immediateBigLets) declarationsE
        (← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``countedDecIds) code,
          mkApp2 (mkConst ``countedCallIdsAt) marksE code]) code))
  let arguments := if released then arguments
    else if array then arguments ++ #[marksE, bigLetsE, immediateE]
    else if readsDropsRoute then arguments
    else if markedTables then arguments ++ #[markedNamesE, marksE, bigLetsE]
    else if drops && (((natArith || intArith) && !header && !fields) || tables) then
      arguments.push bigLetsE
    else if drops then
      arguments ++ #[namesE,
        mkApp3 (mkConst ``bigResultMembers_sound) declarationsE namesE
          (mkApp (mkConst ``bigResultNames_members) declarationsE)] ++
        (if fields then #[setsE] else #[]) ++ #[bigLetsE]
    else arguments
  -- With the calls of the table: the distinct definition names of the program, its externals of
  -- the table (`Verdict.natExternalsAt`) and the function map without names of the table
  -- (`Closing.Input.contractModuleFunctionsNat_natCallOp`, whose premises on the names of the
  -- declarations and of the links the kernel decides).
  let arguments ← if natCalls then do
      let natFunctionsOf := if intArith then
          mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatInt_natCallOp)
            #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
              arithSelectedE]
        else mkAppN (mkConst ``Closing.Input.contractModuleFunctionsNat_natCallOp)
          #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE]
      let natFunctionsType ← inferType natFunctionsOf
      let notOwn ← mkDecideProof (← binderAt natFunctionsType #[])
      let notMember ← mkDecideProof (← binderAt natFunctionsType #[notOwn])
      let unlinked ← mkDecideProof (← binderAt natFunctionsType #[notOwn, notMember])
      pure (arguments ++ #[namesNodupE, ← Verdict.natExternalsAt programE context.evaluation,
        mkApp3 natFunctionsOf notOwn notMember unlinked])
    else pure arguments
  return { claimType, arguments, trueE, bigLetsE, setsE, marksE }

end CertiLean.Tactic.Certify.ContractModule
