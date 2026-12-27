/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.ContractModule.Bodies

/-!
# The claim of the contract module route and its tail form

`claimOf` names the claim and its theorem for a plan, and `tailClaim` states the claim of one definition whose
only calls of itself are in tail position. It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The claim of the route with its theorem and its names. -/
structure Names where
  /-- The claim. -/
  claim : Name
  /-- Its theorem. -/
  claimTheorem : Name
  /-- The readiness of `f` at its entry. -/
  entryReadyE : Expr
  /-- The empty list of excluded names. -/
  excludedE : Expr
  /-- The type of a declaration. -/
  impureDecl : Expr
  /-- The empty list of checked declarations. -/
  checkedE : Expr
  /-- The name of the claim in the environment. -/
  refinesName : Name
  /-- The name of the claim at the reached memories. -/
  reachedName? : Option Name

/-- The names of the claim for `plan`, with the shaped validator when `shapedOnce`. -/
def claimOf (request : Request) (plan : Plan) (table : Table) (shapedOnce : Bool) : Names :=
  let { header, released, beside, .. } := request
  let { ns, first, builder, array, counted, drops, natArith, intArith, natCalls, absExternal, objectTags,
        fields, forward, markedTables, tailMembers, once, tables, readsDropsRoute, .. } := plan
  let { entryReadyOf, natAbsTables, .. } := table
  let (claim, claimTheorem) := if released then ReleasedRoute.claimNames header
    else if absExternal then
      (``Closing.Input.CountedDropsNatAbsCallRefines,
        if intArith then ``Closing.Input.CalleeEntryReady.countedDropsNatAbsIntCallRefines
        else ``Closing.Input.CalleeEntryReady.countedDropsNatAbsCallRefines)
    else if shapedOnce then
      (``EndToEnd.HeaderContractOnceShapedModuleCallRefines,
        ``Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked)
    else if readsDropsRoute then
      (``EndToEnd.HeaderCountedDropsNatArithScalarCallRefines,
        ``Closing.Input.CalleeEntryReady.countedDropsNatArithReadsCallRefines_linked)
    else claimNames header natArith counted intArith drops once tables fields natCalls array
      natAbsTables markedTables
  -- Several members with self calls in tail position: the same claim `claim`, from the module
  -- claim at `tails = true`.
  let claimTheorem := if builder then
      ``Closing.Input.LineCalleeReady.intBuilderCallRefines
    else if forward && markedTables && intArith then
      ``Closing.Input.CalleeEntryReady.forwardingTables
    else if objectTags then
      ``Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOverWithBoxes_linked
    else if released || !tailMembers then claimTheorem
    else if array then
      ``Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked
    else if fields then
      ``Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked
    else if natCalls then
      ``Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked
    else ``Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked
  let entryReadyE := if builder then first.ready else entryReadyOf first
  let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
  let impureDecl :=
    mkApp (mkConst ``Lean.Compiler.LCNF.Decl) (mkConst ``Lean.Compiler.LCNF.Purity.impure)
  let checkedE := mkApp (mkConst ``List.nil [0]) impureDecl
  let refinesName := if released then ns ++ `released else ns ++ `refines
  let reachedName? := if beside then none else some (ns ++ `refines_reached)
  { claim, claimTheorem, entryReadyE, excludedE, impureDecl, checkedE, refinesName, reachedName? }

/-- The claim of a plan with `tails`, one definition whose self calls are in tail position. -/
def tailClaim (request : Request) (plan : Plan) (table : Table) (bodies : Bodies) (names : Names) :
    TermElabM (Array (Name × Nat)) := do
    let { hooks, context, header, linksE, linkedE, .. } := request
    let { declarationsE, ns, costs, inputE, programE, first, globalsE, primitivesE, counted, drops,
          natArith, natSelectedE, natSlicedE, intArith, fields, sets, scalar, .. } := plan
    let { selectionE, slicedE, intSelectedE, intSlicedE, functionsE, .. } := table
    let { claim, entryReadyE, excludedE, checkedE, refinesName, reachedName?, .. } := names
    let { costs, .. } := bodies
    -- With self calls in tail position (`tails`): the claim `claim` of the module of the declaration
    -- alone by `Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`, whose
    -- `callees` is `Closing.Input.CalleeEntryReady.countedTailCallee` at the body of `f` and whose
    -- `line` and `bigLets` the kernel decides; with the deep sets (`fields`) by
    -- `Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked` at the names
    -- `bigResultNames`, their bodies (`bigResultMembers_sound`) and the lists `sets`, whose
    -- `deepSetsModule` the kernel decides.
    let bodyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE first.ready
    let programM := mkApp (mkConst ``Closing.Input.program) inputE
    let calleesE ←
      withLocalDeclD `entry blockAllocation fun entry =>
      withLocalDeclD `entryHeap heapType fun entryHeap => do
        let (runtimeE, profileE) ← memberRuntimeProfile drops header inputE programM globalsE
          entry entryHeap natArith intArith
        let idsE := (← inferType profileE).getAppArgs[2]!
        mkLambdaFVars #[entry, entryHeap]
          (← mkAppOptM ``Closing.Input.CalleeEntryReady.countedTailCallee
            #[none, some entryReadyE, some bodyE, some programM, some runtimeE, none, some idsE,
              some declarationsE, some primitivesE, some functionsE, none,
              some (mkApp2 (mkConst first.bodyReady) entry entryHeap)])
    let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let namesE := mkApp (mkConst ``bigResultNames) declarationsE
    let setsE := toExpr sets
    let (tailTheorem, tailText) := if fields then
        (``Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked,
          "deepSetsNatArithTailCallRefines_linked")
      else (``Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked,
        "countedDropsNatArithTailCallRefines_linked")
    let proof := mkAppN (mkConst tailTheorem)
      (#[inputE, entryReadyE, linksE, linkedE, selectionE, slicedE, intSelectedE,
        Calls.natToIntIdsE, intSlicedE, natSelectedE, natSlicedE,
        mkApp (mkConst ``Closing.Input.function) inputE, calleesE, checkedE, excludedE, trueE] ++
        (if fields then
          #[namesE, mkApp3 (mkConst ``bigResultMembers_sound) declarationsE namesE
            (mkApp (mkConst ``bigResultNames_members) declarationsE), setsE, trueE]
        else #[trueE]))
    let type := mkAppN (mkConst claim)
      (#[programE, declarationsE] ++ (if fields then #[setsE] else #[]) ++
        #[mkConst (ns ++ `function), mkConst (ns ++ `declaration), mkConst (ns ++ `code)])
    return costs ++ (← DropsInitialClaim.add hooks refinesName reachedName? scalar inputE
      (mkConst (ns ++ `declaration)) type proof
      (refinesDoc header ns context.f (ns ++ `declaration) natArith counted intArith drops
          (fields := fields) ++
        s!" The body's calls of `{context.f}` are self calls in tail position, which restart the \
          function at its start: `Closing.Input.CalleeEntryReady.{tailText}` at the body \
          `{first.bodyReady}` \
          (`Closing.Input.CalleeEntryReady.countedTailCallee`), over the function map \
          `Closing.Input.contractCellFunctions`, which has no function at the name of \
          `{context.f}`."))

end CertiLean.Tactic.Certify.ContractModule
