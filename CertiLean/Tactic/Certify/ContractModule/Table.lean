/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.ContractModule.Plan

/-!
# The function map and the call targets of the contract module route

`table` adds the tables of statics and once cells, selects the contracts that the bodies call and builds the
function map with its call targets (`Table`). It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Comparison and conversion targets of the lowered program. Counted modules
in one recording always request the same conversions, even when their bodies
call different arithmetic operations. The separate `Int.ofNat` slice depends
on the bodies and is checked for each module. -/
structure ProgramSelection where
  nodes : List Calls.ContractNode
  ofNatNodes : List Calls.OfNatNode
  ofIntNodes : List Calls.OfIntNode
  selectionE : Expr
  slicedE : Expr

/-- The function map of the module with its call targets and its tables. -/
structure Table where
  /-- The members of the callee route. -/
  calleeMembers : Array Name
  /-- The readiness of a member at the entry of its function. -/
  entryReadyOf : Module.Member → Expr
  /-- The generated callee body of a member. -/
  calleeBodyOf : Module.Member → Expr
  /-- The empty table of statics. -/
  noPointers : Expr
  /-- The name of the table of statics. -/
  staticsName : Name
  /-- The table of statics. -/
  staticsE : Expr
  /-- The table of once cells. -/
  cellsE : Expr
  /-- The proof that `Nat.mod` is no selected kind. -/
  noModE : Expr
  /-- The selection of the `ofBitVec` conversions that the function map has besides
  (`Closing.withConversions`), and their program facts (`Calls.ofBitVecSelection`). -/
  conversions? : Option (Expr × Expr)
  /-- The contract selection. -/
  selectionE : Expr
  /-- Its slices. -/
  slicedE : Expr
  /-- The selection of `Int.ofNat`. -/
  intSelectedE : Expr
  /-- Its slice. -/
  intSlicedE : Expr
  /-- The lowered `lean_nat_abs`. -/
  natAbsNode? : Option Calls.NatAbsNode
  /-- Whether the claim has its contract. -/
  natAbsTables : Bool
  /-- The function map of the module. -/
  functionsE : Expr
  /-- The call targets other than the members, over a program and a function map. -/
  otherTargets : Expr → Expr → List Expr
  /-- The call targets over a program. -/
  targets : Expr → List Expr
  /-- The names of the call targets. -/
  targetNames : Array (Option Name)
  /-- The names of the targets other than the members. -/
  otherNames : Array (Option Name)

/-- Build the module's tables. Initializers may reuse the reader's selection
and slice proofs over the same program. The kernel checks every reference to
the reader's program against this module's program. With `conversions`, the function map also has
the `ofBitVec` conversions that the lowered file defines (`Closing.withConversions`), which only
the claims over every function map of the counted route take. -/
def tableWithSelection (request : Request) (plan : Plan) (shared : Option ProgramSelection)
    (conversions : Bool := false) : TermElabM (Table × ProgramSelection) := do
  let { hooks, context, header, headers, linksE, .. } := request
  let { ns, inputE, programE, members, membersE, namesNodupE, callsNatToInt, natAbs, natArith,
        natArithNodes, natSelectedE, intArith, intArithNodes, arithSelectedE, absExternal, tails,
        statics, reads, once, tables, dropsTables, .. } := plan
  -- The members whose readiness is the one of the callee route (`Closing.Input.CalleeReady`), not
  -- of the line route (`Closing.Input.LineCalleeReady`): their entry facts and body facts.
  let calleeMembers ← members.filterMapM fun member => do
    return if (← inferType member.ready).isAppOf ``Closing.Input.CalleeReady then some member.name
      else none
  let readyOf (callee line : Name) (member : Module.Member) : Expr :=
    mkApp2 (mkConst (if calleeMembers.contains member.name then callee else line)) member.input
      member.ready
  let entryReadyOf := readyOf ``Closing.Input.CalleeReady.toCalleeEntryReady
    ``Closing.Input.LineCalleeReady.toCalleeEntryReady
  let calleeBodyOf := readyOf ``Closing.Input.CalleeReady.calleeBody
    ``Closing.Input.LineCalleeReady.calleeBody
  let noPointers ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []
  let staticsName := ns ++ `module_statics
  let staticsE ← if tables then do
      let staticsValue ← Statics.staticsExpr statics
      hooks.addDefinition staticsName (← inferType staticsValue) staticsValue
        s!"The ground statics that the bodies of the module of `{context.f}` read, \
          {Once.namesText (statics.toList.map (·.1))}: for each, its name and the LP64 \
          identifier of its static (`StaticValues`)."
      pure (mkConst staticsName)
    else pure noPointers
  let cellsE ← if !reads.isEmpty then do
      let cellsName := ns ++ `cells
      let cellsE ← Once.cellsE reads
      hooks.addDefinition cellsName (← inferType cellsE) cellsE
        s!"The once cells that the bodies of the module of `{context.f}` read, of the closed terms \
          {Once.namesText (reads.map (·.name))}: for each, its name, its IR type and the LP64 \
          identifiers of its slot `c` and its cell `c_once` (`OnceTarget.entry` of its once \
          target, `Closing.Input.onceTarget`)."
      pure (mkConst cellsName)
    else mkListLit Once.cellType []
  -- Without count steps no selected kind is `.mod`: the premise `noMod` by `decide`.
  let noModE ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
    #[natSelectedE, mkConst ``CertiLean.EmitC.NatArithClight.Kind.mod]))
  -- `lean_nat_to_int` when a body of the module calls `Int.ofNat` (`Calls.natToIntNode?`); at the
  -- inline-closure header only for a module with count steps.
  let natToInt? ← if callsNatToInt && (!header || plan.counted) then
      Calls.natToIntNode? context.evaluation inputE programE namesNodupE header
    else pure none
  let (nodes, ofNatNodes, ofIntNodes, selectionE, slicedE, intSelectedE, intSlicedE) ←
    match shared with
    | none =>
      selection context.evaluation inputE programE namesNodupE header (natArith || intArith)
        natToInt?
    | some s => do
      let (selected, sliced) ← Calls.natToIntSelection programE natToInt?
      pure (s.nodes, s.ofNatNodes, s.ofIntNodes, s.selectionE, s.slicedE, selected, sliced)
  let wordNodes ← if conversions then
      Calls.ofBitVecNodes context.evaluation inputE ofNatNodes
    else pure []
  let conversions? ← if wordNodes.isEmpty then pure none else
    some <$> Calls.ofBitVecSelection wordNodes inputE programE namesNodupE
  -- With the calls of `Int.natAbs` at `dropsTables` (`natAbsTables`):
  -- the lowered `lean_nat_abs` with its program facts (`Calls.natAbsNode?`, at the slices of the
  -- comparisons of the selection, the third argument of `Closing.ContractSelection.Slices.mk`),
  -- the function map `Closing.Input.contractModuleTableFunctionsNatAbs` at the kinds of the `Int`
  -- arithmetic that the bodies call, its call targets, the
  -- runtime with the contracts of `Contract.NatAbs.family` and the claim
  -- `CountedDropsNatAbsTablesModuleCallRefines`; with the Nat arithmetic the function map
  -- `Closing.Input.contractModuleTableFunctionsNatNatAbs` and the claim
  -- `CountedDropsNatArithNatAbsTablesModuleCallRefines`; both maps take the selection of
  -- `Int.ofNat` (`intSelectedE`).
  -- The Nat external table uses the same absolute-value targets, with neither
  -- static reads nor a tail call in its counted bodies.
  let natAbsNode? ← if natAbs && dropsTables || absExternal then
      Calls.natAbsNode? context.evaluation inputE namesNodupE header nodes slicedE.getAppArgs[2]!
    else pure none
  if (natAbs && dropsTables || absExternal) && natAbsNode?.isNone then
    throwError "natAbs: the lowered unit has no `lean_nat_abs` with the program facts of \
      `NatAbs.Targets` (`Calls.natAbsNode?`)"
  let natAbsTables := natAbsNode?.isSome
  let functionsE := if tails then
      mkAppN (mkConst ``Closing.Input.contractCellFunctions)
        #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE,
          mkApp (mkConst ``CertiLean.Tactic.Header.NatArithRun.selectedFunctions) natSelectedE,
          cellsE]
    else if absExternal && intArith then
      let functionsE := mkAppN (mkConst ``Closing.Input.natAbsIntFunctions)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          arithSelectedE, mkConst ``Contract.NatAbs.lp64Identifiers]
      if tables then mkApp3 (mkConst ``Closing.withoutTables) functionsE staticsE cellsE
      else functionsE
    else if (tables || absExternal) && natArith && natAbsTables then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatNatAbs)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          mkConst ``Contract.NatAbs.lp64Identifiers, staticsE, cellsE]
    else if tables && natAbsTables then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatAbs)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE,
          mkConst ``Contract.NatAbs.lp64Identifiers, staticsE, cellsE]
    else if tables && natArith && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          arithSelectedE, staticsE, cellsE]
    else if tables && natArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNat)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          staticsE, cellsE]
    else if tables && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE,
          staticsE, cellsE]
    else if tables then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctions)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, staticsE,
          cellsE]
    else if natArith && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          arithSelectedE, staticsE, cellsE]
    else if once && natArith then
      mkAppN (mkConst ``Closing.Input.contractModuleCellFunctionsNat)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          cellsE]
    else if once && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleCellFunctionsInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE,
          cellsE]
    else if once then
      mkAppN (mkConst ``Closing.Input.contractModuleCellFunctions)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, cellsE]
    else if intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleFunctionsInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE]
    else if natArith then
      mkAppN (mkConst ``Closing.Input.contractModuleFunctionsNat)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE]
    else mkAppN (mkConst ``Closing.Input.contractModuleFunctions)
      #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE]
  let functionsE := match conversions? with
    | some (selectedE, _) =>
        mkApp4 (mkConst ``Closing.withConversions) functionsE selectedE staticsE cellsE
    | none => functionsE
  -- The call table over a program: one target per member, then the header targets, then the
  -- targets of the comparisons and of the `ofNat` and `ofInt` functions.
  -- With self calls in tail position (`tails`) no member target.
  let memberTargetsOf ← if tails then pure fun _ => [] else
    Module.memberTargets members functionsE namesNodupE
  -- The targets other than the members' over a program and a function map.
  let otherTargets (program functions : Expr) : List Expr :=
    headers.map (·.target program functions namesNodupE) ++
      nodes.flatMap (·.targets program functions namesNodupE) ++
      ofNatNodes.flatMap (·.targets program functions namesNodupE) ++
      ofIntNodes.flatMap (·.targets program functions namesNodupE) ++
      wordNodes.flatMap (·.targets program functions namesNodupE) ++
      natArithNodes.flatMap (·.targets program functions namesNodupE) ++
      intArithNodes.flatMap (·.targets program functions namesNodupE) ++
      natToInt?.toList.flatMap (·.targets program functions namesNodupE) ++
      natAbsNode?.toList.flatMap (·.targets program functions namesNodupE)
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ otherTargets program functionsE
  let targetNames := (if tails then #[] else members.map (fun member => some member.name)) ++
    (headers.map fun header => some header.row.function).toArray ++
    (nodes.flatMap fun node => node.names.map some).toArray ++
    (ofNatNodes.flatMap fun node => node.names.map some).toArray ++
    (ofIntNodes.flatMap fun node => node.names.map some).toArray ++
    (wordNodes.flatMap fun node => node.names.map some).toArray ++
    (natArithNodes.flatMap fun node => (Calls.natArithNames node.kind).map some).toArray ++
    (intArithNodes.flatMap fun node => (Calls.intArithNames node.kind).map some).toArray ++
    (natToInt?.toList.flatMap fun _ => Calls.natToIntNames.map some).toArray ++
    (natAbsNode?.toList.flatMap fun _ => Calls.natAbsNames.map some).toArray
  -- The names of the targets other than the members'.
  let otherNames := targetNames.extract (if tails then 0 else members.size) targetNames.size
  let result : Table := {
    calleeMembers, entryReadyOf, calleeBodyOf, noPointers, staticsName, staticsE, cellsE, noModE,
    conversions?, selectionE, slicedE, intSelectedE, intSlicedE, natAbsNode?, natAbsTables,
    functionsE, otherTargets, targets, targetNames, otherNames }
  return (result, ⟨nodes, ofNatNodes, ofIntNodes, selectionE, slicedE⟩)

/-- The table of the module for `plan`. -/
def table (request : Request) (plan : Plan) : TermElabM Table := do
  return (← tableWithSelection request plan none).1

end CertiLean.Tactic.Certify.ContractModule
