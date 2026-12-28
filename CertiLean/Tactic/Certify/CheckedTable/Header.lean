/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.Counted.Route

/-!
# Shared target tables for counted external calls

Every body uses the same checked member list. Header functions and their
selected contracts come from the ordinary counted route. A file whose
only ordinary Clight calls are to its own members uses the smaller map
`Closing.moduleFunctions` and needs no additional header contracts.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Meta Elab
open CertiLean.EndToEnd CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The function map, targets, warm reads and selected contracts of a file.
The proof of contract inclusion is present on the header route. -/
structure HeaderTargets where
  table : ContractModule.Table
  functionsE : Expr
  targetsE : List Expr
  moduleE : Expr
  askedE : Expr
  among? : Option Expr
  selected : CountedRoute.SelectedTable

/-- Share the exact arithmetic and header selection used by the ordinary
counted route. With `internal`, retain the member targets and warm reads
and discharge the map obligation with `CheckedTable.File.Layout.internal`. -/
def headerTargets (hooks : Module.Hooks) (context : Module.Context) (ns : Name)
    (recording : Recording) (inputE : Expr) (members : Array Module.Member)
    (membersE : Expr) (smallTags : Bool := false) (internal : Bool := false) :
    TermElabM HeaderTargets := do
  let selected ← CountedRoute.selectTable hooks context ns recording inputE members membersE
    smallTags true
  let { table, reads, plan, .. } := selected
  let (table, askedE, among?) ← if internal then do
      let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
      let targets ← Module.memberTargets members functionsE plan.namesNodupE
      let targetNames := members.map fun m => some m.name
      let simple := { table with
        functionsE, targets, targetNames, otherNames := #[], otherTargets := fun _ _ => [] }
      pure (simple, ← Answers.appended #[], none)
    else do
      let (asked, among) ← CountedRoute.askedOf table plan.natSelectedE plan.arithSelectedE false false
      pure (table, asked, some among)
  let moduleE ← CountedRoute.bodyModuleE table reads inputE
  return {
    table, functionsE := table.functionsE, targetsE := table.targets plan.programE,
    moduleE, askedE, among?, selected }

/-- Entry checking excludes every primitive name at each member. -/
def HeaderTargets.notExtern (targets : HeaderTargets) : MetaM Expr := do
  let input := mkConst ``Closing.Input
  let ordinary ← withLocalDeclD `member input fun x =>
    withLocalDeclD `ready (mkApp (mkConst ``Closing.Input.CalleeEntryReady) x) fun h => do
      let type ← inferType (mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.notExtern) x h)
      mkLambdaFVars #[x] type
  Module.forallMem input ordinary (targets.selected.plan.members.toList.map fun m =>
    let ready := mkApp2 (mkConst ``Closing.Input.RouteCalleeReady.toCalleeEntryReady) m.input m.ready
    (m.input, mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.notExtern) m.input ready))

/-- Assemble the `RouteFunctions` proof and the fact that no stored name is
mapped. The input `tablesE` proves the enabled `ExternsUnit` directly. -/
def HeaderTargets.functionsFor (targets : HeaderTargets) (scope : CountedRoute.MapScope)
    (runtime : CountedRoute.MapFacts)
    (needE givesE omittedE tablesE notExternE : Expr) : MetaM (Expr × Expr) := do
  let some amongE := targets.among?
    | throwError "an internal map is proved by CheckedTable.File.Layout.internal"
  let { plan, linksE, linkedE, .. } := targets.selected
  let idsE := (← ContractModule.headerRuntime plan.programE)[1]!
  let enabled := mkConst ``Bool.true
  let unit := mkLambda `on .default (← mkEq enabled enabled) (tablesE.liftLooseBVars 0 1)
  CountedRoute.mapProofFor scope plan targets.table runtime linksE linkedE amongE needE idsE
    givesE enabled omittedE unit notExternE true

/-- Use the ordinary counted invariant at the selected targets. -/
def HeaderTargets.routeFunctionsAt (targets : HeaderTargets) (runtime : CountedRoute.MapFacts)
    (needE givesE omittedE tablesE notExternE : Expr) : MetaM (Expr × Expr) :=
  targets.functionsFor .ordinary runtime needE givesE omittedE tablesE notExternE

/-- Header facts from a runtime of the ordinary counted route. -/
def HeaderTargets.routeFunctions (targets : HeaderTargets) (runtime : Answers.Runtime)
    (needE givesE omittedE tablesE notExternE : Expr) : MetaM (Expr × Expr) :=
  targets.routeFunctionsAt (.ofRuntime runtime) needE givesE omittedE tablesE notExternE

end CertiLean.Tactic.Certify.TableRoute
