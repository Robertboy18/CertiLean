/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Directory.Generate
import CertiLean.Tactic.Certify.CheckedTable.Initialize
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! Check directory readers with and without callbacks, including their startup proofs. -/

namespace CertiLeanTest.Certify.DirectoryRoute

open Lean Elab Meta
open Lean.Elab.Term (TermElabM)
open CertiLean.Tactic.Certify CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete.Runtime

/-- Select the entire actual recursive module, including ordinary calls to
the linked helpers, from the countable definitions in this recording. -/
def checkDirectory (f : Name) : DecisionM Unit := do
  let ns := f ++ `certified
  let (_, recording) ← addRecorded (← Imported.recordImported #[f] (linkLimit? := some 512))
    (ns ++ `record)
  let .ok e := evaluate CertiLean.EndToEnd.Config.lp64InlineClosure recording
    | reject "evaluation" "directory listing"
  let some i := e.definitions.findIdx? (·.declaration.name == f)
    | reject "selection" "missing directory root"
  let members := CountedRoute.membersOf e i
  discard <| Forward.checkMembers f ns "directory listing" e members
    fun hooks _ ctx first => do
      let (_, p) ← TableRoute.checkDirectory hooks ctx ns recording first
      p.startup hooks ctx ns recording (TableRoute.directoryStep p ns)

/-- Require a proof of the source runs, no warm caller premise and the precise
callback and tag domains of the generated claim. -/
def checkStart (f : Name) (nested : Bool) : TermElabM Unit := do
  let env ← getEnv
  let ns := f ++ `certified
  let cold := ns ++ `refines_initial_cells
  let all := #[ns ++ `refines, ns ++ `refines_graph, cold]
  let some info := env.find? cold | throwError "missing initializer proof"
  let some (premises, _, .reached reached) := DirectoryScope.form? env info.type
    | throwError "unrecognized initialization claim"
  let expected := if nested then #[DirectoryScope.callbacks] else #[]
  let report ← reportedClaim f (ns ++ `refines) all
  unless premises == expected && reached.everyKind && (initializersRun env cold).isEmpty &&
      (unlistedBinders env cold info.type).isEmpty && report.reported == cold &&
      report.premises? == some expected && report.domains.isEmpty do
    throwError "unexpected report {report.reported} {report.premises?}"
  for claim in all do
    let some decl := env.find? claim | throwError "missing directory statement"
    let runs? ← closureRuns? decl.type
    if nested then
      let some runs := runs? | throwError "missing callback scope at {claim}"
      unless runs.hypotheses == #[``CheckedTable.File.Callbacks] && runs.arguments &&
          runs.built? == some #[] && runs.limit.contains "chosen finite nesting depth" do
        throwError "wrong callback scope at {claim}"
    else if runs?.isSome then
      throwError "unexpected callback requirement at {claim}"
    unless defaultArmDomains env [claim] == (if nested then #[defaultArmDomain] else #[]) do
      throwError "wrong tag domain at {claim}"
  let change (target : Name) (arg : Nat) (replacement : Expr) := info.type.replace fun e =>
    if e.isAppOf target && e.getAppNumArgs > arg then
      some (mkAppN e.getAppFn (e.getAppArgs.set! arg replacement)) else none
  let other := mkConst (ns ++ `function)
  let extra := Expr.forallE `unexpected (mkConst ``False) info.type .default
  for wrong in [change ``RouteRuntime 0 other, change ``RouteRuntime 1 other,
      change ``EvaluatedOrderedRuns 0 other, change ``EvaluatedOrderedRuns 8 (mkConst ``InitializerOrder.done),
      change ``EvaluatedOrderedRuns 11 other, change ``DirectoryRead.afterGraphs 2 other,
      change ``CellUnit.mk 5 (mkConst ``CertiLean.Source.Model.Externs.none), extra] do
    if (DirectoryScope.form? env wrong).isSome then
      throwError "misclassified initialization statement"

run_cmd Command.liftTermElabM do
  if let .error bad ← (checkDirectory ``IO.FS.removeDirAll).run then
    throwError "{bad.phase} {bad.reason}"
  checkStart ``IO.FS.removeDirAll false
  let env ← getEnv
  let ns := ``IO.FS.removeDirAll ++ `certified
  let some info := env.find? (ns ++ `refines) | throwError "missing reached proof"
  let some graph := env.find? (ns ++ `refines_graph) | throwError "missing graph proof"
  let some (premises, _, _) := DirectoryScope.form? env info.type
    | throwError "unrecognized directory statement"
  unless premises.contains DirectoryScope.placement && premises.contains scalarsPremise &&
      (unlistedBinders env (ns ++ `refines) info.type).isEmpty do
    throwError "wrong entry or binder report"
  let some (conditions, _, .reached reached) := DirectoryScope.form? env graph.type
    | throwError "unrecognized graph statement"
  unless reached.everyKind && conditions.contains warmPremise &&
      !conditions.contains DirectoryScope.placement && !conditions.contains DirectoryScope.callbacks do
    throwError "wrong graph report"
  let differentSlot := info.type.replace fun e =>
    if e.isAppOfArity ``DirectoryRead.entries 2 then
      some (mkApp2 (mkConst ``DirectoryRead.entries) (mkConst ``Clight.Positive.one) e.appArg!)
    else none
  let differentRoot := info.type.replace fun e =>
    if e.isAppOfArity ``DirectoryRead.Placed 3 then
      some (mkApp3 (mkConst ``DirectoryRead.Placed) (mkNatLit 0) (e.getArg! 1) e.appArg!)
    else none
  let extraHypothesis := Expr.forallE `unexpected (mkConst ``False) graph.type .default
  for wrong in [differentSlot, differentRoot, extraHypothesis] do
    if (DirectoryScope.form? env wrong).isSome then throwError "misclassified directory theorem"

#assert_axioms IO.FS.removeDirAll.certified.layout IO.FS.removeDirAll.certified.bodies
  IO.FS.removeDirAll.certified.linked IO.FS.removeDirAll.certified.tables_defined
  IO.FS.removeDirAll.certified.refines IO.FS.removeDirAll.certified.refines_graph
  IO.FS.removeDirAll.certified.verified IO.FS.removeDirAll.certified.initializer_runs
  IO.FS.removeDirAll.certified.refines_initial_cells

run_cmd Command.liftTermElabM do
  if let .error bad ← (checkDirectory ``System.FilePath.walkDir).run then
    throwError "{bad.phase} {bad.reason}"
  checkStart ``System.FilePath.walkDir true

#assert_axioms System.FilePath.walkDir.certified.verified
  System.FilePath.walkDir.certified.refines System.FilePath.walkDir.certified.refines_graph
  System.FilePath.walkDir.certified.initializer_runs System.FilePath.walkDir.certified.refines_initial_cells

end CertiLeanTest.Certify.DirectoryRoute
