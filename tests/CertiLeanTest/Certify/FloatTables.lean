/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.FloatText.Route
import CertiLean.Tactic.Certify.FloatData.Route
import CertiLean.Tactic.Certify.Scalar.PushGenerate
import CertiLean.Tactic.Certify.FloatData.Result
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.CheckedTable.Initialize
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! # Floating-point caller certificates on the real recorded declarations -/

namespace CertiLeanTest.Certify.FloatTables

open Lean Elab Meta
open CertiLean.Tactic.Certify CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Check the file with all its dependencies. The formatting roots need
the recompiled body of `Repr.addAppParen`. The array root already contains
its own recursive helper. -/
private def checkFile (f ns : Name) (formatting : Bool) : DecisionM Unit := do
  let recording ← Imported.recordImported #[f] (linkLimit? := if formatting then some 8 else none)
  let (_, recording) ← addRecorded recording (ns ++ `record)
  let .ok e := evaluate CertiLean.EndToEnd.Config.lp64InlineClosure recording
    | reject "evaluation" "the recorded file did not check"
  let some index := e.definitions.findIdx? (·.declaration.name == f)
    | reject "members" s!"no recorded definition of {f}"
  let members := CountedRoute.membersOf e index
  discard <| Forward.checkMembers f ns "floating-point callers" e members
    fun hooks _ ctx input => do
      if f == ``List.toFloatArray then
        let (_, p) ← TableRoute.checkScalarPush hooks ctx ns recording input
        p.startup hooks ctx ns recording (TableRoute.scalarWriterStep p ns)
        return
      unless formatting do
        discard <| TableRoute.addFloatData hooks ctx ns recording input
        return
      let (_, p) ← TableRoute.checkFloatText hooks ctx ns recording input
      p.startup hooks ctx ns recording (TableRoute.formatterStep p ns)

/-- Only the selected external answers have the full formatter scope. -/
private def checkScope (env : Environment) (name : Name) : Bool := Id.run do
  let some info := env.find? name | return false
  let ((premises, _), reached) := claimReportWithReached env name
  let fixed := info.type.replace fun e =>
    if e.isAppOfArity ``CertiLean.Source.Model.Externs.tables 1 then
      some (mkApp e.appFn! Answers.emptyE)
    else none
  return reached.isSome && premises == some #[placedAtPremise, warmPremise] &&
    !Answers.fixed env info.type && (FormatterScope.runtime? info.type).isSome &&
    Answers.fixed env fixed && (FormatterScope.runtime? fixed).isNone

/-- Both runtime choices and the stored data are tied to this actual
reader. Changing a program, store list, input or binder must fail. -/
private def checkStart (f ns : Name) : TermElabM Unit := do
  let env ← getEnv
  let cold := ns ++ `refines_initial_cells
  let some info := env.find? cold | throwError "missing initialization theorem"
  let some (premises, _, .reached reached) := FormatterScope.initialized? env info.type
    | throwError "unrecognized formatter initialization"
  let report ← reportedClaim f (ns ++ `refines) #[ns ++ `refines, cold]
  unless premises.isEmpty && reached.everyKind && (initializersRun env cold).isEmpty &&
      report.reported == cold && report.premises? == some #[] && report.domains.isEmpty do
    throwError "unexpected report {report.reported} {report.premises?} ({report.domains.size} domains)"
  let change (head : Name) (arg : Nat) : Expr := info.type.replace fun e =>
    if e.isAppOf head && arg < e.getAppNumArgs then
      some (mkAppN e.getAppFn (e.getAppArgs.set! arg (mkConst (ns ++ `function))))
    else none
  for wrong in [change ``RouteRuntime 0, change ``RouteRuntime 2, change ``EvaluatedStaticRuns 7,
      change ``EvaluatedStaticRuns 11, change ``FloatText.afterGraphs 2,
      Expr.forallE `unexpected (mkConst ``False) info.type .default] do
    if (FormatterScope.initialized? env wrong).isSome then
      throwError "misclassified formatter initialization"

#guard_msgs (drop info) in
run_cmd Command.liftTermElabM do
  for (f, part, format) in [(``Float.repr, `double, true), (``Float32.repr, `single, true),
      (`FloatArray.instBEq.beq, `array, false)] do
    let ns := `CertiLeanTest.Certify.FloatTables ++ part ++ `certified
    if let .error bad ← (checkFile f ns format).run then throwError "{bad.phase} {bad.reason}"
    if format && !checkScope (← getEnv) (ns ++ `refines) then
      throwError "incorrect report of the external answers for {f}"
    if format then checkStart f ns

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms double.certified.refines single.certified.refines array.certified.refines
  FloatText.total FloatData.total FloatData.reads

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms double.certified.refines_initial_cells single.certified.refines_initial_cells

/- The writer starts with a stored empty array, then writes on every
iteration. The replay checks capacities before constructing the reader graph. -/
#guard_msgs (drop info) in
run_cmd Command.liftTermElabM do
  let ns := `CertiLeanTest.Certify.FloatTables.writer.certified
  let f := ``List.toFloatArray
  if let .error bad ← (checkFile f ns false).run then throwError "{bad.phase} {bad.reason}"
  let cold := ns ++ `refines_initial_cells
  let some info := (← getEnv).find? cold | throwError "missing startup proof for {f}"
  let report ← reportedClaim f (ns ++ `refines) #[ns ++ `refines, cold]
  unless report.reported == cold && report.premises? == some #[] do
    throwError "incorrect initial buffer report {report.reported} {report.premises?}"
  let bad := info.type.replace fun e =>
    if e.isAppOfArity ``ScalarPush.afterGraphs 3 then
      some (mkApp e.appFn! (mkConst (ns ++ `function)))
    else none
  let other := info.type.replace fun e =>
    if e.isAppOfArity ``ScalarPush.capacities 1 then
      some (mkApp e.appFn! (mkNatLit 1))
    else none
  for wrong in [bad, other, mkForall `h .default (mkConst ``False) info.type] do
    if (ScalarWriter.form? (← getEnv) wrong).isSome then throwError "unrelated writer accepted"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms writer.certified.refines writer.certified.refines_initial_cells

end CertiLeanTest.Certify.FloatTables
