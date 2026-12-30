/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Process.Generate
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.CheckedTable.Initialize
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! Real process collectors with their linked ordinary helpers. -/

namespace CertiLeanTest.Certify.ProcessStartup

open Lean Elab Meta CertiLeanCertify
open CertiLean.Tactic.Certify CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Select and check each helper in the compiler's own recorded file. -/
def generate (f : Name) : DecisionM Unit := do
  let ns := f ++ `certified
  let (_, recording) ← addRecorded (← Imported.recordImported #[f] (linkLimit? := some 64))
    (ns ++ `record)
  let .ok e := evaluate CertiLean.EndToEnd.Config.lp64InlineClosure recording
    | reject "evaluation" "process collector"
  let .ok members := CountedRoute.selectedMembers f e [] []
    | reject "selection" "missing process root"
  discard <| Forward.checkMembers f ns "process collector" e members
    fun hooks _ ctx first => do
      let (_, file) ← TableRoute.checkProcesses hooks ctx ns recording first
      file.startupWith hooks ctx ns recording (.publication (TableRoute.processStep file ns))

/-- An installed task must have finished and its result must remain live. -/
def pending (task : CertiLean.Runtime.TaskState) : CertiLean.Runtime.State :=
  { CertiLean.Runtime.State.empty with
    heap := fun a =>
      if a = 0 then some ⟨⟨.uncounted, CertiLean.Runtime.SpecialTag.task.encode, 0⟩, .task task⟩
      else none
    next := 1 }

example : FixedTask.result? (pending .running) (.heap 0) = none := by rfl
example : FixedTask.result? (pending (.finished (.heap 1))) (.heap 0) = none := by rfl
example : FixedTask.inspect (.heap 0) (pending (.finished (.tagged 0))).heap = false := by rfl

/-- Check that both readers have their own replay, without a warm caller,
a fixed answer relation, an application premise or an assumed initializer.
Reject altered order, helper table, contract layer, or reader identity. -/
def checkClaims (f : Name) : MetaM Unit := do
  let env ← getEnv
  let name := f ++ `certified.refines_initial_cells
  let info ← getConstInfo name
  let some (#[], scope, .reached reached) :=
      ProcessScope.form? env info.type | throwError "unknown process claim {name}"
  let others := #["only the memories constructed for HeapGraph.Extended"]
  unless reached == .graph "HeapGraph.Extended" others &&
      scope.contains "persistent finished task" && (claimForm? env info.type).isSome &&
      fromFilledCells env name && evaluatedRun info.type && (initializersRun env name).isEmpty &&
      (unlistedBinders env name info.type).isEmpty && !Answers.fixed env info.type &&
      (← closureRuns? info.type).isNone do
    throwError "wrong scope for {name}"
  let change (target : Name) (arg : Nat) := info.type.replace fun e =>
    if e.isAppOf target && e.getAppNumArgs > arg then
      some (mkAppN e.getAppFn (e.getAppArgs.set! arg (mkConst ``False))) else none
  let extra := Expr.forallE `extra (mkConst ``False) info.type .default
  for wrong in [extra, change ``RouteRuntime 0, change ``RouteRuntime 2, change ``PublicationRuns 7,
      change ``PublicationRuns 8, change ``PublicationRuns 12, change ``ChildProcess.Installed 1,
      change ``ChildProcess.Installed 2, change ``ChildProcess.Installed 3] do
    if (claimForm? env wrong).isSome then throwError "accepted altered process claim"

run_cmd Command.liftTermElabM do
  if let .error bad ← (generate ``IO.Process.output).run then throwError "{bad.phase} {bad.reason}"
  checkClaims ``IO.Process.output

run_cmd Command.liftTermElabM do
  if let .error bad ← (generate ``IO.Process.run).run then throwError "{bad.phase} {bad.reason}"
  checkClaims ``IO.Process.run

#assert_axioms IO.Process.output.certified.refines_initial_cells
  IO.Process.run.certified.refines_initial_cells

end CertiLeanTest.Certify.ProcessStartup
