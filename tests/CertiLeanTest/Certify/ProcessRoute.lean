/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Process.Generate
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! Real process collectors with their linked ordinary helpers. -/

namespace CertiLeanTest.Certify.ProcessRoute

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
    fun hooks _ ctx first => discard <| TableRoute.addProcesses hooks ctx ns recording first

/-- Both claims need the warm data and correct registered tasks. Reject a
different slot map, a changed runtime, a void argument or an extra premise. -/
def checkClaims (f : Name) : MetaM Unit := do
  let env ← getEnv
  let ns := f ++ `certified
  for name in [ns ++ `refines, ns ++ `refines_graph] do
    let some info := env.find? name | throwError "missing claim {name}"
    let some (premises, scope, .reached reached) := ProcessScope.form? env info.type
      | throwError "unknown process claim {name}"
    if name == ns ++ `refines then
      unless reached.others == #["only memories satisfying ClosureStaticReached"] &&
          scope.contains "only memories satisfying ClosureStaticReached" do
        throwError "unexpected memory scope for {name}"
    else
      let others := #["only the memories constructed for HeapGraph.Extended"]
      unless reached == .graph "HeapGraph.Extended" others do
        throwError "unexpected graph scope for {name}"
    unless premises.contains warmPremise && premises.contains ProcessScope.placement &&
        premises.contains "CodePointers program context codes" &&
        (unlistedBinders env name info.type).isEmpty && !Answers.fixed env info.type &&
        (← closureRuns? info.type).isNone do
      throwError "wrong scope for {name}"
    let extra := Expr.forallE `extra (mkConst ``False) info.type .default
    if (ProcessScope.form? env extra).isSome then throwError "accepted extra premise"
  let info ← getConstInfo (ns ++ `refines)
  let domains ← claimDomains (ns ++ `refines)
    #[``Task.get, ``IO.Process.spawn, ``IO.Process.Child.takeStdin, ``IO.Process.Child.wait]
  unless domains.size == 4 && domains.any (·.contains "FixedTask.At") do
    throwError "incomplete process domains"
  let change (target : Name) (arg : Nat) := info.type.replace fun e =>
    if e.isAppOf target && e.getAppNumArgs > arg then
      some (mkAppN e.getAppFn (e.getAppArgs.set! arg (mkConst ``False))) else none
  for wrong in [change ``RouteRuntime 0, change ``ChildProcess.entries 1,
      change ``FixedTask.Physical 0, change ``FixedTask.Physical 1,
      change ``FixedTask.Physical 2, change ``FixedTask.Physical 3, change ``CountedStaticReachedRunsAt 5] do
    if (ProcessScope.form? env wrong).isSome then throwError "accepted altered process claim"

run_cmd Command.liftTermElabM do
  if let .error bad ← (generate ``IO.Process.output).run then throwError "{bad.phase} {bad.reason}"
  checkClaims ``IO.Process.output

run_cmd Command.liftTermElabM do
  if let .error bad ← (generate ``IO.Process.run).run then throwError "{bad.phase} {bad.reason}"
  checkClaims ``IO.Process.run

#assert_axioms IO.Process.output.certified.verified IO.Process.output.certified.refines
  IO.Process.output.certified.refines_graph IO.Process.run.certified.verified
  IO.Process.run.certified.refines IO.Process.run.certified.refines_graph

end CertiLeanTest.Certify.ProcessRoute
