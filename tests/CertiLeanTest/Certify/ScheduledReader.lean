/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report

open Lean Lean.Elab Lean.Meta
open CertiLean.Tactic.Certify CertiLean.EndToEnd CertiLeanCertify

namespace CertiLeanTest.Certify.ScheduledReader

set_option certified.callerHeaps true

/-- Direct exchange, with no callback requirement. -/
def writeSeed (g : StdGen) : BaseIO StdGen := IO.stdGenRef.swap g

/-- The getter must preserve every persistent slot across the caller's function. -/
def inspectSeed (f : StdGen → IO Nat) : IO Nat := do f (← IO.stdGenRef.get)

run_cmd Command.liftTermElabM do
  for f in [``writeSeed, ``inspectSeed] do
    let ns := f ++ `certified
    let nested := f == ``inspectSeed
    let before ← getEnv
    let attempt : DecisionM Certified := do
      let (_, record) ← addRecorded (← recordingFor #[f]) (ns ++ `record)
      TableRoute.build f record []
    let .ok result ← attempt.run | throwError "could not certify {f}"
    let env ← getEnv
    let name := ns ++ `refines_scheduled_graph
    let type := (← getConstInfo name).type
    let generated := addedTheorems before env
    let report ← reportedClaim f result.refines generated
    let some form := claimFormOf? env name type | throwError "unrecognized claim {name}"
    let premises := if nested then #[ImportScope.scheduledPremise] else #[]
    unless report.reported != name && report.others.contains ("scheduledGraph", name) &&
        form.premises == premises && form.scope.contains "Change.Step" do
      throwError "the unsupplied claim must retain its callback and scheduling scope"
    let op := if nested then ``ST.Prim.Ref.get else ``ST.Prim.Ref.swap
    let calls := #[op, ``ST.Prim.mkRef]
    let ordinary ← claimDomains result.refines calls
    let extended ← claimDomainsUsing result.refines calls (ImportScope.extraDomain env name)
    unless ordinary.size == 2 && ordinary.all (!·.contains "PersistentRef.Step") &&
        (extended.filter (·.contains "PersistentRef.Step")).size == 1 &&
        extended.any (fun s => s.contains "RefOp.Step" && s.contains "PersistentRef.Step") &&
        extended.any ordinary.contains do
      throwError "an operation domain was lost or broadened"
    let altered := type.replace fun e =>
      if e.isConstOf (ns ++ `persistent.checkedFile) then some (mkConst `wrongFile) else none
    if (ImportScope.form? env altered).isSome ||
        (ImportScope.form? env (type.bindingBody!.instantiate1
          (mkConst ``CertiLean.Source.Model.ForeignAnswers.none))).isSome then
      throwError "the report accepted another file or a fixed schedule"

#assert_axioms writeSeed.certified.refines_scheduled_graph inspectSeed.certified.refines_scheduled_graph

end CertiLeanTest.Certify.ScheduledReader
