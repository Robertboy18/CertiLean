/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Debug.PrintBuild
import CertiLean.Tactic.Certify.Report.Claim.Form
import CertiLean.Tactic.Certify.Report.ClosureRuns

/-! # A returning debug trace with a constant string and a void IO parameter -/

namespace CertiLeanTest.Certify.TraceStored

open Lean Elab Meta CertiLean CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The string is loaded from a static object in the caller's file. -/
def announce (n : Nat) : BaseIO Nat := do
  dbg_trace "stored message"
  pure n

private def checkReader : DecisionM Certified := do
  let f := ``announce
  let source ← inPhase "R" (recordingFor #[f])
  let (_, record) ← addRecorded source (f ++ `certified.record)
  unless record.localDeclarations.any fun decl =>
      decl.name == f && decl.params.any (·.type.isVoid) do
    reject "S" "expected the IO parameter of the reader"
  let caller ← TableRoute.build f record []
  let reader ← voidParameterCheck f record caller
  Imported.withStderr reader

set_option maxHeartbeats 12000000 in
run_cmd Command.liftTermElabM do
  let cert ← match ← checkReader.run with
    | .ok result => pure result
    | .error why => throwError "trace failed {why.summary}"
  let ns := ``announce ++ `certified
  unless cert.refines == ns ++ `refines_stderr do
    throwError "missing the concrete merge"
  let key := ns ++ `refines
  let reader := (← getConstInfo key).type
  let merged := (← getConstInfo cert.refines).type
  let [input, io, file, stderr] := merged.getAppArgs.toList | throwError "wrong merged claim"
  let env ← getEnv
  let ((prior, _), _) := claimReportWithReached env key
  let ((some premises, _), none) := claimReportWithReached env cert.refines
    | throwError "the caller must supply the entry heap"
  let heap := #[placedAtPremise, "HeapHeld .all at entry", "Live roots for all stream channels"]
  let methods := #[DebugClaim.callbacks, DebugClaim.methods]
  unless premises == heap ++ methods &&
      prior == some (heap ++ #[DebugClaim.linkedStderr] ++ methods) &&
      (unlistedBinders env cert.refines merged).isEmpty do
    throwError "wrong trace premises {prior}, {premises}"
  unless (OpenScope.form? env merged).isNone && (OpenScope.form? env reader).isNone do
    throwError "an implementation was mistaken for an open call"
  let some runs ← closureRuns? merged | throwError "missing closure report"
  unless runs.hypotheses == #[``Debug.Print.MergedReached] && runs.arguments &&
      runs.limit.contains "stderr" do throwError "wrong callback coverage"
  unless nonvoidTrace ns reader && !nonvoidTrace (ns ++ `other) reader do
    throwError "wrong nonvoid parameter check"
  let read := mkConst ``Debug.Print.ReachedRuns
  let link := mkConst ``Debug.Print.MergedReached
  for wrong in [mkForall `h .default (mkConst ``True) reader, mkApp3 read input file io,
      mkApp3 read input stderr input, mkForall `h .default (mkConst ``True) merged,
      mkApp4 link input io stderr file, mkApp4 link io input stderr file,
      mkApp4 link input input file file] do
    if nonvoidTrace ns wrong || (DebugClaim.read? env wrong).isSome then
      throwError "accepted an unrelated member, swapped file or extra premise"

open announce.certified

/-- The actual proof at the constructed link retains the reader's heap obligations. -/
theorem linked : ∃ link : Debug.Print.Link input stderr.input,
    link.whole = input.file.merge stderr.input.file ∧
    Debug.Print.ReachedAt checkedFile input stderr.checkedFile link :=
  refines_stderr.merged

/-- Both checked files also work in any other compatible containing program. -/
theorem other (link : Debug.Print.Link input stderr.input) :
    Debug.Print.ReachedAt checkedFile input stderr.checkedFile link :=
  refines_stderr.reader.2 stderr.checkedFile refines_stderr.output refines_stderr.compatible link

#assert_axioms linked other refines refines_stderr stderr.writer stderr.pair
  Debug.Print.separate Debug.Print.warm Debug.Print.warmAt Debug.Print.certifyReached
  Debug.Print.mergedReached

end CertiLeanTest.Certify.TraceStored
