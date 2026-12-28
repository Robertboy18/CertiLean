/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLeanTest.Certify.DebugTrace
import CertiLean.Tactic.Certify.Debug.PrintBuild

/-!
# The actual trace caller and its generated stderr link

Reuse the reader theorem of `DebugTrace`. Its conditional claim must remain
available even after checking the concrete merge in a fresh namespace.
-/

open Lean Lean.Elab Lean.Meta CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Certify.DebugMerge

run_cmd Command.liftTermElabM do
  let key := ``dbgTraceVal.certified.refines
  let prior : Certified := {
    fragment := "contract", refines := key, returns? := none
    axioms := ← collectAxioms key, kernelHeartbeats := #[] }
  let cert ← match ← (Imported.withStderr prior).run with
    | .ok checked => pure checked
    | .error why => throwError "stderr proof stopped at {why.phase} with {why.reason}"
  let env ← getEnv
  unless cert.refines == key.getPrefix ++ `refines_stderr do
    throwError "missing the concrete merge"
  let ((old, _), _) := claimReportWithReached env key
  let ((premises, _), atGraph) := claimReportWithReached env cert.refines
  let type := (← getConstInfo cert.refines).type
  unless old == some #[DebugClaim.linkedStderr, DebugClaim.callbacks, DebugClaim.methods] &&
      premises == some #[DebugClaim.callbacks, DebugClaim.methods] && atGraph.isSome &&
      (unlistedBinders env cert.refines type).isEmpty do
    throwError "wrong merged premises {premises}, original premises {old}"
  let some runs ← closureRuns? type | throwError "missing closure report"
  unless runs.hypotheses == #[``Debug.Print.MergedRuns] && runs.arguments &&
      runs.limit.contains "stderr" do throwError "wrong callback coverage"
  let [input, io, file, stderr] := type.getAppArgs.toList | throwError "wrong merged claim"
  let claim := mkConst ``Debug.Print.MergedRuns
  for wrong in [mkForall `h .default (mkConst ``True) type, mkApp4 claim input io stderr file,
      mkApp4 claim io input stderr file, mkApp4 claim input input file file,
      mkApp4 claim input io file (mkConst ``DebugTrace.Writer.checkedFile)] do
    if (DebugClaim.read? env wrong).isSome then throwError "spurious merged claim"

open dbgTraceVal.certified

/-- The selected endpoint still supplies the theorem for arbitrary compatible programs. -/
theorem original : Debug.Print.ProgramRuns checkedFile input := refines_stderr.reader

/-- The generated theorem supplies one particular checked program and its execution. -/
theorem concrete : ∃ link : Debug.Print.Link input stderr.input,
    link.whole = input.file.merge stderr.input.file ∧
    Debug.Print.LinkedAt checkedFile input stderr.checkedFile link :=
  refines_stderr.merged

#assert_axioms refines refines_stderr stderr.writer stderr.pair original concrete
  Debug.Print.Pair.starts Debug.Print.Pair.linked Debug.Print.Pair.exists_link
  Debug.Print.MergedRuns.atLink Debug.Print.mergedRuns

end CertiLeanTest.Certify.DebugMerge
