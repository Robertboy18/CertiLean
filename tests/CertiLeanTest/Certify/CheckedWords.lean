/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Axioms

/-!
# A checked caller with a wide natural literal

The fast path of `Float.ofScientific` compares against 2^53. Check its
ordinary arithmetic and externally provided calls in the same program.
-/

namespace CertiLeanTest.Certify.CheckedWords

open Lean Elab Meta CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify
open CertiLean.CompCert.V318.Concrete.Runtime

private def checkCaller : DecisionM Certified := do
  let f := ``Float.ofScientific
  let source ← inPhase "R" (Imported.recordImported #[f])
  let (_, record) ← addRecorded source (f ++ `certified.record)
  TableRoute.openCaller f record []

run_cmd Command.liftTermElabM do
  let result ← match ← checkCaller.run with
    | .ok c => pure c
    | .error why => throwError "{why.summary}"
  let some input ← unfoldDefinition? (mkConst (result.refines.getPrefix ++ `input))
    | throwError "missing the checked caller"
  unless input.isAppOfArity ``Closing.Input.withWords 3 do
    throwError "the caller needs the word header"
  let original := input.getArg! 0
  let evidence := mkApp (mkConst ``CheckedTable.File.wordEvidence) original
  unless (← CertiLean.Tactic.Body.kernelWhnf evidence).isAppOf ``Option.none do
    throwError "the file without the word header supplied a literal proof"

open Float.ofScientific.certified

/-- The checked file actually contains both required entries. -/
theorem definitions : input.DefinesWords :=
  ((CheckedTable.File.wordEvidence input).get (by kernel_rfl)).down

#assert_axioms definitions Float.ofScientific.certified.refines

end CertiLeanTest.Certify.CheckedWords
