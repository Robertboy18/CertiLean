/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.OpenCalls

/-!
# Checked calls in a file with other runtime declarations

Only the imported word operation is used by the selected caller. The
same file also declares an array read and an unrelated reference read.
-/

namespace CertiLeanTest.Certify.CheckedFileTables

open Lean Elab CertiLean CertiLean.Tactic.Certify
open CertiLean.CompCert.V318.Concrete.Runtime

@[extern "combine_words"] opaque combine : UInt64 → UInt64 → UInt64

def caller (x : UInt64) := combine x x
def count (xs : Array Nat) := xs.size
def readCell (r : IO.Ref Nat) : BaseIO Nat := r.get

/-- Keep all three declarations in the compiler recording but select
only the caller and its transitive callees. -/
private def checkCaller : DecisionM Certified := do
  let f := ``caller
  let source ← inPhase "R" (recordingFor #[f, ``count, ``readCell])
  let (_, record) ← addRecorded source (f ++ `certified.record)
  TableRoute.openCaller f record []

run_cmd Command.liftTermElabM do
  match ← checkCaller.run with
  | .ok _ => pure ()
  | .error why => throwError "{why.summary}"

open caller.certified

-- The checked declaration still reports the import and its actual
-- restrictions. An arbitrary excluded name fails the shape check.
run_cmd Command.liftTermElabM do
  let env ← getEnv
  let info ← getConstInfo ``caller.certified.refines
  let some (premises, scope, _) := CertiLeanCertify.OpenScope.form? env info.type
    | throwError "unrecognized checked caller"
  unless premises.any (·.contains "combine_words") && scope.contains "unused runtime" do
    throwError "missing import or body restriction"
  let some file ← Meta.unfoldDefinition? (mkConst ``checkedFile)
    | throwError "missing checked file"
  let other ← Meta.mkListLit (mkConst ``Name) [toExpr ``combine]
  let wrong := mkAppN file.getAppFn (file.getAppArgs.set! 8 other)
  if (CertiLeanCertify.TableScope.exclusions? env wrong).isSome then
    throwError "accepted a nonstandard exclusion"

/-- A read by itself does not require writable arrays. -/
theorem reads : checkedFile.need.arrays = true ∧ checkedFile.need.writes = false := by
  constructor <;> kernel_rfl

/-- The checked file cannot dispatch a call to an excluded reference operation. -/
theorem rejected (args : Array (Lean.Compiler.LCNF.Arg .impure)) :
    ContractLine.checkValue checkedFile.excluded [] (.fap ``ST.Prim.Ref.get args) = false := by
  rfl

#assert_axioms reads rejected caller.certified.refines

end CertiLeanTest.Certify.CheckedFileTables
