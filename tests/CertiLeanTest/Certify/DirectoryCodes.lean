/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report
import Init.System.IO

/-!
# Directory readers on initialized closure graphs

Both calls need a static code pointer. Only one passes that closure to a
higher-order argument. Check the exact reader and installed code map.
-/

namespace CertiLeanTest.Certify.DirectoryCodes

open Lean Meta Elab CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete.Runtime

/-- A static function stored as a value. -/
@[noinline] def same (path : System.FilePath) := path

/-- Return the stored function alongside the directory's listings. -/
def stored (path : System.FilePath) :
    IO ((System.FilePath → System.FilePath) × UInt64 × Array IO.FS.DirEntry) := do
  return (same, hash path.toString, ← path.readDir)

/-- Let the caller apply the stored function after the directory read. -/
def called (path : System.FilePath)
    (use : (System.FilePath → System.FilePath) → System.FilePath → System.FilePath) :
    IO (UInt64 × Array IO.FS.DirEntry) := do
  let entries ← path.readDir
  return (hash (use same path).toString, entries)

run_cmd Command.liftTermElabM do
  for (name, callback) in [(``stored, false), (``called, true)] do
    let proof ← match ← (certifyDeclaration name).run with
      | .ok proof => pure proof
      | .error e => throwError "{name}: {e.summary} {e.passes.map (·.summary)}"
    let env ← getEnv
    let key := proof.refines.getPrefix ++ `refines_initial_cells
    let some info := env.find? key | throwError "missing {key} {proof.costs.filterMap (·.notAdded?)}"
    let some (premises, _, .reached reached) := DirectoryScope.form? env info.type
      | throwError "unrecognized startup {info.type.getForallBody.getAppFn}"
    let ((reported, _), memories) := claimReportWithReached env key
    unless TableScope.hasCodeMap info.type.getForallBody && reached.everyKind &&
        reported == some premises && memories.isSome && evaluatedRun info.type &&
        (unlistedBinders env key info.type).isEmpty &&
        premises == (if callback then #[DirectoryScope.callbacks] else #[]) &&
        (← closureRuns? info.type).isSome == callback do
      throwError "incorrect callback requirement for {name}"
    let otherReader := info.type.replace fun e =>
      if e.isConstOf ``DirectoryRead.afterCodes then some (mkConst ``Address.afterCodes) else none
    let otherContext := info.type.replace fun e =>
      if e.isAppOfArity ``Closing.Input.directContext 1 then
        some (mkApp2 (mkConst ``id [.succ .zero]) (mkConst ``EmitC.Direct.Context) e)
      else none
    let extra := Expr.forallE `unexpected (mkConst ``False) info.type .default
    for wrong in [otherReader, otherContext, extra] do
      if wrong == info.type || (DirectoryScope.form? env wrong).isSome then
        throwError "misclassified the directory initializer for {name}"

#assert_axioms stored.certified.refines_initial_cells
#assert_axioms called.certified.refines_initial_cells

end CertiLeanTest.Certify.DirectoryCodes
