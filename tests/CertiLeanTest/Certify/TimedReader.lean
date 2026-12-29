/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import Std.Http.Test.Helpers
import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Form

/-! # A linked timer in a recursive reader with initialized numeric cells -/

open Lean Lean.Elab CertiLeanCertify
open CertiLean.Tactic.Certify CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Certify.TimedReader

#assert_axioms Debug.directAt Debug.warmAt Debug.Thunk.callbacksAt Debug.Thunk.available
  Debug.Thunk.sleepReturnsAt Debug.Header.layers Debug.Header.isScalar Debug.Header.refCount
  Debug.Header.part Debug.Header.applications Debug.Header.unit Debug.Header.certify
  Debug.Header.Runs.afterTied

-- The linked file includes IO.sleep, header arithmetic and a cached
-- representation of small numbers. Check the original and initialized entries.
run_cmd Command.liftTermElabM do
  let root := Name.num `_private.Std.Http.Test.Helpers 0 ++ `Std.Http.Internal.Test.withTimeout.loop
  let .ok certified ← (Imported.certifyRefinement root (some Once.maxLinkedDeclarations)).run
    | throwError "failed to certify the linked timeout loop"
  let env ← getEnv
  let key := certified.refines
  let some info := env.find? key | throwError "missing timer reader"
  let ((warm, _), _) := claimReportWithReached env key
  guard <| info.type.isAppOfArity ``Debug.Header.Runs 4
  unless warm.any (fun ps => ps.contains warmPremise && ps.contains placedAtPremise) &&
      (unlistedBinders env key info.type).isEmpty do
    throwError "the direct claim needs the two filled cells and placed statics"
  for wrong in [mkForall `h .default (mkConst ``True) info.type,
      mkApp info.type.appFn! (mkConst `wrong),
      mkApp2 info.type.appFn!.appFn! (mkConst `wrong) info.type.appArg!] do
    if (DebugClaim.read? env wrong).isSome then throwError "unverified timer scope"
  let startup := key.getPrefix ++ `refines_initial_cells
  let some initialized := env.find? startup | throwError "missing initialization proof"
  let ((premises, _), reached) := claimReportWithReached env startup
  unless (DebugClaim.read? env initialized.type).isSome && premises == some #[] &&
      reached.isSome && (unlistedBinders env startup initialized.type).isEmpty do
    throwError "the checked startup should supply every reader premise"
  let extra := mkForall `h .default (mkConst ``True) initialized.type
  if (DebugClaim.read? env extra).isSome then throwError "ignored startup premise"

end CertiLeanTest.Certify.TimedReader
