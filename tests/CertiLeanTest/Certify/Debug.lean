/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Form
import CertiLean.Tactic.Certify.Report.ClosureRuns

/-! # Host requests and the actual conditional stack-trace caller -/

open Lean Lean.Elab CertiLeanCertify
open CertiLean.Tactic.Certify
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Certify.DebugCalls

/-- A visible request cannot be silent. The model distinguishes all
`UInt32` durations, including zero. -/
example (target callbacks : Interface) (included : Debug.Includes target callbacks)
    (ms ns : UInt32) (different : ms ≠ ns) :
    included.emit (.sleepFor ms) ≠ target.emptyTrace ∧
    included.emit (.sleepFor ms) ≠ included.emit (.sleepFor ns) ∧
    included.emit (.sleepFor ms) ≠ included.emit .printBacktrace := by
  refine ⟨included.visible _, ?_, ?_⟩
  · exact fun eq => different (Debug.Event.sleepFor.inj (included.distinct eq))
  · exact fun eq => nomatch included.distinct eq

/-- The host receives all 32 bits in the first argument. -/
example (fn : CertiLean.CompCert.V318.Concrete.Value) :
    (Debug.Event.sleepFor 4294967295).arguments fn = [.int 4294967295, fn] := rfl

run_cmd Command.liftTermElabM do
  if let .error bad ← (Imported.certifyRefinement `dbgStackTraceIf).run then
    throwError "{bad.phase} {bad.reason}"

#assert_axioms dbgStackTraceIf.certified.refines Debug.perform Debug.run Debug.refines
  Debug.direct Debug.warm Debug.certify

run_cmd do
  let env ← getEnv
  let key := `dbgStackTraceIf.certified.refines
  let some info := env.find? key | throwError "missing stack trace claim"
  let ((premises, _), reached) := claimReportWithReached env key
  unless (DebugClaim.read? env info.type).isSome && premises == some #[DebugClaim.callbacks] &&
      reached.isSome && (unlistedBinders env key info.type).isEmpty do
    throwError "unrecognized event and graph scope"
  for wrong in [mkForall `h .default (mkConst ``True) info.type,
      mkApp info.type.appFn! (mkConst `wrong),
      mkApp2 info.type.appFn!.appFn! (mkConst `wrong) info.type.appArg!] do
    if (DebugClaim.read? env wrong).isSome then throwError "unverified scope"

run_cmd Command.liftTermElabM do
  if let .error bad ← (Imported.certifyRefinement `IO.sleep).run then
    throwError "{bad.phase} {bad.reason}"

#assert_axioms IO.sleep.certified.refines IO.sleep.certified.callback.refines
  Debug.Thunk.executes Debug.Thunk.code Debug.Thunk.callbacks Debug.Thunk.sleepReturns
  Debug.thunkRuns Debug.ThunkRuns.checkedGraph Debug.ThunkRuns.clight

/-- The claim supplies the application premise internally for every duration. -/
example : Debug.Thunk.SleepReturns IO.sleep.certified.checkedFile IO.sleep.certified.input
    IO.sleep.certified.callback.input.declaration.name :=
  IO.sleep.certified.refines.returns

run_cmd do
  let env ← getEnv
  let key := `IO.sleep.certified.refines
  let some info := env.find? key | throwError "missing checked thunk claim"
  let ((premises, scope), reached) := claimReportWithReached env key
  unless (DebugClaim.read? env info.type).isSome && premises == some #[] &&
      scope.contains DebugClaim.localThunk && reached.isSome &&
      (unlistedBinders env key info.type).isEmpty do
    throwError "unexpected external assumption or missing graph scope"
  let outer := info.type.getArg! 3
  let inner := info.type.getArg! 4
  let head := info.type.appFn!.appFn!
  for wrong in [mkForall `h .default (mkConst ``True) info.type,
      mkApp2 head inner outer, mkApp2 head outer outer, mkApp2 head outer (mkConst `wrong),
      mkApp3 head.appFn! outer outer inner] do
    if (DebugClaim.read? env wrong).isSome then throwError "unverified thunk scope"

-- The debug caller needs an external continuation. The checked sleep thunk supplies its own.
run_meta do
  let stack ← getConstInfo ``dbgStackTraceIf.certified.refines
  let sleep ← getConstInfo ``IO.sleep.certified.refines
  let some runs ← closureRuns? stack.type | throwError "missing debug continuation"
  unless runs.arguments && (← closureRuns? sleep.type).isNone do
    throwError "wrong callback requirements"

end CertiLeanTest.Certify.DebugCalls
