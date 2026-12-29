/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Form
import CertiLean.Tactic.Certify.Report.ClosureRuns
import Init.Util

/-!
# Address reads with preallocated closures

The reader inherits its closures from a static plan. Check that the same
code map survives a sequence of initializer stores and reaches each
callback. A read-only comparison also works without any such stores.
-/

namespace CertiLeanTest.Certify.AddressStartup

open Lean Lean.Meta Lean.Elab CertiLean CertiLean.EndToEnd
open CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A named closure stored in the generated file. -/
@[noinline] def identity (xs : List Nat) := xs

/-- A non-literal initializer called once. -/
@[noinline] def seed (n : Nat) : Nat := n + 1

/-- The reader applies a callback to its stored function. -/
unsafe def stored (xs : Array Nat) (f : (List Nat → List Nat) → USize → Nat) : Nat :=
  f identity (ptrAddrUnsafe xs) + seed 42

/-- This address comparison has no dynamic initialization or application. -/
unsafe def staticCompare (x : List Nat → List Nat) : Bool :=
  ptrAddrUnsafe x == ptrAddrUnsafe identity

/-- A constant installed by a direct store. -/
def initial : Nat := seed 673

/-- A direct initializer and the static closure occur in the same file. -/
unsafe def direct (x : List Nat → List Nat) : Nat :=
  if ptrAddrUnsafe x == ptrAddrUnsafe identity then initial else 0

run_cmd Command.liftTermElabM do
  for (name, callback) in [(``stored, true), (``staticCompare, false), (``direct, false)] do
    let .ok proof ← (certifyDeclaration name).run | throwError "{name} did not certify"
    let env ← getEnv
    let key := proof.refines.getPrefix ++ `refines_initial_cells
    let some info := env.find? key | throwError "missing {key} {proof.costs.filterMap (·.notAdded?)}"
    let some (premises, _, _) := AddressScope.form? env info.type
      | throwError "unrecognized startup"
    let ((reported, _), memories) := claimReportWithReached env key
    unless reported == some premises && memories.isSome && evaluatedRun info.type &&
        (unlistedBinders env key info.type).isEmpty &&
        premises.contains AddressScope.callbacks == callback &&
        (← closureRuns? info.type).isSome == callback do
      throwError "incorrect callback requirement for {name}"
    let wrong := info.type.replace fun e =>
      if e.isAppOfArity ``Closing.Input.directContext 1 then
        some (mkApp2 (mkConst ``id [.succ .zero]) (mkConst ``EmitC.Direct.Context) e)
      else none
    unless wrong != info.type && (AddressScope.form? env wrong).isNone do
      throwError "accepted an unrecognized code map"

#assert_axioms stored.certified.refines_initial_cells
#assert_axioms staticCompare.certified.refines_initial_cells
#assert_axioms direct.certified.refines_initial_cells

end CertiLeanTest.Certify.AddressStartup
