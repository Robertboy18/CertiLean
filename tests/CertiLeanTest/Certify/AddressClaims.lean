/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Form
import CertiLean.Tactic.Certify.Report.ClosureRuns
import Init.Util

/-!
# Boundaries of the external address reader

A pointer token alone carries no number. Check the actual external
link, the scope of its placement and the callback obligation.
-/

namespace CertiLeanTest.Certify.AddressClaims

open Lean Lean.Elab Lean.Meta CertiLean CertiLean.EndToEnd
open CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A distinct assignment for testing a mismatch between source and external. -/
def fixed := Address.Placement.slots 16 (by decide) (by decide)

-- The valid bytes of a slot end before the next slot starts.
example : fixed.atOffset .one 15 = some 31 := by decide
example : fixed.atOffset .one 16 = none := by decide
example : fixed.word (.long 0) = none := by decide

/-- The unplaced case cannot contribute a source run. -/
theorem missing {p : Address.Placement} {w : BlockAllocation} {a : SourceAddress}
    (absent : p.region (w.embedding a) = none) (x : UInt64) :
    ¬ Address.Read p w (.heap a) x := by
  intro read
  cases read with
  | heap _ hit => simp [Address.Placement.atOffset, absent] at hit

-- Any mismatch in the placement or omission of a callback or entry
-- hypothesis must cause the report's exact statement check to fail.
run_cmd Command.liftTermElabM do
  let .ok proof ← (Imported.certifyRefinement ``withPtrAddrUnsafe).run
    | throwError "the higher-order reader did not certify"
  let env ← getEnv
  let name := proof.refines
  let type := (← getConstInfo name).type
  let some (premises, scope, _) := AddressScope.form? env type
    | throwError "unrecognized address claim"
  unless premises.contains AddressScope.placement && premises.contains AddressScope.callbacks &&
      scope.contains AddressScope.addresses && (unlistedBinders env name type).isEmpty do
    throwError "missing address condition"
  for key in [name, name.getPrefix ++ `refines_graph] do
    let statement := (← getConstInfo key).type
    unless (AddressScope.form? env statement).isSome && (← closureRuns? statement).isSome do
      throwError "missing callback in {key}"
  -- With no static objects the new graph starts at the actual Clight
  -- program. The callback still has to run at the caller's code map.
  let graph := name.getPrefix ++ `refines_address_graph
  let served := (← getConstInfo graph).type
  let some (remaining, _, _) := AddressScope.form? env served
    | throwError "missing initialized reader"
  unless remaining == #[AddressScope.callbacks] &&
      (← closureRuns? served) == (← closureRuns? type) do
    throwError "initialized address reader changed its callback obligation"
  for head in [``Address.entries, ``BlockAllocation.Extends, ``CheckedTable.File.Callbacks] do
    let wrong := type.replace fun e =>
      if !e.isAppOf head then none
      else if head == ``Address.entries then some (mkApp (mkConst head) (mkConst ``fixed))
      else some (mkConst ``True)
    unless wrong != type && (AddressScope.form? env wrong).isNone do
      throwError "accepted an altered {head}"

/-- The recorded link can never be an internal cast, even the exact
checked header function. -/
theorem externalOnly (fn : Clight.Function) :
    functionAt withPtrAddrUnsafe.certified.input.program.input.definitions
      (EmitC.LP64ClightContext.sourceIdentifier "lean_ptr_addr") ≠ some (.internal fn) := by
  rw [withPtrAddrUnsafe.certified.verified.linked]
  intro same
  exact nomatch (Option.some.inj same)

#assert_axioms withPtrAddrUnsafe.certified.refines
#assert_axioms withPtrAddrUnsafe.certified.refines_graph
#assert_axioms withPtrAddrUnsafe.certified.refines_address_graph
#assert_axioms externalOnly

end CertiLeanTest.Certify.AddressClaims
