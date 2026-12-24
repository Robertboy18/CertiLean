/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLeanCertify.Claim

/-! Test the choice of a counted claim beside a conditional verdict. -/

namespace CertiLeanTest.Certify.Conditional

open Lean Elab Command CertiLean.Tactic CertiLean.Tactic.Certify CertiLeanCertify

/-- Check both proofs and print which theorem supplies the report's premises. -/
elab "check_conditional " id:ident : command => do
  let names ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let before ← getEnv
    let action : DecisionM Certified := do
      let (_, recording, _) ← prepareDeclaration f
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f)
        (retry := retryConditional f)
    let .ok verdict ← action.run | throwError "rejected {f}"
    let added := addedTheorems before (← getEnv)
    let claim ← reportedClaim f verdict.refines added
    let ns := f ++ `certified
    let some reached := (reachedNames (ns ++ `refines_counted)).find? added.contains
      | throwError "missing counted claim"
    let some premises := claim.premises? | throwError "unclassified"
    logInfo m!"{claim.reported.replacePrefix ns .anonymous}, {premises.size} premises"
    return #[verdict.refines, reached]
  Axioms.assertAxioms names Axioms.defaultAllowed

def enabled : Std.Format.FlattenAllowability → Bool
  | .allow true => true
  | _ => false

/--
info: refines_counted_reached_complete, 0 premises
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional enabled

def result : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

/--
info: refines, 3 premises
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_conditional result

end CertiLeanTest.Certify.Conditional
