/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-! # Requesting a contract for a local definition -/

namespace CertiLeanTest
open Lean Elab Command CertiLean.Tactic CertiLean.Tactic.Certify

/-- Request the refinement of a local definition even when the default
command selects a bounded source theorem. Keep the recording and bridge checks. -/
elab "check_contract " id:ident : command => do
  let cert ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let action : DecisionM Certified := do
      let (_, recording, _) ← prepareDeclaration f
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f)
        (noTotal? := some "checking the contract route")
    match ← action.run with
    | .ok cert => return cert
    | .error e => throwError "check_contract: {e.phase}: {e.reason}"
  Axioms.assertAxioms #[cert.refines] Axioms.defaultAllowed

end CertiLeanTest
