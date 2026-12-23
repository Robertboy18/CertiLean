/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.AssumedReached
import CertiLeanCertify.Claim

/-! A reached claim can be stated under its own argument assumption even when the
parameter types require the report to keep the conditional claim. -/

open Lean CertiLean.Tactic.Certify CertiLeanCertify

certilean String.instDecidableLtPos
certilean Lean.Syntax.getId

certilean_assumed String.instDecidableLtPos.certified.refines_reached
certilean_assumed Lean.Syntax.getId.certified.typed_reached

#assert_axioms String.instDecidableLtPos.certified.refines_reached_assumed
  Lean.Syntax.getId.certified.typed_reached_assumed

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  for (f, primary) in [(``String.instDecidableLtPos, ``String.instDecidableLtPos.certified.refines),
      (``Lean.Syntax.getId, ``Lean.Syntax.getId.certified.typed)] do
    let secondary := primary.appendAfter "_reached_assumed"
    unless (← Assumed.takesArrays f) && claimTheorem env primary none true == primary &&
        (claimReport env secondary).1 == some #[] &&
        claimAssumptions env [secondary] == #[``CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent] do
      throwError "unexpected selection or assumptions for {f}"

/-- error: expected f.certified.refines_reached or f.certified.typed_reached -/
#guard_msgs in
certilean_assumed Lean.Syntax.getId.certified.typed
