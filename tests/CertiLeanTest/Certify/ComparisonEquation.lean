/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Comparison

/-!
# An unsuccessful optional source equation must not escape elaboration

A candidate may match the shape of the generated function, then fail
when its source equation is checked. In this case no candidate proof
may be returned, and no elaboration error should contaminate the caller.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab

#guard_msgs in
run_cmd Command.liftTermElabM do
  let tryProof (x y : Nat) := do
    let goal ← mkEq (toExpr x) (toExpr y)
    observing? (Comparison.proveEquation goal (← `(tactic| rfl)))
  if (← tryProof 0 1).isSome then throwError "accepted a different source result"
  if (← tryProof 0 0).isNone then throwError "rejected the source result"

end CertiLean.Tactic.Certify
