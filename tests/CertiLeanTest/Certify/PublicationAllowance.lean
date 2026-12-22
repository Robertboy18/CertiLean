/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.PublicationRetries
import CertiLean
import Init.Grind.Interactive

/-!
# A chain of 27 cells fits in the allowance of a publication retry

`Lean.Parser.Tactic.Grind.symIntro` reads the once cell `_closed_27`. Its chain claim costs about
314,000 thousand heartbeats, most of them in the kernel. Here it is certified as the linked retry of
`certify` does it at the default `--linked-heartbeats`: under the limit `retryLimit`, with the
kernel's checks and the dropped attempts counted toward it. Under 400,000 thousand the whole work would
fit too, but the last check gets a sixth of what is left for its steps and stops there.
-/

namespace CertiLeanTest.PublicationAllowance

/-- The limit below is the one of a retry at the default of 300,000 thousand for a step. -/
example : CertiLeanCertify.retryLimit 300000 = 600000 := by decide

set_option certified.checkHeartbeats true
set_option certified.sharedHeartbeats true

#guard_msgs (drop info, drop warning, error) in
set_option maxHeartbeats 600000 in
certilean Lean.Parser.Tactic.Grind.symIntro with_imports

example : ∃ read path, CertiLean.EndToEnd.Closing.Pack.ChainReturns
    Lean.Parser.Tactic.Grind.symIntro.certified.input read path :=
  ⟨_, _, Lean.Parser.Tactic.Grind.symIntro.certified.refines_published_chain ⟨fun _ _ => none⟩⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Lean.Parser.Tactic.Grind.symIntro.certified.refines_published_chain

end CertiLeanTest.PublicationAllowance
