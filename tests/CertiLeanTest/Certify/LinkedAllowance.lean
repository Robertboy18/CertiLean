/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean
import Init.Data.String.FindPos

/-!
# A step of the linked retry of a rejected function

`String.Slice.posLT` calls `String.Slice.posLE`, which calls itself and
`String.Pos.Raw.isValidForSlice` of another module. Certify certifies it only with that function
linked, in a step that costs between 200,000 and 300,000 thousand heartbeats, those of the kernel's
checks included. Here it is certified at the default `--linked-heartbeats` of certify, 300,000
thousand, with the kernel's checks counted.
-/

namespace CertiLeanTest.LinkedAllowance

set_option certified.checkHeartbeats true

#guard_msgs (drop info, drop warning, error) in
set_option maxHeartbeats 300000 in
certilean String.Slice.posLT with_imports

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms String.Slice.posLT.certified.refines_reached

end CertiLeanTest.LinkedAllowance
