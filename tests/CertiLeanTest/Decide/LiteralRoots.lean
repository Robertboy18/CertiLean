/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on roots with a string literal or a large natural literal

The first goal passes a string literal (`lean_mk_string_unchecked`); the second passes the
natural literal `2 ^ 63` (`lean_uint64_to_nat`). The guards check the callee diagnostics, not
the execution of either literal:

* `startsWithUnderscore` has a `String` parameter and is rejected in selection;
* `isLarge` has a `Nat` parameter and is certified only on the contract route, without a
  level-(3) claim.

Both goals stay rejected; each rejection names the function.
-/

namespace CertiLean.Tactic.DecideTests.Literals

/-- Whether the first character of `s` is `_`. -/
@[noinline] def startsWithUnderscore (s : String) : Bool := s.front == '_'

/-- certify rejects CertiLean.Tactic.DecideTests.Literals.startsWithUnderscore: S (selection) -/
#guard_msgs (substring := true) in
example : startsWithUnderscore "_" = true := by certified_decide

/-- Whether `n` is above `5`. -/
@[noinline] def isLarge (n : Nat) : Bool := n > 5

/-- certify certifies CertiLean.Tactic.DecideTests.Literals.isLarge on the contract route
without a level-(3) claim -/
#guard_msgs (substring := true) in
example : isLarge 9223372036854775808 = true := by certified_decide

end CertiLean.Tactic.DecideTests.Literals
