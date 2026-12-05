/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Decide

/-!
# Tests for `certified_decide` on roots with a string literal or a large natural literal

Roots of `decide` goals can build a string literal (`lean_mk_string_unchecked`, for example
`Std.Http.Header.IsValidHeaderName "_"`) or a large natural literal such as `2 ^ 63`
(`lean_cstr_to_nat`, for example `Int64.minValue.toInt ≤ Int8.minValue.toInt`). Both are functions of the Lean runtime that the
header declares without a body, so no header row (a theorem about a Clight body) describes them;
their calls step through the external calls of the runtime interface. In the goals below the
literal is passed to a function of the C file, and the body validator of `certify` leaves one hole
in the root, at the call of that function, not at the literal:

* `startsWithUnderscore "_" = true`: the root leaves its hole at the call of
  `startsWithUnderscore`, which has a `String` parameter and is rejected on its own in S;
* `isLarge 9223372036854775808 = true`: the root leaves its hole at the call of `isLarge`, which
  has a `Nat` parameter and is certified on its own only on the contract route, without a
  level-(3) claim.

Both goals stay rejected; each rejection names the function.
-/

namespace LeanCodegen.Tactic.DecideTests.Literals

/-- Whether the first character of `s` is `_`. -/
@[noinline] def startsWithUnderscore (s : String) : Bool := s.front == '_'

/-- certify rejects LeanCodegen.Tactic.DecideTests.Literals.startsWithUnderscore: S (selection) -/
#guard_msgs (substring := true) in
example : startsWithUnderscore "_" = true := by certified_decide

/-- Whether `n` is above `5`. -/
@[noinline] def isLarge (n : Nat) : Bool := n > 5

/-- certify certifies LeanCodegen.Tactic.DecideTests.Literals.isLarge on the contract route
without a level-(3) claim -/
#guard_msgs (substring := true) in
example : isLarge 9223372036854775808 = true := by certified_decide

end LeanCodegen.Tactic.DecideTests.Literals
