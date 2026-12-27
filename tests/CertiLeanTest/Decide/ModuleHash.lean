/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Decide

/-!
# Comparing string and slice hashes with only the public API

The implementation of a slice copy is hidden here. Compare the characters
before applying the hash function, also when a character takes several bytes.
-/

namespace CertiLean.Tactic.DecideTests.ModuleHash

public theorem whole : hash "hello" = hash "hello".toSlice := by certified_decide +fast

public theorem reversed : hash "café".toSlice = hash "café" := by certified_decide +fast

public theorem dropped : hash "hello" = hash ("xhello".toSlice.drop 1) := by certified_decide +fast

public theorem middle : hash ("Fπλa".toSlice.drop 1 |>.take 2) = hash "πλ" := by
  certified_decide +fast

public theorem fromEnd : hash ("Fπλa".toSlice.dropEnd 1 |>.takeEnd 2) = hash "πλ" := by
  certified_decide +fast

public theorem clipped : hash "" = hash ("αβγ".toSlice.drop 20) := by certified_decide +fast

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms whole reversed dropped middle fromEnd clipped

-- Different strings give no congruence proof, even if the lengths agree.
example : True := by
  fail_if_success
    have : hash "πλ" = hash ("Fπμa".toSlice.drop 1 |>.take 2) := by certified_decide +fast
  trivial

end CertiLean.Tactic.DecideTests.ModuleHash
