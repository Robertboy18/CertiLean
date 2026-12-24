/-! # Small arithmetic proofs for the declaration comparator -/

namespace CertiLean.Tactic.DecideTests
theorem pow_lt : 10 < 2 ^ 5 := by decide
theorem uint8_facts : (3 : UInt8) < 5 ∧ (7 : UInt8) ≠ 2 := by decide
theorem all_fact : [1, 2, 3].all (· < 5) = true := by decide
end CertiLean.Tactic.DecideTests
