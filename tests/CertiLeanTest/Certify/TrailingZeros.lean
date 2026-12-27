/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-!
# Trailing-zero runtime bodies

Both claims must cover the original number table. Neither root symbol
is an external premise, and the standard library sees only nonzero words.
-/

namespace CertiLean.Tactic.TrailingTests

open CompCert.V318 Concrete Concrete.Runtime
open Header.Inline Header.Inline.TrailingZeros

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Int.trailingZeros

-- Negative scalars and MPZ values satisfy the same number-table step.
example : Refines (Source.Model.NumberOp.table.Step .trailingZeros) MpzTied (code .int) :=
  Int.trailingZeros.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.trailingZeros

-- The natural branch unboxes the full tagged payload.
example : Refines (Source.Model.NumberOp.table.Step .natTrailingZeros) MpzTied (code .nat) :=
  Nat.trailingZeros.certified.refines

-- The two word operations, scalar test and result allocator are the entire boundary.
example (d : Contract.NumberDomain) :
    (code d).externals = ["lean_is_scalar", "std::countr_zero<size_t>",
      "mpz_value(a).trailing_zeros()", "lean_big_usize_to_nat"] ∧
    (code d).undefined = [] := by
  cases d <;> decide +kernel

-- Zero must bypass the standard-library operation.
example (g : MpzGhost) (m out : Memory.State) (v : Value) :
    ¬ library.rule g [.long 0] m v out := by
  rintro ⟨w, _, same, bit, _⟩
  cases same
  exact bit.boundary (Int.dvd_zero _)

-- The MPZ method cannot be invoked on a scalar word.
example (g : MpzGhost) (m out : Memory.State) (v : Value) (w : UInt64) :
    ¬ mpz.rule g [.long w] m v out := by
  rintro ⟨_, _, _, same, _⟩
  cases same

-- The same divisibility boundary applies to a negative integer.
example : FirstBit (-24) 3 := first (by decide : (-24 : Int) ≠ 0)

end CertiLean.Tactic.TrailingTests
