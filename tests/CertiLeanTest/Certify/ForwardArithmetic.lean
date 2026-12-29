/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.String

/-!
# Numerical results returned through a worker

The first wrapper drops its type index before adding a literal. The
second computes a difference on two fields and returns that number
through the nested source iterator representation.
-/

namespace CertiLean.Tactic.ForwardArithmeticTests

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.succ

example {n : Nat} (x : Fin n) := Fin.succ.certified.total x
example (n : Nat) := Fin.succ.certified.total (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
example := Fin.succ.certified.total (⟨2 ^ 130, Nat.lt_succ_self _⟩ : Fin (2 ^ 130 + 1))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.revChars

example (s : String.Slice) := String.Slice.revChars.certified.total s
example := String.Slice.revChars.certified.total "".toSlice
example := String.Slice.revChars.certified.total "λβ".toSlice

end CertiLean.Tactic.ForwardArithmeticTests
