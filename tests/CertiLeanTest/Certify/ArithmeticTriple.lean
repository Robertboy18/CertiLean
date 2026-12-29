/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.Int.Linear
import Init.Data.Fin.Basic

/-!
# Arithmetic after an intermediate release

The first example reuses the modulus after a subtraction and addition.
The signed examples negate a quotient and a remainder respectively.
The latter can retain the first allocation when the divisor is zero.
-/

namespace CertiLean.Tactic.ArithmeticTripleTests

open EmitC CompCert.V318 Concrete Concrete.Runtime

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.sub

example {n : Nat} (x y : Fin n) (d : DigitTable) := Fin.sub.certified.total x y d

example (d : DigitTable) :=
  let x : Fin (2 ^ 130 + 1) := ⟨2 ^ 130, Nat.lt_succ_self _⟩
  Fin.sub.certified.total x x d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Int.Internal.Linear.cdiv

example (x y : Int) (d : DigitTable) := Int.Internal.Linear.cdiv.certified.total x y d
example (d : DigitTable) := Int.Internal.Linear.cdiv.certified.total (2 ^ 130) 0 d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Int.Internal.Linear.cmod

example (x y : Int) (d : DigitTable) := Int.Internal.Linear.cmod.certified.total x y d
example (d : DigitTable) := Int.Internal.Linear.cmod.certified.total (2 ^ 130) 0 d
example (d : DigitTable) := Int.Internal.Linear.cmod.certified.total (-(2 ^ 130)) 0 d

-- A zero intermediate used as a denominator could retain an original
-- parameter. The release rule requires the owned argument instead.
example (l : ArithmeticChain.Layout) (h : l.reverse = true) :
    ¬ ArithmeticChain.Triple.CanTransfer l .mod 0 := by
  simp [ArithmeticChain.Triple.CanTransfer, ArithmeticChain.BuildsFresh, h]

example (l : ArithmeticChain.Layout) (h : l.reverse = false) :
    ArithmeticChain.Triple.CanTransfer l .mod 0 := by
  simp [ArithmeticChain.Triple.CanTransfer, h]

-- Changing the operand order disagrees with the actual first subtraction.
example :
    ¬ (⟨3, [0, 1, 2], rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 3).Matches
      (((ArithmeticChain.Triple.inspect Fin.sub.certified.input.function false false).get
        (by decide +kernel)).selection false) := by
  intro h
  have bad := congrArg (fun xs => xs.map (Option.map Prod.fst)) h.2
  revert bad
  decide +kernel

end CertiLean.Tactic.ArithmeticTripleTests
