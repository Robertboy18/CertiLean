/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init

/-!
# Arithmetic with explicit release of an intermediate

A finite input guarantees a nonzero modulus. Neither the input nor
the temporary must fit in a tagged word. Signed division also covers
a denominator of zero.
-/

namespace CertiLean.Tactic.ArithmeticChainTests

open EmitC CompCert.V318 Concrete Concrete.Runtime

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.add

example {n : Nat} (x y : Fin n) (d : DigitTable) := Fin.add.certified.total x y d
example (n : Nat) (d : DigitTable) :=
  let x : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  Fin.add.certified.total x x d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.mul

example (d : DigitTable) :=
  let x : Fin (2 ^ 100 + 1) := ⟨2 ^ 100, Nat.lt_succ_self _⟩
  Fin.mul.certified.total x x d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Int.Cooper.resolve_left_inv

example (a p k : Int) (d : DigitTable) := Int.Cooper.resolve_left_inv.certified.total a p k d
example (d : DigitTable) := Int.Cooper.resolve_left_inv.certified.total 0 (2 ^ 130) (-7) d

-- An old argument cannot be treated as a fresh allocation.
example (m t : Memory.State) (b : Block) (valid : m.validBlock b) :
    ¬ OwnedNumber.Fresh m t (.pointer b .zero) :=
  fun h => h.different valid rfl

-- When a remainder retains the numerator, freshness requires a separate proof.
example : ¬ ArithmeticChain.BuildsFresh .mod 0 := fun h => h rfl

-- The emitted addition takes the third argument before the second.
example :
    ¬ (⟨3, [1, 2, 0], rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 3).Matches
      ((ArithmeticChain.inspect Int.Cooper.resolve_left_inv.certified.input.function false).get
        (by decide +kernel)).selection := by
  intro h
  have bad := congrArg (fun xs => xs.map (Option.map Prod.fst)) h.2
  revert bad
  decide +kernel

end CertiLean.Tactic.ArithmeticChainTests
