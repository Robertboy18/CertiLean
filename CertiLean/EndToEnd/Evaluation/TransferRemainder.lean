/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticTransfer

/-!
# Remainders that transfer ownership

Both natural and signed remainders return a big numerator unchanged,
with an extra reference, when the denominator is tagged zero. In this
position the numerator is a fresh intermediate, so this path is safe.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

variable {p : CheckedProgram} {d : DigitTable} {l : Layout}

/-- Split on the concrete runtime effect, using the digit table that
also interprets the caller's other arithmetic operations. -/
theorem transferRemainder {A S K : Type} {e : Numbers.Codec A} {a b r zero : A}
    {g : Clight.Function} {m : Memory.State} {x y : Value}
    (family : Contract.Family S K)
    (left : Numbers.Reads e d.ghost m x a)
    (right : Numbers.Reads e d.ghost m y b)
    (tag : e.read d.ghost m (.long (taggedWord 0)) = some zero)
    (byZero : b = zero → r = a)
    (fresh : Contract.Effect.remainder x y = .built → Builds p d g [x, y] m e r)
    (keep : ∀ ⦃block : Block⦄ ⦃n : A⦄ (memory : Memory.State), memory.validBlock block →
      (∀ later, memory.PreservesExistingBlocks later →
        family.Admits d.ghost later ∧
        e.read d.ghost later (.pointer block .zero) = some n ∧
        Contract.CountReady later (.pointer block .zero)) →
      NatRemainder.CallRetainsNat p (chosenBase p d.ghost) d.ghost g
        [.pointer block .zero, .long (taggedWord 0)] memory (.pointer block .zero)) :
    Builds p d g [x, y] m e r ∨
      (r = a ∧ ∃ block, x = .pointer block .zero ∧
        NatRemainder.CallRetainsNat p (chosenBase p d.ghost) d.ghost g [x, y] m x) := by
  by_cases effect : Contract.Effect.remainder x y = .built
  · exact .inl (fresh effect)
  unfold Contract.Effect.remainder at effect
  split at effect
  · rename_i block off word
    split at effect
    · rename_i isZero
      subst word
      obtain ⟨rfl, valid, _⟩ := left.live block off rfl
      exact .inr ⟨byZero (Option.some.inj (right.value.symm.trans tag)), block, rfl,
        keep (n := a) m valid fun later h =>
          let old := left.preserved d.ghost_framed h
          ⟨family.admits_of_satisfiable ((reader d).ready later),
            old.value, (old.live block .zero rfl).2.2⟩⟩
    · exact absurd rfl effect
  · exact absurd rfl effect

/-- The numerator is the owned intermediate when the emitted call
passes its operands in this order. -/
theorem Transfer.mod {a b : Nat} (slice : NatArithRun.Slice p .mod)
    (forward : l.reverse = false) :
    Transfer p Numbers.nat (NatArithRun.lp64Function .mod) l a b (a % b) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro d m v n h
    rcases Contract.NatComparison.natOf_shape h.value with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ <;> trivial
  intro d m x y left right
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have layer := Code.registry p d.ghost
  have arithmetic := NatArith.contracts p d.ghost
  simp only [Layout.pick, forward, Bool.false_eq_true, ↓reduceIte, true_and]
  refine transferRemainder Contract.NatArith.family left right
    (MpzGhost.natOf_taggedWord d.ghost m (n := 0) (by decide))
    (fun zero => by rw [zero, Nat.mod_zero]) ?_ (slice.retainsApply scalar arithmetic)
  intro built
  exact OwnedNumber.ofNat (slice.modReturns scalar layer arithmetic d.ghost_framed m built
    fun later h => ⟨Contract.NatArith.family.admits_of_satisfiable ((reader d).ready later),
      (left.preserved d.ghost_framed h).value, (right.preserved d.ghost_framed h).value⟩)

end CertiLean.EmitC.ArithmeticChain
