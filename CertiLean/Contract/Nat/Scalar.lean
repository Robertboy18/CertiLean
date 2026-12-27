/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Call
public import CertiLean.Contract.Rows.Nat.ArithRun

/-!
# Scalar branches of the natural-number runtime

The LP64 shift checks both the result and a reverse shift before returning
a tagged word. Power handles exponents above `UINT_MAX` without allocation
for bases zero and one. The logarithm halves an unsigned word until it is
less than two. Each model below proves the corresponding `NatCall` outcome.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatCall

/-- The nonallocating cases in Lean 4.37's `lean.h`, lines 1891–1908, on represented
inputs. The zero test precedes even the scalar test of the shift count. -/
def shiftFast : Value → Value → Option Value
  | .long x, y =>
    let a := x >>> 1
    if a = 0 then some (.long x)
    else match y with
      | .long w =>
        let b := w >>> 1
        if b < 64 then
          let r := a <<< b
          if r ≤ NatArith.maxSmall ∧ r >>> b = a then some (.long (taggedWord r.toNat))
          else none
        else none
      | _ => none
  | _, _ => none

/-- A nonzero input whose result fits cannot require a full-word shift. -/
theorem shift_lt {a b : Nat} (pos : 0 < a) (fits : a <<< b < Source.Model.bound) : b < 64 := by
  by_cases h : b < 64
  · exact h
  have below : 2 ^ 63 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.shiftLeft_eq] at fits
  exact False.elim (Nat.not_le_of_gt fits (Nat.le_trans below (Nat.le_mul_of_pos_left _ pos)))

/-- On two tagged operands the scalar path returns precisely when the result fits in
a tagged word. Shifting back excludes outputs with lost high bits. -/
theorem shiftFast_tagged {a b : Nat} (ha : a < Source.Model.bound) (hb : b < Source.Model.bound) :
    shiftFast (.long (taggedWord a)) (.long (taggedWord b)) =
      if a <<< b < Source.Model.bound then some (.long (taggedWord (a <<< b))) else none := by
  have max : NatArith.maxSmall.toNat = 2 ^ 63 - 1 := rfl
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have ux := MpzGhost.taggedWord_shiftRight_toNat ha
  have uy := MpzGhost.taggedWord_shiftRight_toNat hb
  simp only [shiftFast]
  generalize taggedWord a >>> 1 = x at ux ⊢
  generalize taggedWord b >>> 1 = y at uy ⊢
  by_cases zero : x = 0
  · have h : a = 0 := ux.symm.trans (by rw [zero]; rfl)
    rw [ite_eq_left zero, h, Nat.shiftLeft_eq, Nat.zero_mul, ite_eq_left (by decide)]
  rw [ite_eq_right zero]
  have pos : 0 < a := Nat.pos_of_ne_zero fun z => zero (UInt64.toNat_inj.mp (ux.trans z))
  by_cases short : b < 64
  · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by simpa [uy] using short))]
    have shifted : (x <<< y).toNat = (a <<< b) % 2 ^ 64 := by
      rw [UInt64.toNat_shiftLeft, ux, uy, Nat.mod_eq_of_lt short]
    have reverse : (x <<< y >>> y).toNat = (a <<< b) % 2 ^ 64 / 2 ^ b := by
      rw [UInt64.toNat_shiftRight, shifted, uy, Nat.mod_eq_of_lt short, Nat.shiftRight_eq_div_pow]
    simp only [UInt64.le_iff_toNat_le, max, shifted]
    by_cases fits : a <<< b < Source.Model.bound
    · have small : (a <<< b) % 2 ^ 64 = a <<< b := Nat.mod_eq_of_lt (by omega)
      have back : x <<< y >>> y = x := by
        apply UInt64.toNat_inj.mp
        rw [reverse, small, ux, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      rw [small, ite_eq_left ⟨by omega, back⟩, ite_eq_left fits]
    · have failed : ¬ ((a <<< b) % 2 ^ 64 ≤ 2 ^ 63 - 1 ∧ x <<< y >>> y = x) := by
        rintro ⟨le, back⟩
        have eq := congrArg UInt64.toNat back
        rw [reverse, ux] at eq
        have lower := Nat.div_mul_le_self ((a <<< b) % 2 ^ 64) (2 ^ b)
        rw [eq, ← Nat.shiftLeft_eq] at lower
        omega
      rw [ite_eq_right failed, ite_eq_right fits]
  · rw [ite_eq_right (show ¬ y < 64 by simpa [UInt64.lt_iff_toNat_lt, uy] using short),
      ite_eq_right (fun small => short (shift_lt pos small))]

/-- A ghost distinguishes the two normalized representations. The tagged and
MPZ read lemmas also recover the machine value in each case. -/
theorem representation {ghost : MpzGhost} {m : Memory.State} {x : Value} {a : Nat}
    (read : ghost.natOf m x = some a) :
    (a < Source.Model.bound ∧ x = .long (taggedWord a)) ∨
      (Source.Model.bound ≤ a ∧ ∃ b, x = .pointer b Offset.zero) := by
  rcases NatComparison.natOf_shape read with ⟨_, rfl, odd, _⟩ | ⟨b, rfl⟩
  · obtain ⟨small, rfl⟩ := NatArith.tagged_of_natOf odd read
    exact .inl ⟨small, rfl⟩
  · exact .inr ⟨(CertiLean.Tactic.Header.NatArithRun.mpzOf_of_natOf read).1, b, rfl⟩

/-- A represented operand below the bound is the tagged word of its value. -/
theorem tagged_of_small {ghost : MpzGhost} {m : Memory.State} {x : Value} {n : Nat}
    (read : ghost.natOf m x = some n) (small : n < Source.Model.bound) :
    x = .long (taggedWord n) :=
  ((representation read).resolve_right (fun h => Nat.not_le_of_gt small h.1)).2

/-- The scalar branch returns exactly the results that fit. The zero test
precedes the scalar test on the exponent, including every MPZ shift count. -/
theorem shiftFast_eq {ghost : MpzGhost} {m : Memory.State} {x y : Value} {a b : Nat}
    (readX : ghost.natOf m x = some a) (readY : ghost.natOf m y = some b) :
    shiftFast x y =
      if a <<< b < Source.Model.bound then some (.long (taggedWord (a <<< b))) else none := by
  rcases representation readX with ⟨ha, rfl⟩ | ⟨large, _, rfl⟩
  · by_cases zero : a = 0
    · subst a
      rw [Nat.zero_shiftLeft, ite_eq_left ha]
      cases y <;> rfl
    rcases representation readY with ⟨hb, rfl⟩ | ⟨large, _, rfl⟩
    · exact shiftFast_tagged ha hb
    · have fails : ¬ a <<< b < Source.Model.bound := fun fits =>
        Nat.not_le_of_gt (Nat.lt_trans (shift_lt (Nat.pos_of_ne_zero zero) fits) (by decide)) large
      have nz : taggedWord a >>> 1 ≠ 0 := by
        intro h
        exact zero ((MpzGhost.taggedWord_shiftRight_toNat ha).symm.trans (by rw [h]; rfl))
      simp [shiftFast, fails, nz]
  · have big : Source.Model.bound ≤ a <<< b := by
      rw [Nat.shiftLeft_eq]
      exact Nat.le_trans large (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [ite_eq_right (Nat.not_lt.mpr big)]
    rfl

/-- Any successful scalar outcome on represented inputs satisfies the existing
contract, including zero shifted by an arbitrary MPZ count. No memory changes. -/
theorem shiftFast_model {ghost : MpzGhost} {memory : Memory.State}
    {x y result : Value} {a b : Nat} (readX : ghost.natOf memory x = some a)
    (readY : ghost.natOf memory y = some b) (fast : shiftFast x y = some result) :
    Domain .shiftLeft ghost memory [x, y] (a <<< b) ∧
      NatArith.Builds ghost memory (a <<< b) result memory := by
  rw [shiftFast_eq readX readY] at fast
  split at fast
  · next small =>
    refine ⟨⟨[a, b], .cons readX (.cons readY .nil), ?_, rfl⟩,
      .inl ⟨small, (Option.some.inj fast).symm, rfl⟩⟩
    by_cases zero : a = 0
    · exact .inl zero
    · exact .inr (Nat.lt_trans (shift_lt (Nat.pos_of_ne_zero zero) small) (by decide))
  · contradiction

/-- The call to `lean_nat_big_shiftl` is reached exactly on the large results
of the allowed domain. The count is tagged and fits `unsigned`. Every result
allocates an MPZ and a satisfiable ghost gives such a result at the next block. -/
theorem shiftSlow_model {ghost : MpzGhost} {m : Memory.State} {x y : Value} {a b : Nat}
    (readX : ghost.natOf m x = some a) (readY : ghost.natOf m y = some b)
    (allowed : Source.Model.NatCallOp.shiftLeft.Guard [a, b]) (slow : shiftFast x y = none) :
    Domain .shiftLeft ghost m [x, y] (a <<< b) ∧
      b < 2 ^ 32 ∧ y = .long (taggedWord b) ∧ Source.Model.bound ≤ a <<< b ∧
      (∀ result out, NatArith.Builds ghost m (a <<< b) result out →
        Allocates ghost m (a <<< b : Nat) result out) ∧
      (Satisfiable ghost m → ∃ out, NatArith.Builds ghost m (a <<< b)
        (.pointer m.nextBlock Offset.zero) out) := by
  have large : Source.Model.bound ≤ a <<< b := by
    rw [shiftFast_eq readX readY] at slow
    split at slow
    · contradiction
    · exact Nat.le_of_not_lt (by assumption)
  have nonzero : a ≠ 0 := by
    rintro rfl
    rw [Nat.zero_shiftLeft] at large
    exact absurd large (by decide)
  have short : b < 2 ^ 32 := Or.resolve_left allowed nonzero
  have count := tagged_of_small readY (Nat.lt_trans short (by decide))
  refine ⟨⟨[a, b], .cons readX (.cons readY .nil), allowed, rfl⟩, short, count, large, ?_, ?_⟩
  · rintro result out (⟨small, _⟩ | ⟨_, allocated⟩)
    · exact absurd small (Nat.not_lt.mpr large)
    · exact allocated
  · intro ready
    obtain ⟨r, out, allocated⟩ := ready.allocates (a <<< b : Nat)
    exact ⟨out, .inr ⟨large, allocated.1 ▸ allocated⟩⟩

/-- For every exponent too large for the runtime call to `mpz::pow`, the
guard selects exactly the two returning branches. Both return the original
tagged word with no allocation, and that word represents the Lean power. -/
theorem powLarge_model {ghost : MpzGhost} {m : Memory.State} {x y : Value} {a e : Nat}
    (base : ghost.natOf m x = some a) (exponent : ghost.natOf m y = some e)
    (large : 2 ^ 32 ≤ e) :
    (Source.Model.NatCallOp.pow.Guard [a, e] ↔
      x = .long (taggedWord 0) ∨ x = .long (taggedWord 1)) ∧
    (Source.Model.NatCallOp.pow.Guard [a, e] →
      Domain .pow ghost m [x, y] (a ^ e) ∧ NatArith.Builds ghost m (a ^ e) x m) := by
  have guard : Source.Model.NatCallOp.pow.Guard [a, e] ↔ a ≤ 1 := by
    simp [Source.Model.NatCallOp.Guard, Nat.not_lt.mpr large]
  have fits (h : a ≤ 1) : a < Source.Model.bound := Nat.lt_of_le_of_lt h (by decide)
  refine ⟨guard.trans ⟨?_, ?_⟩, ?_⟩
  · intro h
    rw [tagged_of_small base (fits h)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · rw [MpzGhost.natOf_taggedWord _ _ (by decide)] at base
      cases base
      decide
    · rw [MpzGhost.natOf_taggedWord _ _ (by decide)] at base
      cases base
      decide
  · intro valid
    refine ⟨⟨[a, e], .cons base (.cons exponent .nil), valid, rfl⟩, ?_⟩
    have h := guard.mp valid
    have answer : a ^ e = a := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
      · exact Nat.zero_pow (by omega)
      · exact Nat.one_pow e
    rw [answer]
    exact .inl ⟨fits h, tagged_of_small base (fits h), rfl⟩

/-- The `unsigned` counter and `size_t` operand of `lean_nat_log2` on a scalar. -/
def log2Loop (n : UInt64) (r : UInt32) : UInt32 :=
  if 2 ≤ n.toNat then log2Loop (n / 2) (r + 1) else r
termination_by n.toNat
decreasing_by
  rw [UInt64.toNat_div]
  exact Nat.log2_terminates _ (by assumption)

/-- Each division decreases the remaining count by exactly one. The bound
on the final value rules out unsigned counter overflow at every iteration. -/
theorem log2Loop_count (n : UInt64) (r : UInt32)
    (room : r.toNat + n.toNat.log2 < 2 ^ 32) :
    (log2Loop n r).toNat = r.toNat + n.toNat.log2 := by
  rw [Nat.log2_def n.toNat] at room ⊢
  rw [log2Loop]
  split
  · rename_i more
    rw [ite_eq_left more] at room
    have next : (r + 1).toNat = r.toNat + 1 := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by omega : r.toNat + 1 < 2 ^ 32)
    have halve : (n / 2).toNat = n.toNat / 2 := UInt64.toNat_div _ _
    rw [log2Loop_count _ _ (by rw [next, halve]; omega), next, halve]
    omega
  · simp
termination_by n.toNat
decreasing_by
  rw [UInt64.toNat_div]
  exact Nat.log2_terminates _ (by assumption)

/-- The scalar logarithm has at most 62 iterations. Its LP64 loop returns
the tagged Lean result without changing memory, including at zero. -/
theorem log2_model (ghost : MpzGhost) (m : Memory.State) {n : Nat}
    (small : n < Source.Model.bound) :
    let w := taggedWord n
    let r := (log2Loop (w >>> 1) 0).toNat
    Domain .log2 ghost m [.long w] n.log2 ∧
      NatArith.Builds ghost m n.log2 (.long (taggedWord r)) m := by
  have lt : n.log2 < 63 := by
    by_cases zero : n = 0
    · rw [zero]; decide
    exact (Nat.log2_lt zero).mpr small
  refine ⟨⟨[n], .cons (MpzGhost.natOf_taggedWord ghost m small) .nil, trivial, rfl⟩,
    .inl ⟨Nat.lt_trans lt (by decide), ?_, rfl⟩⟩
  have unbox := MpzGhost.taggedWord_shiftRight_toNat small
  rw [log2Loop_count _ _ (by simp only [unbox, UInt32.toNat_zero, Nat.zero_add]; omega), unbox]
  simp

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatCall
