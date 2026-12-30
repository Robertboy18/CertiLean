/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import Init.Data.UInt.Modular
import Init.Data.UInt.Lemmas
import Init.Data.Nat.Mod
import Init.Omega

/-!
# The double-and-add invariant for `lean_uint64_mul_mod`

The alternate branch of lean.h:2371–2394 avoids 128-bit arithmetic. It keeps
both the partial product and the current summand below the modulus. The
invariant `pending` uses naturals for the product that can exceed 64 bits.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

/-- `lean_uint64_add_mod` avoids an overflowing addition by comparing
against the difference before choosing the operation. -/
def addMod (a b m : UInt64) : UInt64 :=
  if a ≥ m - b then a - (m - b) else a + b

variable {a b m r : UInt64}

theorem addMod_toNat (ha : a < m) (hb : b < m) :
    (addMod a b m).toNat = (a.toNat + b.toNat) % m.toNat := by
  have le : b ≤ m := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hb))
  have sub := UInt64.toNat_sub_of_le m b le
  have bound := m.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at ha hb
  unfold addMod
  split
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ h, sub]
    have := UInt64.le_iff_toNat_le.mp h
    rw [Nat.mod_eq_sub_mod (show a.toNat + b.toNat ≥ m.toNat by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i h
    have := mt UInt64.le_iff_toNat_le.mpr h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem addMod_lt (ha : a < m) (hb : b < m) : addMod a b m < m := by
  rw [UInt64.lt_iff_toNat_lt, addMod_toNat ha hb]
  exact Nat.mod_lt _ (Nat.zero_lt_of_lt (UInt64.lt_iff_toNat_lt.mp ha))

def accumulate (a b r m : UInt64) : UInt64 :=
  if b &&& 1 = 0 then r else addMod r a m

def double (a b m : UInt64) : UInt64 :=
  if b >>> 1 = 0 then a else addMod a a m

def pending (a b r m : UInt64) : Nat :=
  (r.toNat + a.toNat * b.toNat) % m.toNat

theorem accumulate_lt (ha : a < m) (hr : r < m) : accumulate a b r m < m := by
  unfold accumulate
  split
  · exact hr
  · exact addMod_lt hr ha

theorem double_lt (ha : a < m) : double a b m < m := by
  unfold double
  split
  · exact ha
  · exact addMod_lt ha ha

theorem half (b : UInt64) : (b >>> 1).toNat = b.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_one, Nat.shiftRight_eq_div_pow]

private theorem accumulate_toNat (ha : a < m) (hr : r < m) :
    (accumulate a b r m).toNat =
      (r.toNat + a.toNat * (b.toNat % 2)) % m.toNat := by
  have low : (b &&& 1).toNat = b.toNat % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
  unfold accumulate
  split
  · rename_i h
    rw [← low, h, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp hr)).symm
  · rename_i h
    have bit : b.toNat % 2 = 1 := by
      have ne : (b &&& 1).toNat ≠ (0 : UInt64).toNat := mt UInt64.toNat_inj.mp h
      rw [low, UInt64.toNat_zero] at ne
      exact (Nat.mod_two_eq_zero_or_one _).resolve_left ne
    rw [bit, Nat.mul_one, addMod_toNat hr ha]

private theorem double_product (ha : a < m) :
    (double a b m).toNat * (b >>> 1).toNat % m.toNat =
      (a.toNat + a.toNat) * (b.toNat / 2) % m.toNat := by
  unfold double
  split
  · rename_i h
    simp only [← half b, h, UInt64.toNat_zero, Nat.mul_zero]
  · rw [addMod_toNat ha ha, Nat.mod_mul_mod, half]

/-- A pass preserves the desired answer. In particular the last pass
can skip doubling even when `b` has its low bit set. -/
theorem advance (ha : a < m) (hr : r < m) :
    pending (double a b m) (b >>> 1) (accumulate a b r m) m = pending a b r m := by
  unfold pending
  rw [accumulate_toNat ha hr, Nat.mod_add_mod, ← Nat.add_mod_mod, double_product ha,
    Nat.add_mod_mod, Nat.add_assoc, ← Nat.mul_two, Nat.mul_assoc, ← Nat.mul_add,
    Nat.add_comm (b.toNat % 2), Nat.div_add_mod]

theorem initial (a b : UInt64) (hm : m ≠ 0) :
    pending (a % m) b 0 m = (a.mulMod b m).toNat := by
  rw [pending, UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_mod,
    Nat.mod_mul_mod, UInt64.toNat_mulMod hm]

theorem finished (a : UInt64) (hr : r < m) : pending a 0 r m = r.toNat := by
  rw [pending, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero,
    Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp hr)]

end CertiLean.Tactic.Header.Inline.MulMod
