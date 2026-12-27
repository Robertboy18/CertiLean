/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Value

/-!
# The order of unpacked floats and their truncation, for every format

Lean's float model compares two finite unpacked floats of one sign lexicographically, by
exponent and then by mantissa (`UnpackedFloat.compare`), and truncates `m * 2 ^ e` to an integer
by shifting (`UnpackedFloat.roundToInt`). This module states both in terms of the natural number
`scaled spec m e = m * 2 ^ (e - spec.minExponent)` (the value scaled by `2 ^ -spec.minExponent`,
`spec.minExponent < 0`, `minExponent_neg`), for every `Format` `spec`:

* `Canonical spec m e`: the canonical form of the finite floats that `UnpackedFloat.unpack spec`
  returns (`canonical_of_unpack`): `m < 2 ^ spec.mantissaBits`, `spec.minExponent ≤ e`, and a
  normal mantissa `2 ^ spec.mantissaBitsWithoutImplicit ≤ m` above the minimal exponent;
* `compare_scaled`: on canonical floats the lexicographic comparison is the comparison of their
  scaled values;
* `roundToInt_eq`, `roundToInt_positive`: the truncation is `(m <<< e) / 2 ^ (-e)`, the scaled
  value divided by `2 ^ -spec.minExponent`;
* `lt_iff`: a positive unpacked float is below a canonical bound `c` of integral value `N`
  (`scaled spec mc ec = N * 2 ^ -spec.minExponent`) exactly when its truncation is below `N`;
* the three branches of a cast `0. <= a ? (a < c ? (T)a : MAX) : 0` to an unsigned width of
  `N` values with maximum `U < N`: `toInt_of_le_false` (`0. <= a` fails: the `toNat` of the
  truncation `toInt 0 U` is `0`), `le_toInt` (`a < c` fails: the truncation is at least `U`), and
  `floatToIntInRange_eq` (both hold: the truncation is in `[0, N)` and is the result of the
  concrete model's range check `floatToIntInRange` at every range containing it);
* `beq_self_iff`: an unpacked float equals itself exactly when it is not a NaN;
* `lt_neg_iff`: the negation of a canonical bound `c` of integral value `N` is below a negative
  unpacked float exactly when the truncation of its magnitude is below `N`;
* the three branches of a cast `-c < a ? (a < d ? (T)a : MAX) : MIN` of a non-NaN to a signed width,
  for the bounds `c` and `d` of integral values `Nl` and `Nh`: `toInt_le` (`-c < a` fails: the
  truncation `toInt L U` is at most `L`, for `-Nl ≤ L`), `le_toInt_signed` (`a < d` fails: it is
  at least `U`, for `U ≤ Nh`), and `floatToIntInRange_signed` (both hold: the truncation is in
  `(-Nl, Nh)` and is the result of `floatToIntInRange` at every range containing it);
* `scaled_two_pow`: the integral value of a bound `2 ^ i * 2 ^ e`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.FloatOrder

open Float.Model Float.Model.UnpackedFloat

/-- Shifting an extended mantissa right by `n` divides its mantissa by `2 ^ n`. -/
theorem mantissa_shiftRight (em : UnpackedFloat.ExtendedMantissa) (n : Nat) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => show (Nat.repeat _ 0 em).mantissa = _; simp [Nat.repeat]
  | succ n ih =>
    show (UnpackedFloat.ExtendedMantissa.shiftRightOne (em >>> n)).mantissa = _
    simp only [UnpackedFloat.ExtendedMantissa.shiftRightOne, ih, Nat.pow_succ,
      Nat.div_div_eq_div_mul]

/-- The truncation of `m * 2 ^ e` toward zero. -/
theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt s m e = s.apply ((m <<< e.toNat) / 2 ^ (-e).toNat : Nat) := by
  simp only [UnpackedFloat.roundToInt, UnpackedFloat.decreaseExponent,
    UnpackedFloat.shiftToExponent, UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
    mantissa_shiftRight, Int.sub_zero]
  rw [show (0 - (e - (e.toNat : Int))).toNat = (-e).toNat by omega]

/-- The value `m * 2 ^ e` scaled by `2 ^ (-spec.minExponent)`. -/
def scaled (spec : Format) (m : Nat) (e : Int) : Nat :=
  m * 2 ^ (e - spec.minExponent).toNat

/-- The minimal exponent of every format is negative. -/
theorem minExponent_neg (spec : Format) : spec.minExponent < 0 := by
  have := spec.he
  have := spec.hm
  have h : 2 ≤ 2 ^ (spec.exponentBits - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ spec.exponentBits - 1 by omega)
  have h2 : (2 : Int) ^ (spec.exponentBits - 1) = ((2 ^ (spec.exponentBits - 1) : Nat) : Int) := by
    simp
  simp only [Format.minExponent, Format.mantissaBits, h2]
  omega


/-- The finite float `m * 2 ^ e` is in the canonical form of `spec`: the form of the finite
floats of `UnpackedFloat.unpack spec`. -/
structure Canonical (spec : Format) (m : Nat) (e : Int) : Prop where
  lt : m < 2 ^ spec.mantissaBits
  le : spec.minExponent ≤ e
  normal : spec.minExponent < e → 2 ^ spec.mantissaBitsWithoutImplicit ≤ m

/-- Of two canonical floats, the one of the smaller exponent has the smaller scaled value. -/
theorem scaled_lt {spec : Format} {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : Canonical spec m₁ e₁)
    (h₂ : Canonical spec m₂ e₂) (he : e₁ < e₂) : scaled spec m₁ e₁ < scaled spec m₂ e₂ := by
  have hn := h₂.normal (by have := h₁.le; omega)
  have hd : (e₁ - spec.minExponent).toNat + 1 ≤ (e₂ - spec.minExponent).toNat := by
    have := h₁.le; omega
  unfold scaled
  calc m₁ * 2 ^ (e₁ - spec.minExponent).toNat
        < 2 ^ spec.mantissaBits * 2 ^ (e₁ - spec.minExponent).toNat :=
          Nat.mul_lt_mul_of_pos_right h₁.lt (Nat.two_pow_pos _)
    _ = 2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ ((e₁ - spec.minExponent).toNat + 1) := by
          simp only [Format.mantissaBits, ← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ (e₂ - spec.minExponent).toNat :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
    _ ≤ m₂ * 2 ^ (e₂ - spec.minExponent).toNat := Nat.mul_le_mul_right _ hn

/-- On canonical floats, the lexicographic comparison of `UnpackedFloat.compare` is the comparison
of the scaled values. -/
theorem compare_scaled {spec : Format} {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : Canonical spec m₁ e₁)
    (h₂ : Canonical spec m₂ e₂) :
    (compare e₁ e₂).then (compare m₁ m₂) = compare (scaled spec m₁ e₁) (scaled spec m₂ e₂) := by
  rcases Int.lt_trichotomy e₁ e₂ with h | rfl | h
  · rw [Int.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (scaled_lt h₁ h₂ h)]; rfl
  · rw [Int.compare_eq_eq.mpr rfl]
    show compare m₁ m₂ = compare (m₁ * _) (m₂ * _)
    have hp := Nat.two_pow_pos (e₁ - spec.minExponent).toNat
    rcases Nat.lt_trichotomy m₁ m₂ with h | rfl | h
    · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right h hp)]
    · rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
    · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right h hp)]
  · rw [Int.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (scaled_lt h₂ h₁ h)]; rfl

/-- The truncation `(m <<< e) / 2 ^ (-e)` is the scaled value divided by
`2 ^ -spec.minExponent`. -/
theorem shift_div_eq {spec : Format} {m : Nat} {e : Int} (he : spec.minExponent ≤ e) :
    (m <<< e.toNat) / 2 ^ (-e).toNat = scaled spec m e / 2 ^ (-spec.minExponent).toNat := by
  have hneg := minExponent_neg spec
  have hd : (e - spec.minExponent).toNat + (-e).toNat = e.toNat + (-spec.minExponent).toNat := by
    omega
  rw [Nat.shiftLeft_eq, scaled,
    ← Nat.mul_div_mul_right (m * 2 ^ (e - spec.minExponent).toNat) _ (Nat.two_pow_pos (-e).toNat),
    ← Nat.mul_div_mul_right (m * 2 ^ e.toNat) _ (Nat.two_pow_pos (-spec.minExponent).toNat),
    Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hd,
    Nat.add_comm (-e).toNat]

/-- The finite floats of `UnpackedFloat.unpack spec` are canonical. -/
theorem canonical_of_unpack {spec : Format} {b : BitVec spec.numBits} {s : Sign} {m : Nat}
    {e : Int} {h : 0 < m} (hu : UnpackedFloat.unpack spec b = .finite s m e h) :
    Canonical spec m e := by
  have hP : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
  have hmin : spec.minExponent =
      3 - ((2 ^ (spec.exponentBits - 1) : Nat) : Int) - (1 + spec.mantissaBitsWithoutImplicit) := by
    simp [Format.minExponent, Format.mantissaBits]
  have hbias : (spec.exponentBias : Int) = ((2 ^ (spec.exponentBits - 1) : Nat) : Int) - 1 := by
    simp only [Format.exponentBias]; omega
  have hmv := (unpackMantissa b).isLt
  unfold UnpackedFloat.unpack at hu
  simp only at hu
  split at hu
  · split at hu <;> cases hu
  · split at hu
    · split at hu
      · cases hu
      · rename_i hz _
        have h0 : (unpackExponent b).toNat = 0 := by simp [hz]
        injection hu with hs hm he
        subst hm he
        refine ⟨?_, ?_, ?_⟩
        · exact Nat.lt_of_lt_of_le hmv
            (Nat.pow_le_pow_right (by decide) (by simp [Format.mantissaBits]))
        · omega
        · omega
    · injection hu with hs hm he
      rename_i hne
      have hE : (unpackExponent b).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simp [h0]))
      subst hm he
      have hm' : (1#1 ++ unpackMantissa b).toNat =
          2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
        have := Nat.two_pow_add_eq_or_of_lt hmv 1
        simp only [Nat.mul_one] at this
        simp [← this]
      rw [hm']
      refine ⟨?_, ?_, ?_⟩
      · simp only [Format.mantissaBits, Nat.pow_add, Nat.pow_one]; omega
      · omega
      · intro; omega


/-- The truncation of a positive float of exponent at least `spec.minExponent`. -/
theorem roundToInt_positive {spec : Format} {m : Nat} {e : Int} (he : spec.minExponent ≤ e) :
    UnpackedFloat.roundToInt .positive m e =
      ((scaled spec m e / 2 ^ (-spec.minExponent).toNat : Nat) : Int) := by
  rw [roundToInt_eq, shift_div_eq he]; rfl

/-- A positive float of `spec` is below the canonical bound `c` of integral value `N` exactly
when its truncation is below `N`. -/
theorem lt_iff {spec : Format} {b : BitVec spec.numBits} {mc : Nat} {ec : Int} {hc : 0 < mc}
    (hcan : Canonical spec mc ec) {N : Nat}
    (hN : scaled spec mc ec = N * 2 ^ (-spec.minExponent).toNat) {m : Nat} {e : Int} {h : 0 < m}
    (hu : UnpackedFloat.unpack spec b = .finite .positive m e h) :
    (UnpackedFloat.unpack spec b).lt (.finite .positive mc ec hc) = true ↔
      UnpackedFloat.roundToInt .positive m e < N := by
  have hx := canonical_of_unpack hu
  rw [hu, roundToInt_positive hx.le]
  simp only [UnpackedFloat.lt, UnpackedFloat.compare, compare_scaled hx hcan, beq_iff_eq,
    Option.some.injEq, Nat.compare_eq_lt, hN, Int.ofNat_lt]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).symm

/-- When `0 ≤ x` fails, the `toNat` of the truncation `toInt 0 U` of `x` is `0` (`toInt` reads
`-∞` as `0` and does not clamp finite values: a negative truncation has `toNat` `0`). -/
theorem toInt_of_le_false {spec : Format} {b : BitVec spec.numBits} {U : Int}
    (h : (UnpackedFloat.zero .positive).le (UnpackedFloat.unpack spec b) = false) :
    ((UnpackedFloat.unpack spec b).toInt 0 U).toNat = 0 := by
  generalize UnpackedFloat.unpack spec b = x at h ⊢
  cases x with
  | infinity s =>
    cases s <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, UnpackedFloat.toInt]
  | notANumber => rfl
  | zero s => simp_all [UnpackedFloat.le, UnpackedFloat.compare]
  | finite s m e hm =>
    cases s
    · simp only [UnpackedFloat.toInt, roundToInt_eq, Sign.apply]
      have := Int.natCast_nonneg ((m <<< e.toNat) / 2 ^ (-e).toNat); omega
    · simp_all [UnpackedFloat.le, UnpackedFloat.compare]

/-- When `0 ≤ x` holds and `x < c` fails, for the bound `c` of integral value `N > U`, the
truncation `toInt 0 U` of `x` (which reads `+∞` as `U`) is at least `U`. -/
theorem le_toInt {spec : Format} {b : BitVec spec.numBits} {mc : Nat} {ec : Int}
    {hc : 0 < mc} (hcan : Canonical spec mc ec) {N : Nat}
    (hN : scaled spec mc ec = N * 2 ^ (-spec.minExponent).toNat) {U : Int} (hU : U < N)
    (h₁ : (UnpackedFloat.zero .positive).le (UnpackedFloat.unpack spec b) = true)
    (h₂ : (UnpackedFloat.unpack spec b).lt (.finite .positive mc ec hc) = false) :
    U ≤ (UnpackedFloat.unpack spec b).toInt 0 U := by
  generalize hx : UnpackedFloat.unpack spec b = x at h₁ h₂ ⊢
  cases x with
  | infinity s =>
    cases s <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, UnpackedFloat.toInt]
  | notANumber => simp_all [UnpackedFloat.le, UnpackedFloat.compare]
  | zero s => simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | finite s m e hm =>
    cases s
    · simp_all [UnpackedFloat.le, UnpackedFloat.compare]
    · have : ¬ UnpackedFloat.roundToInt .positive m e < N := fun hlt => by
        have := (lt_iff (hc := hc) hcan hN hx).mpr hlt
        rw [hx] at this; simp [this] at h₂
      simp only [UnpackedFloat.toInt]
      omega

/-- When `0 ≤ x` and `x < c` hold, for the bound `c` of integral value `N`, the truncation of `x`
is in `[0, N)` and is the result of `floatToIntInRange L H x` for `L ≤ 0` and `N ≤ H + 1`. -/
theorem floatToIntInRange_eq {spec : Format} {b : BitVec spec.numBits} {mc : Nat} {ec : Int}
    {hc : 0 < mc} (hcan : Canonical spec mc ec) {N : Nat}
    (hN : scaled spec mc ec = N * 2 ^ (-spec.minExponent).toNat) {U : Int}
    (h₁ : (UnpackedFloat.zero .positive).le (UnpackedFloat.unpack spec b) = true)
    (h₂ : (UnpackedFloat.unpack spec b).lt (.finite .positive mc ec hc) = true)
    {L H : Int} (hL : L ≤ 0) (hH : N ≤ H + 1) :
    CompCert.V318.Concrete.floatToIntInRange L H (UnpackedFloat.unpack spec b) =
        some ((UnpackedFloat.unpack spec b).toInt 0 U) ∧
      0 ≤ (UnpackedFloat.unpack spec b).toInt 0 U ∧
        (UnpackedFloat.unpack spec b).toInt 0 U < N := by
  have hpos : 0 < N := by
    apply Nat.pos_of_ne_zero; intro h0
    have : 0 < scaled spec mc ec := Nat.mul_pos hc (Nat.two_pow_pos _)
    rw [hN, h0, Nat.zero_mul] at this; exact Nat.lt_irrefl _ this
  generalize hx : UnpackedFloat.unpack spec b = x at h₁ h₂ ⊢
  cases x with
  | infinity s => cases s <;> simp_all [UnpackedFloat.le, UnpackedFloat.lt, UnpackedFloat.compare]
  | notANumber => simp_all [UnpackedFloat.le, UnpackedFloat.compare]
  | zero s =>
    simp only [CompCert.V318.Concrete.floatToIntInRange, UnpackedFloat.toInt]
    refine ⟨?_, by omega, by omega⟩
    split
    · rfl
    · rename_i hc; exact absurd ⟨hL, by omega⟩ hc
  | finite s m e hm =>
    cases s
    · simp_all [UnpackedFloat.le, UnpackedFloat.compare]
    · have hlt := (lt_iff (hc := hc) hcan hN hx).mp (by rw [hx]; exact h₂)
      have h0 : 0 ≤ UnpackedFloat.roundToInt .positive m e := by
        rw [roundToInt_eq]; exact Int.natCast_nonneg _
      simp only [CompCert.V318.Concrete.floatToIntInRange, UnpackedFloat.toInt]
      refine ⟨?_, h0, hlt⟩
      split
      · rfl
      · rename_i hc; exact absurd ⟨by omega, by omega⟩ hc

/-- The truncation of a negative float is the negation of the truncation of its magnitude. -/
theorem roundToInt_negative (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt .negative m e = -UnpackedFloat.roundToInt .positive m e := by
  rw [roundToInt_eq, roundToInt_eq]; rfl

/-- An unpacked float equals itself exactly when it is not a NaN. -/
theorem beq_self_iff (x : UnpackedFloat) : x.beq x = true ↔ x ≠ .notANumber := by
  cases x with
  | notANumber => simp [UnpackedFloat.beq, UnpackedFloat.compare]
  | infinity s => cases s <;> simp [UnpackedFloat.beq, UnpackedFloat.compare] <;> rfl
  | zero s => cases s <;> simp [UnpackedFloat.beq, UnpackedFloat.compare]
  | finite s m e h =>
    cases s <;> simp [UnpackedFloat.beq, UnpackedFloat.compare, Ordering.then]

/-- The negation of the canonical bound `c` of integral value `N` is below a negative float of
`spec` exactly when the truncation of its magnitude is below `N`. -/
theorem lt_neg_iff {spec : Format} {b : BitVec spec.numBits} {mc : Nat} {ec : Int} {hc : 0 < mc}
    (hcan : Canonical spec mc ec) {N : Nat}
    (hN : scaled spec mc ec = N * 2 ^ (-spec.minExponent).toNat) {m : Nat} {e : Int} {h : 0 < m}
    (hu : UnpackedFloat.unpack spec b = .finite .negative m e h) :
    (UnpackedFloat.finite .negative mc ec hc).lt (UnpackedFloat.unpack spec b) = true ↔
      UnpackedFloat.roundToInt .positive m e < N := by
  have hx := canonical_of_unpack hu
  rw [hu, roundToInt_positive hx.le]
  simp only [UnpackedFloat.lt, UnpackedFloat.compare, compare_scaled hcan hx, beq_iff_eq,
    Option.some.injEq, Ordering.swap_eq_lt, Nat.compare_eq_gt, hN, Int.ofNat_lt]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).symm

/-- The integral value of a canonical bound is positive. -/
theorem pos_of_scaled {spec : Format} {mc : Nat} {ec : Int} (hc : 0 < mc) {N : Nat}
    (hN : scaled spec mc ec = N * 2 ^ (-spec.minExponent).toNat) : 0 < N := by
  apply Nat.pos_of_ne_zero; intro h0
  have : 0 < scaled spec mc ec := Nat.mul_pos hc (Nat.two_pow_pos _)
  rw [hN, h0, Nat.zero_mul] at this; exact Nat.lt_irrefl _ this

/-- When `x` is not a NaN and `-c < x` fails, for the bound `c` of integral value `Nl`, the
truncation `toInt L U` of `x` (which reads `-∞` as `L`) is at most `L`, for `-Nl ≤ L`. -/
theorem toInt_le {spec : Format} {b : BitVec spec.numBits} {mc : Nat} {ec : Int} {hc : 0 < mc}
    (hcan : Canonical spec mc ec) {N : Nat}
    (hN : scaled spec mc ec = N * 2 ^ (-spec.minExponent).toNat) {L U : Int} (hL : -(N : Int) ≤ L)
    (h₀ : (UnpackedFloat.unpack spec b).beq (UnpackedFloat.unpack spec b) = true)
    (h₁ : (UnpackedFloat.finite .negative mc ec hc).lt (UnpackedFloat.unpack spec b) = false) :
    (UnpackedFloat.unpack spec b).toInt L U ≤ L := by
  generalize hx : UnpackedFloat.unpack spec b = x at h₀ h₁ ⊢
  cases x with
  | infinity s =>
    cases s <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.toInt]
  | notANumber => simp_all [UnpackedFloat.beq, UnpackedFloat.compare]
  | zero s => simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | finite s m e hm =>
    cases s
    · have : ¬ UnpackedFloat.roundToInt .positive m e < N := fun hlt => by
        have := (lt_neg_iff (hc := hc) hcan hN hx).mpr hlt
        rw [hx] at this; simp [this] at h₁
      simp only [UnpackedFloat.toInt, roundToInt_negative]
      omega
    · simp_all [UnpackedFloat.lt, UnpackedFloat.compare]

/-- When `-c < x` holds and `x < d` fails, for the bound `d` of integral value `Nh ≥ U`, the
truncation `toInt L U` of `x` (which reads `+∞` as `U`) is at least `U`. -/
theorem le_toInt_signed {spec : Format} {b : BitVec spec.numBits} {ml mh : Nat} {el eh : Int}
    {hl : 0 < ml} {hh : 0 < mh} (hcan : Canonical spec mh eh) {N : Nat}
    (hN : scaled spec mh eh = N * 2 ^ (-spec.minExponent).toNat) {L U : Int} (hU : U ≤ N)
    (h₁ : (UnpackedFloat.finite .negative ml el hl).lt (UnpackedFloat.unpack spec b) = true)
    (h₂ : (UnpackedFloat.unpack spec b).lt (.finite .positive mh eh hh) = false) :
    U ≤ (UnpackedFloat.unpack spec b).toInt L U := by
  generalize hx : UnpackedFloat.unpack spec b = x at h₁ h₂ ⊢
  cases x with
  | infinity s =>
    cases s <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.toInt]
  | notANumber => simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | zero s => simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | finite s m e hm =>
    cases s
    · simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    · have : ¬ UnpackedFloat.roundToInt .positive m e < N := fun hlt => by
        have := (lt_iff (hc := hh) hcan hN hx).mpr hlt
        rw [hx] at this; simp [this] at h₂
      simp only [UnpackedFloat.toInt]
      omega

/-- When `-c < x` and `x < d` hold, for the bounds `c` and `d` of integral values `Nl` and `Nh`,
the truncation of `x` is in `(-Nl, Nh)` and is the result of `floatToIntInRange Lr Hr x` for
`Lr ≤ 1 - Nl` and `Nh ≤ Hr + 1`. -/
theorem floatToIntInRange_signed {spec : Format} {b : BitVec spec.numBits} {ml mh : Nat}
    {el eh : Int} {hl : 0 < ml} {hh : 0 < mh} (hlcan : Canonical spec ml el) {Nl : Nat}
    (hNl : scaled spec ml el = Nl * 2 ^ (-spec.minExponent).toNat) (hhcan : Canonical spec mh eh)
    {Nh : Nat} (hNh : scaled spec mh eh = Nh * 2 ^ (-spec.minExponent).toNat) {L U : Int}
    (h₁ : (UnpackedFloat.finite .negative ml el hl).lt (UnpackedFloat.unpack spec b) = true)
    (h₂ : (UnpackedFloat.unpack spec b).lt (.finite .positive mh eh hh) = true)
    {Lr Hr : Int} (hL : Lr ≤ 1 - Nl) (hH : Nh ≤ Hr + 1) :
    CompCert.V318.Concrete.floatToIntInRange Lr Hr (UnpackedFloat.unpack spec b) =
        some ((UnpackedFloat.unpack spec b).toInt L U) ∧
      1 - (Nl : Int) ≤ (UnpackedFloat.unpack spec b).toInt L U ∧
        (UnpackedFloat.unpack spec b).toInt L U < Nh := by
  have hpl := pos_of_scaled hl hNl
  have hph := pos_of_scaled hh hNh
  generalize hx : UnpackedFloat.unpack spec b = x at h₁ h₂ ⊢
  cases x with
  | infinity s => cases s <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | notANumber => simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | zero s =>
    simp only [CompCert.V318.Concrete.floatToIntInRange, UnpackedFloat.toInt]
    refine ⟨?_, by omega, by omega⟩
    split
    · rfl
    · rename_i hc; exact absurd ⟨by omega, by omega⟩ hc
  | finite s m e hm =>
    cases s
    · have hlt := (lt_neg_iff (hc := hl) hlcan hNl hx).mp (by rw [hx]; exact h₁)
      have h0 : 0 ≤ UnpackedFloat.roundToInt .positive m e := by
        rw [roundToInt_eq]; exact Int.natCast_nonneg _
      simp only [CompCert.V318.Concrete.floatToIntInRange, UnpackedFloat.toInt,
        roundToInt_negative]
      refine ⟨?_, by omega, by omega⟩
      split
      · rfl
      · rename_i hc; exact absurd ⟨by omega, by omega⟩ hc
    · have hlt := (lt_iff (hc := hh) hhcan hNh hx).mp (by rw [hx]; exact h₂)
      have h0 : 0 ≤ UnpackedFloat.roundToInt .positive m e := by
        rw [roundToInt_eq]; exact Int.natCast_nonneg _
      simp only [CompCert.V318.Concrete.floatToIntInRange, UnpackedFloat.toInt]
      refine ⟨?_, by omega, hlt⟩
      split
      · rfl
      · rename_i hc; exact absurd ⟨by omega, by omega⟩ hc

/-- The scaled value of `2 ^ i * 2 ^ e` is `2 ^ j * 2 ^ -spec.minExponent` when
`i + (e - spec.minExponent) = j - spec.minExponent`. -/
theorem scaled_two_pow {spec : Format} {i j : Nat} {e : Int}
    (h : i + (e - spec.minExponent).toNat = j + (-spec.minExponent).toNat) :
    scaled spec (2 ^ i) e = 2 ^ j * 2 ^ (-spec.minExponent).toNat := by
  rw [scaled, ← Nat.pow_add, ← Nat.pow_add, h]

end CertiLean.Tactic.Header.FloatOrder
