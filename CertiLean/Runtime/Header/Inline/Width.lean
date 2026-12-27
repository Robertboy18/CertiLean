/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Cop
public import CertiLean.Runtime.Header.Inline.UInt

/-!
# The unsigned widths of `lean.h`

`UIntWidth` is an unsigned width of `lean.h` once: the Lean word (`Carrier`, `toBitVec`,
`ofBitVec`, with the laws that they are inverse), its number of bits, the C types of `uintN_t`
(`UIntHeaderClight.Width`) and the value of a Lean word in the concrete model with its law
`canonical` (the value is canonical for `uintN_t`). The instances are `UIntWidth.uint8`, …,
`UIntWidth.uint64`; `toNat`, `ofNat` (`toNat_lt`, `toNat_ofNat`, `toNat_inj`), `toUInt32` and the
operations `add`, …, `shiftRight` are those of the Lean words, definitionally (`UIntWidth.uint8.add`
is `UInt8.add`).

The lemmas of the widths promoted to `int` (`bits < 32`: `uint8_t`, `uint16_t`) relate the `int`
arithmetic of the concrete model on the zero-extended values (`Concrete.Word32`,
`Concrete.FixedWidth`) to the Lean operations (`add_toUInt32`, …, `signedShiftRight_toUInt32`), and
those of every width relate the bit vectors to the comparisons (`ult_toBitVec`, `ule_toBitVec`).
They are proved once, over the width; the `header_simp` lemmas of `Simulation.Rows.Word` are their
instances.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- An unsigned width of `lean.h`: the Lean word, its number of bits, the C types of `uintN_t`
and the value of a Lean word in the concrete model, with their laws. -/
structure UIntWidth where
  /-- The Lean type: `UInt8`, `UInt16`, `UInt32`, `UInt64`. -/
  Carrier : Type
  /-- The number of bits `N` of `uintN_t`. -/
  bits : Nat
  /-- A width has bits. -/
  bits_pos : 0 < bits
  /-- The C types of `uintN_t` (`UIntHeaderClight.Width`). -/
  clight : UIntHeaderClight.Width
  /-- The bit vector of a Lean word. -/
  toBitVec : Carrier → BitVec bits
  /-- The Lean word of a bit vector. -/
  ofBitVec : BitVec bits → Carrier
  /-- `ofBitVec` is a right inverse of `toBitVec`. -/
  toBitVec_ofBitVec : ∀ x, toBitVec (ofBitVec x) = x
  /-- `ofBitVec` is a left inverse of `toBitVec`. -/
  ofBitVec_toBitVec : ∀ a, ofBitVec (toBitVec a) = a
  /-- The value of a Lean word in the concrete model. -/
  value : Carrier → Concrete.Value
  /-- The value of a Lean word is canonical for `uintN_t` (`CastedValue`). -/
  canonical : ∀ a, Scalar.CanonicalFor clight.type (value a)

namespace UIntWidth

variable (w : UIntWidth)

/-- The natural number of a Lean word. -/
def toNat (a : w.Carrier) : Nat := (w.toBitVec a).toNat
/-- The Lean word of a natural number, modulo `2 ^ bits`. -/
def ofNat (n : Nat) : w.Carrier := w.ofBitVec (BitVec.ofNat w.bits n)
/-- A Lean word is below `2 ^ bits`. -/
theorem toNat_lt (a : w.Carrier) : w.toNat a < 2 ^ w.bits := (w.toBitVec a).isLt
/-- The `toNat` of `ofNat n` is `n` modulo `2 ^ bits`. -/
theorem toNat_ofNat (n : Nat) : w.toNat (w.ofNat n) = n % 2 ^ w.bits := by
  simp [toNat, ofNat, w.toBitVec_ofBitVec]
/-- Lean words are equal exactly when their natural numbers are. -/
theorem toNat_inj {a b : w.Carrier} : w.toNat a = w.toNat b ↔ a = b := by
  constructor
  · intro h
    rw [← w.ofBitVec_toBitVec a, ← w.ofBitVec_toBitVec b, BitVec.eq_of_toNat_eq h]
  · intro h; subst h; rfl

/-- The zero-extension of a Lean word to 32 bits (`UInt8.toUInt32`, `UInt16.toUInt32`). -/
def toUInt32 (a : w.Carrier) : UInt32 := ⟨(w.toBitVec a).setWidth 32⟩
/-- `UInt8.add`, …: the sum modulo `2 ^ bits`. -/
def add (a b : w.Carrier) : w.Carrier := w.ofBitVec (w.toBitVec a + w.toBitVec b)
/-- `UInt8.sub`, …: the difference modulo `2 ^ bits`. -/
def sub (a b : w.Carrier) : w.Carrier := w.ofBitVec (w.toBitVec a - w.toBitVec b)
/-- `UInt8.mul`, …: the product modulo `2 ^ bits`. -/
def mul (a b : w.Carrier) : w.Carrier := w.ofBitVec (w.toBitVec a * w.toBitVec b)
/-- `UInt8.mod`, …: the unsigned remainder. -/
def mod (a b : w.Carrier) : w.Carrier := w.ofBitVec (BitVec.umod (w.toBitVec a) (w.toBitVec b))
/-- `UInt8.land`, …: the bitwise and. -/
def land (a b : w.Carrier) : w.Carrier := w.ofBitVec (w.toBitVec a &&& w.toBitVec b)
/-- `UInt8.lor`, …: the bitwise or. -/
def lor (a b : w.Carrier) : w.Carrier := w.ofBitVec (w.toBitVec a ||| w.toBitVec b)
/-- `UInt8.xor`, …: the bitwise exclusive or. -/
def xor (a b : w.Carrier) : w.Carrier := w.ofBitVec (w.toBitVec a ^^^ w.toBitVec b)
/-- `UInt8.complement`, …: the bitwise complement. -/
def complement (a : w.Carrier) : w.Carrier := w.ofBitVec (~~~w.toBitVec a)
/-- `UInt8.neg`, …: the negation modulo `2 ^ bits`. -/
def neg (a : w.Carrier) : w.Carrier := w.ofBitVec (-w.toBitVec a)
/-- `UInt8.shiftLeft`, …: the shift left by the amount modulo `bits`. -/
def shiftLeft (a b : w.Carrier) : w.Carrier :=
  w.ofBitVec (w.toBitVec a <<< w.toBitVec (w.mod b (w.ofNat w.bits)))
/-- `UInt8.shiftRight`, …: the logical shift right by the amount modulo `bits`. -/
def shiftRight (a b : w.Carrier) : w.Carrier :=
  w.ofBitVec (w.toBitVec a >>> w.toBitVec (w.mod b (w.ofNat w.bits)))

/-- `UInt8`, `uint8_t`: promoted to `int`, its value the zero-extended `int`. -/
def uint8 : UIntWidth where
  Carrier := UInt8
  bits := 8
  bits_pos := by decide
  clight := .uint8
  toBitVec := UInt8.toBitVec
  ofBitVec := UInt8.ofBitVec
  toBitVec_ofBitVec _ := rfl
  ofBitVec_toBitVec _ := rfl
  value a := .int a.toUInt32
  canonical a := by
    show Word32.cast .i8 .unsigned a.toUInt32 = a.toUInt32
    apply UInt32.toNat_inj.mp
    simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]

/-- `UInt16`, `uint16_t`: promoted to `int`, its value the zero-extended `int`. -/
def uint16 : UIntWidth where
  Carrier := UInt16
  bits := 16
  bits_pos := by decide
  clight := .uint16
  toBitVec := UInt16.toBitVec
  ofBitVec := UInt16.ofBitVec
  toBitVec_ofBitVec _ := rfl
  ofBitVec_toBitVec _ := rfl
  value a := .int a.toUInt32
  canonical a := by
    show Word32.cast .i16 .unsigned a.toUInt32 = a.toUInt32
    apply UInt32.toNat_inj.mp
    simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]

/-- `UInt32`, `uint32_t`: `unsigned int`, its value the `int` itself. -/
def uint32 : UIntWidth where
  Carrier := UInt32
  bits := 32
  bits_pos := by decide
  clight := .uint32
  toBitVec := UInt32.toBitVec
  ofBitVec := UInt32.ofBitVec
  toBitVec_ofBitVec _ := rfl
  ofBitVec_toBitVec _ := rfl
  value a := .int a
  canonical _ := rfl

/-- `UInt64`, `uint64_t`: `unsigned long`, its value the `long` itself. -/
def uint64 : UIntWidth where
  Carrier := UInt64
  bits := 64
  bits_pos := by decide
  clight := .uint64
  toBitVec := UInt64.toBitVec
  ofBitVec := UInt64.ofBitVec
  toBitVec_ofBitVec _ := rfl
  ofBitVec_toBitVec _ := rfl
  value a := .long a
  canonical _ := trivial

/-! ## The widths promoted to `int`

These lemmas keep `2 ^ 32` a power of two: they use the generic lemmas of `Nat` and `BitVec`, and
`two_pow_32_eq` where a statement has the literal `4294967296`. No proof here computes a power of
two or decides a comparison at a 32-bit literal. -/

/-- `2 ^ 32` is the literal `4294967296`, the only fact about a 32-bit literal that the lemmas of
the widths promoted to `int` use. -/
theorem two_pow_32_eq : (2 : Nat) ^ 32 = 4294967296 := rfl

/-- A width promoted to `int` has `2 ^ bits ≤ 2 ^ 31`. -/
theorem two_pow_bits_le (promoted : w.bits < 32) : 2 ^ w.bits ≤ 2 ^ 31 :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- A width promoted to `int` has `2 ^ bits < 2 ^ 32`. -/
theorem two_pow_bits_lt (promoted : w.bits < 32) : 2 ^ w.bits < 2 ^ 32 :=
  Nat.pow_lt_pow_right Nat.one_lt_two promoted

/-- A width promoted to `int` has `2 ^ bits ∣ 2 ^ 32`. -/
theorem two_pow_bits_dvd (promoted : w.bits < 32) : 2 ^ w.bits ∣ 2 ^ 32 :=
  Nat.pow_dvd_pow 2 (by omega)

/-- A width promoted to `int` has `2 ^ bits ≤ 4294967296`. -/
theorem two_pow_bits_le_literal (promoted : w.bits < 32) : 2 ^ w.bits ≤ 4294967296 :=
  Nat.le_trans (Nat.le_of_lt (w.two_pow_bits_lt promoted)) (Nat.le_of_eq two_pow_32_eq)

/-- The natural number of a word promoted to `int` is below `2 ^ 32`. -/
theorem toNat_lt_two_pow_32 (promoted : w.bits < 32) (a : w.Carrier) :
    (w.toBitVec a).toNat < 2 ^ 32 :=
  Nat.lt_trans (w.toBitVec a).isLt (w.two_pow_bits_lt promoted)

/-- A 32-bit word below `2 ^ 31` is a nonnegative `int`. -/
theorem msb_eq_false_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 31) : x.msb = false :=
  BitVec.msb_eq_false_iff_two_mul_lt.mpr (by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right h Nat.two_pos)

/-- The zero-extension to 32 bits keeps the natural number. -/
theorem toNat_toUInt32 (promoted : w.bits < 32) (a : w.Carrier) :
    (w.toUInt32 a).toNat = w.toNat a :=
  (BitVec.toNat_setWidth 32 (w.toBitVec a)).trans (Nat.mod_eq_of_lt (w.toNat_lt_two_pow_32 promoted a))

/-- The `UInt32` of `2 ^ bits` is `2 ^ bits`. -/
theorem toNat_ofNat_two_pow (promoted : w.bits < 32) : (UInt32.ofNat (2 ^ w.bits)).toNat = 2 ^ w.bits :=
  (BitVec.toNat_ofNat (2 ^ w.bits) 32).trans (Nat.mod_eq_of_lt (w.two_pow_bits_lt promoted))

/-- Reducing modulo `2 ^ 32` and then `2 ^ bits` is reducing modulo `2 ^ bits`. -/
theorem mod_two_pow_32_mod (promoted : w.bits < 32) (n : Nat) : n % 4294967296 % 2 ^ w.bits = n % 2 ^ w.bits := by
  rw [← two_pow_32_eq]
  exact Nat.mod_mod_of_dvd n (w.two_pow_bits_dvd promoted)

/-- A word promoted to `int` is below `2 ^ 32`. -/
theorem toNat_mod_two_pow_32 (promoted : w.bits < 32) (a : w.Carrier) :
    (w.toBitVec a).toNat % 4294967296 = (w.toBitVec a).toNat := by
  rw [← two_pow_32_eq]
  exact Nat.mod_eq_of_lt (w.toNat_lt_two_pow_32 promoted a)

/-- `2 ^ 32 - 2 ^ bits` is a multiple of `2 ^ bits`. -/
theorem two_pow_32_sub_add_mod (promoted : w.bits < 32) (r : Nat) :
    (4294967296 - 2 ^ w.bits + r) % 2 ^ w.bits = r % 2 ^ w.bits := by
  rw [← two_pow_32_eq]
  obtain ⟨c, hc⟩ := Nat.dvd_sub (w.two_pow_bits_dvd promoted) (Nat.dvd_refl (2 ^ w.bits))
  rw [hc, Nat.mul_add_mod]

/-- The zero-extension of a word promoted to `int` is a nonnegative `int`. -/
theorem msb_setWidth (promoted : w.bits < 32) (a : w.Carrier) :
    (BitVec.setWidth 32 (w.toBitVec a)).msb = false :=
  msb_eq_false_of_lt (by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (w.toNat_lt_two_pow_32 promoted a)]
    exact Nat.lt_of_lt_of_le (w.toBitVec a).isLt (w.two_pow_bits_le promoted))

/-- The zero-extension of a word promoted to `int` is injective. -/
theorem setWidth_inj (promoted : w.bits < 32) (a b : w.Carrier) :
    BitVec.setWidth 32 (w.toBitVec a) = BitVec.setWidth 32 (w.toBitVec b) ↔ a = b := by
  constructor
  · intro h; apply (w.toNat_inj).mp
    rw [← w.toNat_toUInt32 promoted a, ← w.toNat_toUInt32 promoted b]
    exact congrArg BitVec.toNat h
  · intro h; subst h; rfl

/-- The zero-extension of a word promoted to `int` is zero exactly when the word is. -/
theorem setWidth_eq_zero_iff (promoted : w.bits < 32) (b : w.Carrier) :
    BitVec.setWidth 32 (w.toBitVec b) = 0#32 ↔ b = w.ofBitVec 0#w.bits := by
  have e : BitVec.setWidth 32 (w.toBitVec (w.ofBitVec 0#w.bits)) = 0#32 := by
    rw [w.toBitVec_ofBitVec, BitVec.setWidth_zero]
  rw [← e]; exact w.setWidth_inj promoted _ _

/-- The `int` sum of two promoted words, reduced modulo `2 ^ bits`, is the Lean sum. -/
theorem add_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.add (w.toUInt32 a) (w.toUInt32 b) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.add a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (BitVec.setWidth 32 (w.toBitVec a) + BitVec.setWidth 32 (w.toBitVec b)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (w.toBitVec a + w.toBitVec b))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    w.toNat_mod_two_pow_32 promoted, w.mod_two_pow_32_mod promoted]

/-- The `int` difference of two promoted words, reduced modulo `2 ^ bits`, is the Lean
difference. -/
theorem sub_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.sub (w.toUInt32 a) (w.toUInt32 b) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.sub a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (BitVec.setWidth 32 (w.toBitVec a) - BitVec.setWidth 32 (w.toBitVec b)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (w.toBitVec a - w.toBitVec b))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    w.toNat_mod_two_pow_32 promoted, w.mod_two_pow_32_mod promoted,
    ← Nat.sub_add_sub_cancel (w.two_pow_bits_le_literal promoted) (Nat.le_of_lt (w.toBitVec b).isLt),
    Nat.add_assoc, w.two_pow_32_sub_add_mod promoted]

/-- The product of two promoted words, reduced modulo `2 ^ bits`, is the Lean product. -/
theorem mul_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    w.toUInt32 a * w.toUInt32 b % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.mul a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (BitVec.setWidth 32 (w.toBitVec a) * BitVec.setWidth 32 (w.toBitVec b)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (w.toBitVec a * w.toBitVec b))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    w.toNat_mod_two_pow_32 promoted, w.mod_two_pow_32_mod promoted]

/-- The `int` bitwise and of two promoted words is the Lean bitwise and. -/
theorem land_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.bitAnd (w.toUInt32 a) (w.toUInt32 b) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.land a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (BitVec.setWidth 32 (w.toBitVec a) &&& BitVec.setWidth 32 (w.toBitVec b)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (w.toBitVec a &&& w.toBitVec b))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    w.toNat_mod_two_pow_32 promoted]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (w.toBitVec b).isLt)

/-- The `int` bitwise or of two promoted words is the Lean bitwise or. -/
theorem lor_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.bitOr (w.toUInt32 a) (w.toUInt32 b) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.lor a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (BitVec.setWidth 32 (w.toBitVec a) ||| BitVec.setWidth 32 (w.toBitVec b)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (w.toBitVec a ||| w.toBitVec b))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    w.toNat_mod_two_pow_32 promoted]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (w.toBitVec a).isLt (w.toBitVec b).isLt)

/-- The `int` exclusive or of two promoted words is the Lean exclusive or. -/
theorem xor_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.bitXor (w.toUInt32 a) (w.toUInt32 b) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.xor a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (BitVec.setWidth 32 (w.toBitVec a) ^^^ BitVec.setWidth 32 (w.toBitVec b)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (w.toBitVec a ^^^ w.toBitVec b))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    w.toNat_mod_two_pow_32 promoted]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (w.toBitVec a).isLt (w.toBitVec b).isLt)

/-- The zero-extensions of two promoted words have the order of the words. -/
theorem toNat_setWidth_lt_iff (promoted : w.bits < 32) (a b : w.Carrier) :
    (BitVec.setWidth 32 (w.toBitVec a)).toNat < (BitVec.setWidth 32 (w.toBitVec b)).toNat ↔
      w.toBitVec a < w.toBitVec b := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (w.toNat_lt_two_pow_32 promoted a),
    Nat.mod_eq_of_lt (w.toNat_lt_two_pow_32 promoted b)]
  exact BitVec.lt_def.symm

/-- The signed `int` `<` of two promoted words is the unsigned `<`. -/
theorem signedLess_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.signedLess (w.toUInt32 a) (w.toUInt32 b) = decide (w.toBitVec a < w.toBitVec b) := by
  show (BitVec.setWidth 32 (w.toBitVec a)).slt (BitVec.setWidth 32 (w.toBitVec b)) = _
  rw [BitVec.slt_eq_ult_of_msb_eq ((w.msb_setWidth promoted a).trans (w.msb_setWidth promoted b).symm),
    BitVec.ult_eq_decide]
  exact decide_eq_decide.mpr (w.toNat_setWidth_lt_iff promoted a b)

/-- The signed `int` `≤` of two promoted words is the unsigned `≤`. -/
theorem signedLessEqual_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    FixedWord.signedLessEqual (w.toUInt32 a) (w.toUInt32 b) = decide (w.toBitVec a ≤ w.toBitVec b) := by
  show (BitVec.setWidth 32 (w.toBitVec a)).sle (BitVec.setWidth 32 (w.toBitVec b)) = _
  rw [BitVec.sle_eq_not_slt,
    BitVec.slt_eq_ult_of_msb_eq ((w.msb_setWidth promoted b).trans (w.msb_setWidth promoted a).symm),
    BitVec.ult_eq_decide, ← decide_not]
  exact decide_eq_decide.mpr ((not_congr (w.toNat_setWidth_lt_iff promoted b a)).trans BitVec.not_lt)

/-- A promoted word is not the least `int`. -/
theorem setWidth_ne_minSigned (promoted : w.bits < 32) (a : w.Carrier) :
    ¬BitVec.setWidth 32 (w.toBitVec a) = FixedWidth.repr 32 (FixedWidth.minSigned 32) := by
  have least : FixedWidth.repr 32 (FixedWidth.minSigned 32) = BitVec.intMin 32 := by
    show BitVec.ofInt 32 (-((2 : Nat) : Int) ^ (32 - 1)) = _
    have self : BitVec.ofNat 32 (2 ^ (32 - 1)) = BitVec.intMin 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_intMin]
    rw [BitVec.ofInt_neg, ← Int.natCast_pow, BitVec.ofInt_natCast, self, BitVec.neg_intMin]
  intro e
  have msb := w.msb_setWidth promoted a
  rw [e, least, BitVec.msb_intMin] at msb
  exact absurd msb (by decide)

/-- The `int` zero is `0#32`. -/
theorem zero_eq_ofNat : FixedWidth.zero 32 = 0#32 := BitVec.ofInt_ofNat 32 0

/-- A nonzero promoted word is a nonzero `int`. -/
theorem setWidth_ne_zero (promoted : w.bits < 32) (b : w.Carrier) (h : b ≠ w.ofBitVec 0#w.bits) :
    ¬BitVec.setWidth 32 (w.toBitVec b) = FixedWidth.zero 32 := by
  intro e; apply h; apply (w.setWidth_eq_zero_iff promoted b).mp; rw [e, zero_eq_ofNat]

/-- The signed `int` division of two promoted words is their unsigned division. -/
theorem signedDiv?_setWidth (promoted : w.bits < 32) (a b : w.Carrier) (h : b ≠ w.ofBitVec 0#w.bits) :
    FixedWidth.signedDiv? (BitVec.setWidth 32 (w.toBitVec a)) (BitVec.setWidth 32 (w.toBitVec b)) =
      some (w.toUInt32 a / w.toUInt32 b).toBitVec := by
  simp only [FixedWidth.signedDiv?, w.setWidth_ne_zero promoted b h, w.setWidth_ne_minSigned promoted,
    false_and, ↓reduceIte, FixedWidth.signedDiv, BitVec.sdiv, w.msb_setWidth promoted]
  rw [UInt32.toBitVec_div]; rfl

/-- The signed `int` remainder of two promoted words is their unsigned remainder. -/
theorem signedRem?_setWidth (promoted : w.bits < 32) (a b : w.Carrier) (h : b ≠ w.ofBitVec 0#w.bits) :
    FixedWidth.signedRem? (BitVec.setWidth 32 (w.toBitVec a)) (BitVec.setWidth 32 (w.toBitVec b)) =
      some (w.toUInt32 a % w.toUInt32 b).toBitVec := by
  simp only [FixedWidth.signedRem?, w.setWidth_ne_zero promoted b h, w.setWidth_ne_minSigned promoted,
    false_and, ↓reduceIte, FixedWidth.signedRem, BitVec.srem, w.msb_setWidth promoted]
  rw [UInt32.toBitVec_mod]; rfl

/-- The signed `int` remainder `b % bits` of a promoted word is its unsigned remainder. -/
theorem signedRem?_bits (promoted : w.bits < 32) (b : w.Carrier) :
    FixedWidth.signedRem? (BitVec.setWidth 32 (w.toBitVec b)) (BitVec.ofNat 32 w.bits) =
      some (w.toUInt32 b % UInt32.ofNat w.bits).toBitVec := by
  have small : (BitVec.ofNat 32 w.bits).toNat = w.bits :=
    (BitVec.toNat_ofNat w.bits 32).trans
      (Nat.mod_eq_of_lt (Nat.lt_trans Nat.lt_two_pow_self (w.two_pow_bits_lt promoted)))
  have h1 : ¬(BitVec.ofNat 32 w.bits : BitVec 32) = FixedWidth.zero 32 := by
    intro e
    have zero := congrArg BitVec.toNat e
    rw [small, zero_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at zero
    exact Nat.pos_iff_ne_zero.mp w.bits_pos zero
  have h2 : (BitVec.ofNat 32 w.bits : BitVec 32).msb = false :=
    msb_eq_false_of_lt (by
      rw [small]; exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (w.two_pow_bits_le promoted))
  simp only [FixedWidth.signedRem?, h1, w.setWidth_ne_minSigned promoted, false_and, ↓reduceIte,
    FixedWidth.signedRem, BitVec.srem, w.msb_setWidth promoted, h2]
  rw [UInt32.toBitVec_mod]; rfl

/-- The quotient of two promoted words is below `2 ^ bits`. -/
theorem div_toUInt32_mod (promoted : w.bits < 32) (a b : w.Carrier) :
    w.toUInt32 a / w.toUInt32 b % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 a / w.toUInt32 b := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, UInt32.toNat_div, w.toNat_toUInt32 promoted]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (w.toNat_lt a))

/-- The remainder of two promoted words is below `2 ^ bits`. -/
theorem mod_toUInt32_mod (promoted : w.bits < 32) (a b : w.Carrier) :
    w.toUInt32 a % w.toUInt32 b % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 a % w.toUInt32 b := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, UInt32.toNat_mod, w.toNat_toUInt32 promoted]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (w.toNat_lt a))

/-- The `int` complement of a promoted word, reduced modulo `2 ^ bits`, is the Lean
complement. -/
theorem complement_toUInt32 (promoted : w.bits < 32) (a : w.Carrier) :
    FixedWord.bitNot (w.toUInt32 a) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.complement a) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (~~~BitVec.setWidth 32 (w.toBitVec a)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (~~~w.toBitVec a))).toNat
  have hx : 1 + (w.toBitVec a).toNat ≤ 2 ^ w.bits := by
    rw [Nat.add_comm]; exact (w.toBitVec a).isLt
  rw [w.toBitVec_ofBitVec, BitVec.toNat_not, BitVec.toNat_not, BitVec.toNat_setWidth, two_pow_32_eq,
    w.toNat_mod_two_pow_32 promoted, Nat.sub_sub, Nat.sub_sub,
    ← Nat.sub_add_sub_cancel (w.two_pow_bits_le_literal promoted) hx, w.two_pow_32_sub_add_mod promoted]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)))

/-- The `int` negation of a promoted word, reduced modulo `2 ^ bits`, is the Lean negation. -/
theorem neg_toUInt32 (promoted : w.bits < 32) (a : w.Carrier) :
    FixedWord.neg (w.toUInt32 a) % UInt32.ofNat (2 ^ w.bits) = w.toUInt32 (w.neg a) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (-BitVec.setWidth 32 (w.toBitVec a)).toNat % 2 ^ w.bits =
    (w.toBitVec (w.ofBitVec (-w.toBitVec a))).toNat
  rw [w.toBitVec_ofBitVec, BitVec.toNat_neg, BitVec.toNat_neg, BitVec.toNat_setWidth, two_pow_32_eq,
    w.toNat_mod_two_pow_32 promoted, w.mod_two_pow_32_mod promoted,
    ← Nat.sub_add_sub_cancel (w.two_pow_bits_le_literal promoted) (Nat.le_of_lt (w.toBitVec a).isLt),
    w.two_pow_32_sub_add_mod promoted]

/-- A shift amount modulo the bits of a width promoted to `int` is below 32. -/
theorem toNat_mod_lt (promoted : w.bits < 32) (b : w.Carrier) : (w.toBitVec b).toNat % w.bits < 32 :=
  Nat.lt_trans (Nat.mod_lt _ w.bits_pos) promoted

/-- The bit vector of a shift amount modulo `bits` is the natural number modulo `bits`. -/
theorem toNat_mod_ofNat_bits (b : w.Carrier) :
    (w.toBitVec (w.mod b (w.ofNat w.bits))).toNat = (w.toBitVec b).toNat % w.bits := by
  show (w.toBitVec (w.ofBitVec (w.toBitVec b % w.toBitVec (w.ofBitVec (BitVec.ofNat w.bits w.bits))))).toNat = _
  rw [w.toBitVec_ofBitVec, w.toBitVec_ofBitVec, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt Nat.lt_two_pow_self]

/-- `<<` on a promoted word, reduced modulo `2 ^ bits`, is the Lean shift left. -/
theorem shiftLeft_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    w.toUInt32 a <<< UInt32.ofNat ((w.toBitVec b).toNat % w.bits) % UInt32.ofNat (2 ^ w.bits) =
      w.toUInt32 (w.shiftLeft a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  have amount : (UInt32.ofNat ((w.toBitVec b).toNat % w.bits)).toNat = (w.toBitVec b).toNat % w.bits :=
    (BitVec.toNat_ofNat _ 32).trans
      (Nat.mod_eq_of_lt (Nat.lt_trans (w.toNat_mod_lt promoted b) Nat.lt_two_pow_self))
  show _ = (w.toBitVec (w.ofBitVec (w.toBitVec a <<< w.toBitVec (w.mod b (w.ofNat w.bits))))).toNat
  rw [UInt32.toNat_shiftLeft, w.toNat_toUInt32 promoted, amount, Nat.mod_eq_of_lt (w.toNat_mod_lt promoted b),
    Nat.mod_mod_of_dvd _ (w.two_pow_bits_dvd promoted), w.toBitVec_ofBitVec, BitVec.shiftLeft_eq',
    BitVec.toNat_shiftLeft, w.toNat_mod_ofNat_bits]
  rfl

/-- `>>` on a promoted word is CompCert's arithmetic shift, which is the logical shift
of a nonnegative `int`. -/
theorem signedShiftRight_toUInt32 (promoted : w.bits < 32) (a b : w.Carrier) :
    ({ toBitVec := FixedWidth.signedShiftRight (BitVec.setWidth 32 (w.toBitVec a))
        ((w.toBitVec b).toNat % w.bits) } : UInt32) % UInt32.ofNat (2 ^ w.bits) =
      w.toUInt32 (w.shiftRight a b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, w.toNat_ofNat_two_pow promoted, w.toNat_toUInt32 promoted]
  show (FixedWidth.signedShiftRight (BitVec.setWidth 32 (w.toBitVec a)) ((w.toBitVec b).toNat % w.bits)).toNat %
      2 ^ w.bits = (w.toBitVec (w.ofBitVec (w.toBitVec a >>> w.toBitVec (w.mod b (w.ofNat w.bits))))).toNat
  rw [FixedWidth.signedShiftRight, BitVec.sshiftRight_eq_of_msb_false (w.msb_setWidth promoted a),
    w.toBitVec_ofBitVec, BitVec.ushiftRight_eq', w.toNat_mod_ofNat_bits, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, two_pow_32_eq, w.toNat_mod_two_pow_32 promoted,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (w.toBitVec a).isLt)

/-! ## Every width -/

/-- A shift amount modulo `bits` is below `bits`. -/
theorem toNat_mod_bits_lt (b : w.Carrier) : (w.toBitVec b).toNat % w.bits < w.bits :=
  Nat.mod_lt _ w.bits_pos

/-- A word is zero exactly when its bit vector is zero. -/
theorem toBitVec_eq_zero_iff (a : w.Carrier) : w.toBitVec a = 0#w.bits ↔ a = w.ofBitVec 0#w.bits :=
  ⟨fun h => by rw [← w.ofBitVec_toBitVec a, h], fun h => by rw [h, w.toBitVec_ofBitVec]⟩

/-- The unsigned comparison `BitVec.ult` of the bit vectors is `<`. -/
theorem ult_toBitVec (a b : w.Carrier) :
    (w.toBitVec a).ult (w.toBitVec b) = decide (w.toBitVec a < w.toBitVec b) := by
  simp [BitVec.ult, BitVec.lt_def]

/-- The unsigned comparison `BitVec.ule` of the bit vectors is `≤`. -/
theorem ule_toBitVec (a b : w.Carrier) :
    (w.toBitVec a).ule (w.toBitVec b) = decide (w.toBitVec a ≤ w.toBitVec b) := by
  simp [BitVec.ule, BitVec.le_def]

end UIntWidth

end CertiLean.Runtime.Header.Inline
