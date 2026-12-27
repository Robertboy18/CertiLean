/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Basic

/-!
# The words of the concrete model at the unsigned widths of `lean.h`

The members of the simp set `header_simp` (`Simulation.Rows.Simp`) that are specific to the
unsigned widths of `Runtime.Header.Inline.UInt`:

* the transcribed bodies `UIntHeaderClight.add`, …, `UIntHeaderClight.conversion` and the
  widths `UIntHeaderClight.Width.uint8`, …, `UIntHeaderClight.Width.usize`, unfolded;
* for each Lean type `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize`, the lemmas that relate the
  operations of the concrete model (`Concrete.Word32`, `Concrete.Word64`, `Concrete.FixedWidth`) on
  the value of a Lean word to the Lean operation: a `uint8_t` or `uint16_t` value is the
  zero-extended `UInt32`, on which the arithmetic is the signed `int` arithmetic of the promoted
  operands (`UInt8.add_toUInt32`, `UInt8.signedDiv?_setWidth`, …); a `uint32_t` value is the
  `UInt32` itself (`UInt32.cast_i8_unsigned`, `UInt32.toLong_unsigned`, …); a `uint64_t` value is
  the `UInt64` itself (`UInt64.toInt_i8_unsigned`, …); a `size_t` value is its `UInt64`, and the
  `USize` operation is the `UInt64` operation of the `UInt64`s (`USize.toUInt64_div`, …), when
  `System.Platform.numBits = 64` for `add`, `sub`, `mul`, `complement`, `neg`
  (`USize.toUInt64_add`, …) and for `UInt64.toUSize` (`UInt64.toUSize_toUInt64`).

The lemmas that the widths share are instances of the `UIntWidth` lemmas
(`Runtime.Header.Inline.Width`), proved once over the width: the local commands
`promoted_header_simp` (`UInt8`, `UInt16`) and `word_header_simp` (`UInt32`, `UInt64`) state them
at each width on the operations of the Lean type, as `simp` needs; both start with
`div_mod_header_simp`, the `rfl` lemmas `T.div a b = a / b` and `T.mod a b = a % b` of the width.

`Simulation.Rows.Unsigned` proves the unsigned rows once over the width with these lemmas.

The lemmas of `UInt64` and `USize` keep `2 ^ 64` and `2 ^ System.Platform.numBits` powers of two:
they use the generic lemmas of `Nat`, `BitVec` and the Lean words, `UInt64.two_pow_64_eq` where a
statement has the literal `18446744073709551616`, and `USize.one_lt_two_pow_numBits` and
`USize.two_lt_size` for the `size_t` words `1` and `2`. No proof here computes a power of two or
decides a comparison at a 64-bit literal. `UInt8.two_pow_8_eq` and `UInt16.two_pow_16_eq` state
`2 ^ 8 = 256` and `2 ^ 16 = 65536` for `UIntType.toNat_add_one` (`Simulation.Rows.Log2`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open CertiLean.EmitC

attribute [header_simp] UIntHeaderClight.Width.uint8 UIntHeaderClight.Width.uint16
  UIntHeaderClight.Width.uint32 UIntHeaderClight.Width.uint64 UIntHeaderClight.Width.usize
  UIntHeaderClight.binaryFunction UIntHeaderClight.unaryFunction UIntHeaderClight.binaryOperation
  UIntHeaderClight.add UIntHeaderClight.sub UIntHeaderClight.mul UIntHeaderClight.sizeMul
  UIntHeaderClight.conditionalOnZero UIntHeaderClight.div UIntHeaderClight.mod UIntHeaderClight.land
  UIntHeaderClight.lor UIntHeaderClight.xor UIntHeaderClight.shift UIntHeaderClight.shiftLeft
  UIntHeaderClight.shiftRight UIntHeaderClight.complement UIntHeaderClight.neg
  UIntHeaderClight.comparison UIntHeaderClight.decEq UIntHeaderClight.decLt UIntHeaderClight.decLe
  UIntHeaderClight.conversion

attribute [header_simp] UInt32.toBitVec_inj UInt64.toBitVec_inj

-- The shifts of `UInt32` and `UInt64` unfold to the shift by the amount modulo the width.
attribute [header_simp] UInt32.shiftLeft UInt32.shiftRight UInt64.shiftLeft UInt64.shiftRight

end CertiLean.Tactic.Header

set_option hygiene false in
/-- The `header_simp` lemmas `T.div a b = a / b` and `T.mod a b = a % b` (`rfl`) of an unsigned
width `T`, shared by `promoted_header_simp` and `word_header_simp`. -/
local macro "div_mod_header_simp " T:ident : command => `(
/-- The division `div` of the unsigned width is `/` (`rfl`). -/
@[header_simp] theorem div_eq (a b : $T) : a.div b = a / b := rfl
/-- The remainder `mod` of the unsigned width is `%` (`rfl`). -/
@[header_simp] theorem mod_eq (a b : $T) : a.mod b = a % b := rfl)

set_option hygiene false in
/-- The `header_simp` lemmas of a width `T` promoted to `int` (`UInt8`, `UInt16`, of `bits` bits,
below `modulus = 2 ^ bits`): `T.div` and `T.mod` are `/` and `%` (`div_mod_header_simp`), and the
instances at `width` of the `UIntWidth` lemmas, stated on the operations of `T`. -/
local macro "promoted_header_simp " T:ident width:ident bits:num modulus:num : command => `(
div_mod_header_simp $T
/-- The zero-extension of a promoted word to 32 bits is `0#32` exactly when the word is `0`. -/
@[header_simp] theorem setWidth_eq_zero_iff (b : $T) : BitVec.setWidth 32 b.toBitVec = 0#32 ↔ b = 0 :=
  UIntWidth.setWidth_eq_zero_iff $width (by decide) b
/-- The zero-extension of a promoted word to 32 bits is injective. -/
@[header_simp] theorem setWidth_inj (a b : $T) :
    BitVec.setWidth 32 a.toBitVec = BitVec.setWidth 32 b.toBitVec ↔ a = b :=
  UIntWidth.setWidth_inj $width (by decide) a b
/-- The `int` sum (`FixedWord.add`) of the zero-extended operands, reduced modulo `2 ^ bits`, is the
zero-extension of the Lean sum. -/
@[header_simp] theorem add_toUInt32 (a b : $T) :
    FixedWord.add a.toUInt32 b.toUInt32 % $modulus = (a.add b).toUInt32 :=
  UIntWidth.add_toUInt32 $width (by decide) a b
/-- The `int` difference (`FixedWord.sub`) of the zero-extended operands, reduced modulo `2 ^ bits`,
is the zero-extension of the Lean difference. -/
@[header_simp] theorem sub_toUInt32 (a b : $T) :
    FixedWord.sub a.toUInt32 b.toUInt32 % $modulus = (a.sub b).toUInt32 :=
  UIntWidth.sub_toUInt32 $width (by decide) a b
/-- The `UInt32` product of the zero-extended operands, reduced modulo `2 ^ bits`, is the
zero-extension of the Lean product. -/
@[header_simp] theorem mul_toUInt32 (a b : $T) : a.toUInt32 * b.toUInt32 % $modulus = (a.mul b).toUInt32 :=
  UIntWidth.mul_toUInt32 $width (by decide) a b
/-- The `int` bitwise and (`FixedWord.bitAnd`) of the zero-extended operands, reduced modulo
`2 ^ bits`, is the zero-extension of the Lean bitwise and. -/
@[header_simp] theorem land_toUInt32 (a b : $T) :
    FixedWord.bitAnd a.toUInt32 b.toUInt32 % $modulus = (a.land b).toUInt32 :=
  UIntWidth.land_toUInt32 $width (by decide) a b
/-- The `int` bitwise or (`FixedWord.bitOr`) of the zero-extended operands, reduced modulo
`2 ^ bits`, is the zero-extension of the Lean bitwise or. -/
@[header_simp] theorem lor_toUInt32 (a b : $T) :
    FixedWord.bitOr a.toUInt32 b.toUInt32 % $modulus = (a.lor b).toUInt32 :=
  UIntWidth.lor_toUInt32 $width (by decide) a b
/-- The `int` exclusive or (`FixedWord.bitXor`) of the zero-extended operands, reduced modulo
`2 ^ bits`, is the zero-extension of the Lean exclusive or. -/
@[header_simp] theorem xor_toUInt32 (a b : $T) :
    FixedWord.bitXor a.toUInt32 b.toUInt32 % $modulus = (a.xor b).toUInt32 :=
  UIntWidth.xor_toUInt32 $width (by decide) a b
/-- The signed `int` comparison `FixedWord.signedLess` of the zero-extended operands is the Lean
`<`. -/
@[header_simp] theorem signedLess_toUInt32 (a b : $T) :
    FixedWord.signedLess a.toUInt32 b.toUInt32 = decide (a < b) :=
  UIntWidth.signedLess_toUInt32 $width (by decide) a b
/-- The signed `int` comparison `FixedWord.signedLessEqual` of the zero-extended operands is the
Lean `≤`. -/
@[header_simp] theorem signedLessEqual_toUInt32 (a b : $T) :
    FixedWord.signedLessEqual a.toUInt32 b.toUInt32 = decide (a ≤ b) :=
  UIntWidth.signedLessEqual_toUInt32 $width (by decide) a b
/-- For a nonzero divisor `b`, the signed 32-bit division `FixedWidth.signedDiv?` of the
zero-extended operands is defined and is their unsigned `UInt32` quotient. -/
@[header_simp] theorem signedDiv?_setWidth (a b : $T) (h : b ≠ 0) :
    FixedWidth.signedDiv? (BitVec.setWidth 32 a.toBitVec) (BitVec.setWidth 32 b.toBitVec) =
      some (a.toUInt32 / b.toUInt32).toBitVec :=
  UIntWidth.signedDiv?_setWidth $width (by decide) a b h
/-- For a nonzero divisor `b`, the signed 32-bit remainder `FixedWidth.signedRem?` of the
zero-extended operands is defined and is their unsigned `UInt32` remainder. -/
@[header_simp] theorem signedRem?_setWidth (a b : $T) (h : b ≠ 0) :
    FixedWidth.signedRem? (BitVec.setWidth 32 a.toBitVec) (BitVec.setWidth 32 b.toBitVec) =
      some (a.toUInt32 % b.toUInt32).toBitVec :=
  UIntWidth.signedRem?_setWidth $width (by decide) a b h
/-- The signed 32-bit remainder `FixedWidth.signedRem?` of the zero-extended shift amount `b` by the
number of bits of the width is defined and is the unsigned remainder of `b.toUInt32`. -/
@[header_simp] theorem signedRem?_bits (b : $T) :
    FixedWidth.signedRem? (BitVec.setWidth 32 b.toBitVec) (BitVec.ofNat 32 $bits) =
      some (b.toUInt32 % $bits).toBitVec :=
  UIntWidth.signedRem?_bits $width (by decide) b
/-- The `UInt32` quotient of two zero-extended operands is below `2 ^ bits`: reducing it modulo
`2 ^ bits` keeps it. -/
@[header_simp] theorem div_toUInt32_mod (a b : $T) :
    a.toUInt32 / b.toUInt32 % $modulus = a.toUInt32 / b.toUInt32 :=
  UIntWidth.div_toUInt32_mod $width (by decide) a b
/-- The `UInt32` remainder of two zero-extended operands is below `2 ^ bits`: reducing it modulo
`2 ^ bits` keeps it. -/
@[header_simp] theorem mod_toUInt32_mod (a b : $T) :
    a.toUInt32 % b.toUInt32 % $modulus = a.toUInt32 % b.toUInt32 :=
  UIntWidth.mod_toUInt32_mod $width (by decide) a b
/-- The `int` complement (`FixedWord.bitNot`) of the zero-extended operand, reduced modulo
`2 ^ bits`, is the zero-extension of the Lean complement. -/
@[header_simp] theorem complement_toUInt32 (a : $T) :
    FixedWord.bitNot a.toUInt32 % $modulus = a.complement.toUInt32 :=
  UIntWidth.complement_toUInt32 $width (by decide) a
/-- The `int` negation (`FixedWord.neg`) of the zero-extended operand, reduced modulo `2 ^ bits`, is
the zero-extension of the Lean negation. -/
@[header_simp] theorem neg_toUInt32 (a : $T) : FixedWord.neg a.toUInt32 % $modulus = a.neg.toUInt32 :=
  UIntWidth.neg_toUInt32 $width (by decide) a
/-- A shift amount modulo the number of bits of the promoted width is below 32. -/
@[header_simp] theorem toNat_mod_lt (b : $T) : b.toNat % $bits < 32 :=
  UIntWidth.toNat_mod_lt $width (by decide) b
/-- The `UInt32` shift left of the zero-extended operand by the amount modulo the number of bits,
reduced modulo `2 ^ bits`, is the zero-extension of the Lean shift left. -/
@[header_simp] theorem shiftLeft_toUInt32 (a b : $T) :
    a.toUInt32 <<< UInt32.ofNat (b.toNat % $bits) % $modulus = (a.shiftLeft b).toUInt32 :=
  UIntWidth.shiftLeft_toUInt32 $width (by decide) a b
/-- CompCert's arithmetic shift right (`FixedWidth.signedShiftRight`) of the zero-extended operand
by the amount modulo the number of bits, reduced modulo `2 ^ bits`, is the zero-extension of the
Lean (logical) shift right. -/
@[header_simp] theorem signedShiftRight_toUInt32 (a b : $T) :
    ({ toBitVec := FixedWidth.signedShiftRight (BitVec.setWidth 32 a.toBitVec) (b.toNat % $bits) } :
      UInt32) % $modulus = (a.shiftRight b).toUInt32 :=
  UIntWidth.signedShiftRight_toUInt32 $width (by decide) a b)

set_option hygiene false in
/-- The `header_simp` lemmas of the width `T` of `bits` bits (`UInt32`, `UInt64`): `T.div` and
`T.mod` are `/` and `%` (`div_mod_header_simp`), the shift amount `lt` below `bits`, and the
instances at `width` of the `UIntWidth` lemmas on the bit vectors. -/
local macro "word_header_simp " T:ident width:ident bits:num lt:ident : command => `(
div_mod_header_simp $T
@[header_simp] theorem $lt (b : $T) : b.toNat % $bits < $bits := UIntWidth.toNat_mod_bits_lt $width b
/-- A word is `0` exactly when its bit vector is `BitVec.ofNat bits 0`. -/
@[header_simp] theorem toBitVec_eq_zero_iff (a : $T) : a.toBitVec = BitVec.ofNat $bits 0 ↔ a = 0 :=
  UIntWidth.toBitVec_eq_zero_iff $width a
/-- The unsigned comparison `BitVec.ult` of the bit vectors of two words is the Lean `<`. -/
@[header_simp] theorem ult_toBitVec (a b : $T) : a.toBitVec.ult b.toBitVec = decide (a < b) :=
  UIntWidth.ult_toBitVec $width a b
/-- The unsigned comparison `BitVec.ule` of the bit vectors of two words is the Lean `≤`. -/
@[header_simp] theorem ule_toBitVec (a b : $T) : a.toBitVec.ule b.toBitVec = decide (a ≤ b) :=
  UIntWidth.ule_toBitVec $width a b)

namespace CertiLean.Tactic.Header.UInt32

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

word_header_simp UInt32 UIntWidth.uint32 32 toNat_mod_32_lt

/-- CompCert's cast of a 32-bit word to `unsigned char` is `UInt32.toUInt8`, zero-extended. -/
@[header_simp]
theorem cast_i8_unsigned (a : UInt32) : Word32.cast .i8 .unsigned a = a.toUInt8.toUInt32 :=
  UInt32.eq_of_toBitVec_eq rfl

/-- CompCert's cast of a 32-bit word to `unsigned short` is `UInt32.toUInt16`, zero-extended. -/
@[header_simp]
theorem cast_i16_unsigned (a : UInt32) : Word32.cast .i16 .unsigned a = a.toUInt16.toUInt32 :=
  UInt32.eq_of_toBitVec_eq rfl

/-- CompCert's zero extension of a 32-bit word to 64 bits is `UInt32.toUInt64`. -/
@[header_simp]
theorem toLong_unsigned (a : UInt32) : Word32.toLong .unsigned a = a.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [Word32.toLong]

end CertiLean.Tactic.Header.UInt32

namespace CertiLean.Tactic.Header.UInt8

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

promoted_header_simp UInt8 UIntWidth.uint8 8 256

/-- `2 ^ 8` is the literal `256` (`UInt8.size`), the only fact about the 8-bit literal that
`UIntType.toNat_add_one` in `Simulation.Rows.Log2` uses. -/
theorem two_pow_8_eq : (2 : Nat) ^ 8 = 256 := rfl

end CertiLean.Tactic.Header.UInt8

namespace CertiLean.Tactic.Header.UInt16

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

promoted_header_simp UInt16 UIntWidth.uint16 16 65536

/-- `2 ^ 16` is the literal `65536` (`UInt16.size`), the only fact about the 16-bit literal that
`UIntType.toNat_add_one` in `Simulation.Rows.Log2` uses. -/
theorem two_pow_16_eq : (2 : Nat) ^ 16 = 65536 := rfl

end CertiLean.Tactic.Header.UInt16

namespace CertiLean.Tactic.Header.UInt64

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

word_header_simp UInt64 UIntWidth.uint64 64 toNat_mod_64_lt

/-- `2 ^ 64` is the literal `18446744073709551616` (`UInt64.size`), the only fact about a 64-bit
literal that the lemmas of `UInt64` here and in `Simulation.Rows.Log2` use. -/
theorem two_pow_64_eq : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

/-- On 64-bit targets `UInt64.toUSize` keeps the word. -/
@[header_simp]
theorem toUSize_toUInt64 (numBits : System.Platform.numBits = 64) (a : UInt64) :
    a.toUSize.toUInt64 = a := by
  apply UInt64.toNat_inj.mp
  rw [USize.toNat_toUInt64, UInt64.toNat_toUSize, numBits]
  exact Nat.mod_eq_of_lt a.toBitVec.isLt

/-- CompCert's cast of a 64-bit word to `unsigned char` is `UInt64.toUInt8`, zero-extended. -/
@[header_simp]
theorem toInt_i8_unsigned (a : UInt64) : Word64.toInt .i8 .unsigned a = a.toUInt8.toUInt32 :=
  UInt32.eq_of_toBitVec_eq
    (congrArg (BitVec.setWidth 32) (a.toBitVec.setWidth_setWidth_of_le (k := 8) (by decide)))

/-- CompCert's cast of a 64-bit word to `unsigned short` is `UInt64.toUInt16`,
zero-extended. -/
@[header_simp]
theorem toInt_i16_unsigned (a : UInt64) :
    Word64.toInt .i16 .unsigned a = a.toUInt16.toUInt32 :=
  UInt32.eq_of_toBitVec_eq
    (congrArg (BitVec.setWidth 32) (a.toBitVec.setWidth_setWidth_of_le (k := 16) (by decide)))

/-- CompCert's cast of a 64-bit word to `unsigned int` is `UInt64.toUInt32`. -/
@[header_simp]
theorem toInt_i32_unsigned (a : UInt64) : Word64.toInt .i32 .unsigned a = a.toUInt32 :=
  UInt32.toBitVec_inj.mp (UInt64.toBitVec_toUInt32 a).symm

end CertiLean.Tactic.Header.UInt64

namespace CertiLean.Tactic.Header.USize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

/-- `1 < 2 ^ System.Platform.numBits`: the `size_t` word `1` is the `Nat` `1`. -/
theorem one_lt_two_pow_numBits : 1 < 2 ^ System.Platform.numBits :=
  Nat.one_lt_two_pow (Nat.ne_of_gt System.Platform.numBits_pos)

/-- `2 < USize.size`: the `size_t` word `2` is the `Nat` `2`. -/
theorem two_lt_size : 2 < USize.size :=
  Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := 2))
    (Nat.pow_le_pow_right Nat.two_pos
      (by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide))

/-- On 64-bit targets `USize.size` is `0` as a 64-bit word: `2 ^ 64 % 2 ^ 64 = 0` (`Nat.mod_self`),
without a computation at `2 ^ 64`. -/
@[header_simp]
theorem ofNat_size (numBits : System.Platform.numBits = 64) : UInt64.ofNat USize.size = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', _root_.USize.size_eq_two_pow, numBits, Nat.mod_self, UInt64.toNat_zero]

/-- On 64-bit targets the `UInt64` of a `USize` sum is the `UInt64` sum of the `UInt64`s. -/
@[header_simp]
theorem toUInt64_add (numBits : System.Platform.numBits = 64) (a b : USize) :
    (USize.add a b).toUInt64 = UInt64.add a.toUInt64 b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  change (a + b).toNat = (a.toUInt64 + b.toUInt64).toNat
  rw [_root_.USize.toNat_add, UInt64.toNat_add, _root_.USize.toNat_toUInt64,
    _root_.USize.toNat_toUInt64, numBits]

/-- On 64-bit targets the `UInt64` of a `USize` difference is the `UInt64` difference of the
`UInt64`s. -/
@[header_simp]
theorem toUInt64_sub (numBits : System.Platform.numBits = 64) (a b : USize) :
    (USize.sub a b).toUInt64 = UInt64.sub a.toUInt64 b.toUInt64 := by
  change (a - b).toUInt64 = a.toUInt64 - b.toUInt64
  rw [_root_.USize.toUInt64_sub, ofNat_size numBits, UInt64.mod_zero]

/-- On 64-bit targets the `UInt64` of a `USize` product is the `UInt64` product of the `UInt64`s. -/
@[header_simp]
theorem toUInt64_mul (numBits : System.Platform.numBits = 64) (a b : USize) :
    (USize.mul a b).toUInt64 = UInt64.mul a.toUInt64 b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  change (a * b).toNat = (a.toUInt64 * b.toUInt64).toNat
  rw [_root_.USize.toNat_mul, UInt64.toNat_mul, _root_.USize.toNat_toUInt64,
    _root_.USize.toNat_toUInt64, numBits]

/-- The `UInt64` of a `USize` quotient is the `UInt64` quotient of the `UInt64`s, with no hypothesis
on `System.Platform.numBits`. -/
@[header_simp]
theorem toUInt64_div (a b : USize) :
    (USize.div a b).toUInt64 = UInt64.div a.toUInt64 b.toUInt64 :=
  _root_.USize.toUInt64_div a b

/-- The `UInt64` of a `USize` remainder is the `UInt64` remainder of the `UInt64`s, with no
hypothesis on `System.Platform.numBits`. -/
@[header_simp]
theorem toUInt64_mod (a b : USize) :
    (USize.mod a b).toUInt64 = UInt64.mod a.toUInt64 b.toUInt64 :=
  _root_.USize.toUInt64_mod a b

/-- The `UInt64` of a `USize` bitwise and is the bitwise and of the `UInt64`s, with no hypothesis on
`System.Platform.numBits`. -/
@[header_simp]
theorem toUInt64_land (a b : USize) :
    (USize.land a b).toUInt64 = UInt64.land a.toUInt64 b.toUInt64 :=
  _root_.USize.toUInt64_and a b

/-- The `UInt64` of a `USize` bitwise or is the bitwise or of the `UInt64`s, with no hypothesis on
`System.Platform.numBits`. -/
@[header_simp]
theorem toUInt64_lor (a b : USize) :
    (USize.lor a b).toUInt64 = UInt64.lor a.toUInt64 b.toUInt64 :=
  _root_.USize.toUInt64_or a b

/-- The `UInt64` of a `USize` exclusive or is the exclusive or of the `UInt64`s, with no hypothesis
on `System.Platform.numBits`. -/
@[header_simp]
theorem toUInt64_xor (a b : USize) :
    (USize.xor a b).toUInt64 = UInt64.xor a.toUInt64 b.toUInt64 :=
  _root_.USize.toUInt64_xor a b

/-- On 64-bit targets the `UInt64` of a `USize` complement is the complement of its `UInt64`. -/
@[header_simp]
theorem toUInt64_complement (numBits : System.Platform.numBits = 64) (a : USize) :
    (USize.complement a).toUInt64 = UInt64.complement a.toUInt64 := by
  change (~~~a).toUInt64 = ~~~a.toUInt64
  rw [_root_.USize.toUInt64_not, ofNat_size numBits, UInt64.mod_zero]

/-- On 64-bit targets the `UInt64` of a `USize` negation is the `UInt64` negation of its
`UInt64`. -/
@[header_simp]
theorem toUInt64_neg (numBits : System.Platform.numBits = 64) (a : USize) :
    (USize.neg a).toUInt64 = UInt64.neg a.toUInt64 := by
  change (-a).toUInt64 = -a.toUInt64
  rw [_root_.USize.toUInt64_neg, ofNat_size numBits, UInt64.mod_zero]

/-- The zero-extension of a `size_t` to 64 bits, the bits of its `UInt64`, is injective. -/
@[header_simp]
theorem setWidth_toBitVec_inj (a b : USize) :
    a.toBitVec.setWidth 64 = b.toBitVec.setWidth 64 ↔ a = b := by
  rw [← _root_.USize.toBitVec_toUInt64, ← _root_.USize.toBitVec_toUInt64, UInt64.toBitVec_inj,
    _root_.USize.toUInt64_inj]

/-- The zero-extension of a `size_t` to 64 bits is zero exactly when the `size_t` is. -/
@[header_simp]
theorem setWidth_toBitVec_eq_zero (a : USize) : a.toBitVec.setWidth 64 = 0#64 ↔ a = 0 := by
  rw [show (0#64) = (0 : USize).toBitVec.setWidth 64 by simp]
  exact setWidth_toBitVec_inj a 0

/-- The unsigned `<` of the zero-extensions of two `size_t` values to 64 bits is their `<`. -/
@[header_simp]
theorem setWidth_toBitVec_ult (a b : USize) :
    (a.toBitVec.setWidth 64).ult (b.toBitVec.setWidth 64) = decide (a < b) := by
  rw [← _root_.USize.toBitVec_toUInt64, ← _root_.USize.toBitVec_toUInt64, BitVec.ult_eq_decide,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, _root_.USize.toNat_toUInt64,
    _root_.USize.toNat_toUInt64]
  exact decide_eq_decide.mpr _root_.USize.lt_iff_toNat_lt.symm

/-- The unsigned `≤` of the zero-extensions of two `size_t` values to 64 bits is their `≤`. -/
@[header_simp]
theorem setWidth_toBitVec_ule (a b : USize) :
    (a.toBitVec.setWidth 64).ule (b.toBitVec.setWidth 64) = decide (a ≤ b) := by
  rw [← _root_.USize.toBitVec_toUInt64, ← _root_.USize.toBitVec_toUInt64, BitVec.ule_eq_decide,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, _root_.USize.toNat_toUInt64,
    _root_.USize.toNat_toUInt64]
  exact decide_eq_decide.mpr _root_.USize.le_iff_toNat_le.symm

end CertiLean.Tactic.Header.USize
