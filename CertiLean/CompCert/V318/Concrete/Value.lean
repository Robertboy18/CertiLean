/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/Values.v, lib/Integers.v, lib/Floats.v, x86_64/Archi.v, cfrontend/Cop.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Clight

/-!
# Concrete CompCert 3.18 values

The value representation of `clightModel`: the six constructors of `Values.val`,
fixed-width integers on `BitVec` with the guarded operations of `Cop.v`, raw-bit
IEEE binary32 and binary64 floats with their operations defined once over the class
`FloatFormat`, and the facts linking signed array indices and
modular pointer offsets to their mathematical values.
-/

@[expose] public section

/-!
## Concrete CompCert 3.18 fixed-width integers

This section transcribes the integer operations of pinned CompCert 3.18
`lib/Integers.v` that the concrete model uses, and the guarded C operations in
`cfrontend/Cop.v`. The generic layer operates directly on `BitVec`, whose
unsigned and two's-complement interpretations match CompCert's `unsigned`,
`signed`, and `repr` operations.

The `FixedWord` class reads a word type as the bit patterns of one width, and the
operations of its namespace are defined once over that width; its `Word32` and
`Word64` instances are `UInt32` and `UInt64`, the bit-pattern types carried by
the repository's Clight syntax. Division and remainder return `none` for a zero
divisor and, when signed, for the overflowing least-word-by-minus-one pair, and
shifts reject an amount outside the width before applying modular bit-vector
operations.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/- Width-parametric operations shared by CompCert's 32- and 64-bit words. -/
namespace FixedWidth

/-- A machine word of `width` bits, a `BitVec width`. -/
abbrev Word (width : Nat) :=
  BitVec width

/-- CompCert `repr`: retain the low `width` bits of an integer. -/
def repr (width : Nat) (value : Int) : Word width :=
  BitVec.ofInt width value

/-- Unsigned interpretation of a machine word. -/
def unsigned {width : Nat} (value : Word width) : Nat :=
  value.toNat

/-- Two's-complement signed interpretation of a machine word. -/
def signed {width : Nat} (value : Word width) : Int :=
  value.toInt

/-- The word 0 of a width. -/
def zero (width : Nat) : Word width :=
  repr width 0

/-- The word -1 of a width (every bit set), `repr width (-1)`. -/
def minusOne (width : Nat) : Word width :=
  repr width (-1)

/-- The least signed integer represented at a nonzero word width. -/
def minSigned (width : Nat) : Int :=
  -(2 ^ (width - 1))

/-- Whether two words of one width are equal. -/
def equal {width : Nat} (left right : Word width) : Bool :=
  left == right

/-- Signed less-than of two words (`BitVec.slt`). -/
def signedLess {width : Nat} (left right : Word width) : Bool :=
  left.slt right

/-- Signed less-or-equal of two words (`BitVec.sle`). -/
def signedLessEqual {width : Nat} (left right : Word width) : Bool :=
  left.sle right

/-- Unsigned less-than of two words (`BitVec.ult`). -/
def unsignedLess {width : Nat} (left right : Word width) : Bool :=
  left.ult right

/-- Unsigned less-or-equal of two words (`BitVec.ule`). -/
def unsignedLessEqual {width : Nat} (left right : Word width) : Bool :=
  left.ule right

/-- Two's-complement negation modulo `2 ^ width`. -/
def neg {width : Nat} (value : Word width) : Word width :=
  -value

/-- Addition modulo `2 ^ width`. -/
def add {width : Nat} (left right : Word width) : Word width :=
  left + right

/-- Subtraction modulo `2 ^ width`. -/
def sub {width : Nat} (left right : Word width) : Word width :=
  left - right

/-- Multiplication modulo `2 ^ width`. -/
def mul {width : Nat} (left right : Word width) : Word width :=
  left * right

/-- CompCert `divs`, before the C-level failure checks. -/
def signedDiv {width : Nat} (left right : Word width) : Word width :=
  left.sdiv right

/-- CompCert `mods`, using remainder for division rounded toward zero. -/
def signedRem {width : Nat} (left right : Word width) : Word width :=
  left.srem right

/-- CompCert `divu`, before the C-level zero-divisor check. -/
def unsignedDiv {width : Nat} (left right : Word width) : Word width :=
  left.udiv right

/-- CompCert `modu`, before the C-level zero-divisor check. -/
def unsignedRem {width : Nat} (left right : Word width) : Word width :=
  left.umod right

/-- Bitwise and. -/
def bitAnd {width : Nat} (left right : Word width) : Word width :=
  left &&& right

/-- Bitwise or. -/
def bitOr {width : Nat} (left right : Word width) : Word width :=
  left ||| right

/-- Bitwise exclusive or. -/
def bitXor {width : Nat} (left right : Word width) : Word width :=
  left ^^^ right

/-- Bitwise complement. -/
def bitNot {width : Nat} (value : Word width) : Word width :=
  ~~~value

/-- CompCert `shl`; the C-level range check is supplied by `shiftLeft?`. -/
def shiftLeft {width : Nat} (value : Word width) (amount : Nat) : Word width :=
  value <<< amount

/-- CompCert `shru`; the C-level range check is supplied by `shiftRight?`. -/
def unsignedShiftRight
    {width : Nat}
    (value : Word width)
    (amount : Nat) :
    Word width :=
  value >>> amount

/-- CompCert `shr`, which is an arithmetic right shift. -/
def signedShiftRight
    {width : Nat}
    (value : Word width)
    (amount : Nat) :
    Word width :=
  value.sshiftRight amount

/-- Retain `bits` low bits and fill the high bits with zero. -/
def zeroExtend
    {width : Nat}
    (bits : Nat)
    (value : Word width) :
    Word width :=
  (value.truncate bits).zeroExtend width

/-- Retain `bits` low bits and fill the high bits with their sign bit. -/
def signExtend
    {width : Nat}
    (bits : Nat)
    (value : Word width) :
    Word width :=
  (value.truncate bits).signExtend width

/--
CompCert's C semantics rejects a signed zero divisor and the unique
two's-complement overflow pair.
-/
def signedDiv?
    {width : Nat}
    (left right : Word width) :
    Option (Word width) :=
  if right = zero width then
    none
  else if left = repr width (minSigned width) ∧ right = minusOne width then
    none
  else
    some (signedDiv left right)

/-- Checked signed remainder with the same failure domain as signed division. -/
def signedRem?
    {width : Nat}
    (left right : Word width) :
    Option (Word width) :=
  if right = zero width then
    none
  else if left = repr width (minSigned width) ∧ right = minusOne width then
    none
  else
    some (signedRem left right)

/-- Checked unsigned division. -/
def unsignedDiv?
    {width : Nat}
    (left right : Word width) :
    Option (Word width) :=
  if right = zero width then
    none
  else
    some (unsignedDiv left right)

/-- Checked unsigned remainder. -/
def unsignedRem?
    {width : Nat}
    (left right : Word width) :
    Option (Word width) :=
  if right = zero width then
    none
  else
    some (unsignedRem left right)

/-- Select the checked division operation from C signedness. -/
def div?
    {width : Nat}
    (signedness : Clight.Signedness)
    (left right : Word width) :
    Option (Word width) :=
  match signedness with
  | .signed => signedDiv? left right
  | .unsigned => unsignedDiv? left right

/-- Select the checked remainder operation from C signedness. -/
def rem?
    {width : Nat}
    (signedness : Clight.Signedness)
    (left right : Word width) :
    Option (Word width) :=
  match signedness with
  | .signed => signedRem? left right
  | .unsigned => unsignedRem? left right

/-- Checked C left shift. -/
def shiftLeft?
    {width : Nat}
    (value : Word width)
    (amount : Nat) :
    Option (Word width) :=
  if amount < width then
    some (shiftLeft value amount)
  else
    none

/-- Checked C right shift, selected by the signedness of the left operand. -/
def shiftRight?
    {width : Nat}
    (signedness : Clight.Signedness)
    (value : Word width)
    (amount : Nat) :
    Option (Word width) :=
  if amount < width then
    match signedness with
    | .signed => some (signedShiftRight value amount)
    | .unsigned => some (unsignedShiftRight value amount)
  else
    none

end FixedWidth

/--
A machine-integer type carried as the bit patterns of one width: `toBits` reads the bit
pattern of a word and `ofBits` builds the word with a given bit pattern.
-/
class FixedWord (Word : Type) (width : outParam Nat) where
  /-- The bit pattern of a word. -/
  toBits : Word → BitVec width
  /-- The word with a given bit pattern. -/
  ofBits : BitVec width → Word

attribute [simp] FixedWord.toBits FixedWord.ofBits

/- CompCert's `Int` and `Int64` operations, defined once over the width of the word. -/
namespace FixedWord

variable {Word : Type} {width : Nat} [FixedWord Word width]

/-- CompCert `repr`: the word of the low `width` bits of an integer. -/
def repr (value : Int) : Word :=
  ofBits (FixedWidth.repr width value)

/-- CompCert `unsigned`: the bit pattern of a word read as a natural number below `2 ^ width`. -/
def unsigned (value : Word) : Nat :=
  FixedWidth.unsigned (toBits value)

/-- CompCert `signed`: the bit pattern of a word read in two's complement. -/
def signed (value : Word) : Int :=
  FixedWidth.signed (toBits value)

/-- Whether two words have the same bit pattern. -/
def equal (left right : Word) : Bool :=
  FixedWidth.equal (toBits left) (toBits right)

/-- Signed less-than of two words, on their bit patterns. -/
def signedLess (left right : Word) : Bool :=
  FixedWidth.signedLess (toBits left) (toBits right)

/-- Signed less-or-equal of two words, on their bit patterns. -/
def signedLessEqual (left right : Word) : Bool :=
  FixedWidth.signedLessEqual (toBits left) (toBits right)

/-- Unsigned less-than of two words, on their bit patterns. -/
def unsignedLess (left right : Word) : Bool :=
  FixedWidth.unsignedLess (toBits left) (toBits right)

/-- Unsigned less-or-equal of two words, on their bit patterns. -/
def unsignedLessEqual (left right : Word) : Bool :=
  FixedWidth.unsignedLessEqual (toBits left) (toBits right)

/-- Two's-complement negation modulo `2 ^ width`, on the bit pattern. -/
def neg (value : Word) : Word :=
  ofBits (FixedWidth.neg (toBits value))

/-- Addition modulo `2 ^ width`, on the bit patterns. -/
def add (left right : Word) : Word :=
  ofBits (FixedWidth.add (toBits left) (toBits right))

/-- Subtraction modulo `2 ^ width`, on the bit patterns. -/
def sub (left right : Word) : Word :=
  ofBits (FixedWidth.sub (toBits left) (toBits right))

/-- Multiplication modulo `2 ^ width`, on the bit patterns. -/
def mul (left right : Word) : Word :=
  ofBits (FixedWidth.mul (toBits left) (toBits right))

/-- Checked division, signed or unsigned by `signedness` (`FixedWidth.div?` on the bit patterns):
`none` for a zero divisor and, when signed, for the least signed word divided by -1. -/
def div?
    (signedness : Clight.Signedness)
    (left right : Word) :
    Option Word :=
  (FixedWidth.div? signedness (toBits left) (toBits right)).map ofBits

/-- Checked remainder, signed or unsigned by `signedness` (`FixedWidth.rem?` on the bit patterns):
`none` for a zero divisor and, when signed, for the least signed word divided by -1. -/
def rem?
    (signedness : Clight.Signedness)
    (left right : Word) :
    Option Word :=
  (FixedWidth.rem? signedness (toBits left) (toBits right)).map ofBits

/-- Bitwise and of two words. -/
def bitAnd (left right : Word) : Word :=
  ofBits (FixedWidth.bitAnd (toBits left) (toBits right))

/-- Bitwise or of two words. -/
def bitOr (left right : Word) : Word :=
  ofBits (FixedWidth.bitOr (toBits left) (toBits right))

/-- Bitwise exclusive or of two words. -/
def bitXor (left right : Word) : Word :=
  ofBits (FixedWidth.bitXor (toBits left) (toBits right))

/-- Bitwise complement of a word. -/
def bitNot (value : Word) : Word :=
  ofBits (FixedWidth.bitNot (toBits value))

/--
Checked left shift by the unsigned value of a word of any width: `none` unless that value
is below the width of the shifted word.
-/
def shiftLeft {Amount : Type} {amountWidth : Nat} [FixedWord Amount amountWidth]
    (value : Word) (amount : Amount) : Option Word :=
  (FixedWidth.shiftLeft? (toBits value) (unsigned amount)).map ofBits

/--
Checked right shift by the unsigned value of a word of any width: `none` unless that value
is below the width of the shifted word.
-/
def shiftRight {Amount : Type} {amountWidth : Nat} [FixedWord Amount amountWidth]
    (signedness : Clight.Signedness)
    (value : Word)
    (amount : Amount) :
    Option Word :=
  (FixedWidth.shiftRight? signedness (toBits value) (unsigned amount)).map ofBits

end FixedWord

/- CompCert's 32-bit `Int` module, represented by exact bit patterns. -/
namespace Word32

/-- A 32-bit word, carried as its `UInt32` bit pattern. -/
abbrev Word :=
  UInt32

/-- The `UInt32` with a given 32-bit pattern. -/
def ofBits (value : BitVec 32) : Word :=
  UInt32.ofBitVec value

/-- `UInt32` read as 32-bit patterns through `UInt32.toBitVec`. -/
instance : FixedWord Word 32 where
  toBits := UInt32.toBitVec
  ofBits := Word32.ofBits

/-- The 32-bit word 0. -/
def zero : Word :=
  ofBits (FixedWidth.repr 32 0)

/-- The 32-bit word 1. -/
def one : Word :=
  ofBits (FixedWidth.repr 32 1)

/-- CompCert `cast_int_int`. -/
def cast
    (size : Clight.IntSize)
    (signedness : Clight.Signedness)
    (value : Word) :
    Word :=
  match size, signedness with
  | .i8, .signed =>
      ofBits (FixedWidth.signExtend 8 value.toBitVec)
  | .i8, .unsigned =>
      ofBits (FixedWidth.zeroExtend 8 value.toBitVec)
  | .i16, .signed =>
      ofBits (FixedWidth.signExtend 16 value.toBitVec)
  | .i16, .unsigned =>
      ofBits (FixedWidth.zeroExtend 16 value.toBitVec)
  | .i32, _ =>
      value
  | .ibool, _ =>
      if FixedWord.equal value zero then zero else one

/-- Signed or zero extension from a 32-bit word to a 64-bit word. -/
def toLong
    (signedness : Clight.Signedness)
    (value : Word) :
    UInt64 :=
  match signedness with
  | .signed =>
      UInt64.ofBitVec (value.toBitVec.signExtend 64)
  | .unsigned =>
      UInt64.ofBitVec (value.toBitVec.zeroExtend 64)

/-- `cast` to a 32-bit `int` type returns its argument, for either signedness. -/
@[simp]
theorem cast_i32
    (signedness : Clight.Signedness)
    (value : Word) :
    cast .i32 signedness value = value := by
  cases signedness <;> rfl

/-- `cast` to `_Bool` maps `zero` to `zero`, for either signedness. -/
@[simp]
theorem cast_bool_zero
    (signedness : Clight.Signedness) :
    cast .ibool signedness zero = zero := by
  cases signedness <;> rfl

/-- `cast` to `_Bool` maps `one` to `one`, for either signedness. -/
@[simp]
theorem cast_bool_one
    (signedness : Clight.Signedness) :
    cast .ibool signedness one = one := by
  cases signedness <;> decide

section LawfulBEqFirst

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. The local instances below find it through `LawfulBEq.toReflBEq` and the decidable
equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

/-- Every 32-bit word is `FixedWord.equal` to itself. -/
@[simp]
theorem equal_self
    (value : Word) :
    FixedWord.equal value value = true := by
  simp [FixedWord.equal, FixedWidth.equal]

end LawfulBEqFirst

/-- The 32-bit words `one` and `zero` are not `FixedWord.equal`. -/
@[simp]
theorem equal_one_zero :
    FixedWord.equal one zero = false := by
  decide

/-- Sign extension to a width at least the original one, truncated back, is the identity. -/
theorem _root_.BitVec.setWidth_signExtend_of_le {w v : Nat} (x : BitVec w) (h : w ≤ v) :
    (x.signExtend v).setWidth w = x := by
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getElem_signExtend, show i < v by omega, hi]

/-- `cast size signedness` is idempotent: casting a 32-bit word twice to the same integer type gives
the word of casting it once. -/
@[simp]
theorem cast_idempotent
    (size : Clight.IntSize)
    (signedness : Clight.Signedness)
    (value : Word) :
    cast size signedness (cast size signedness value) =
      cast size signedness value := by
  cases size with
  | i8 =>
      cases signedness <;>
        simp [cast, FixedWidth.signExtend, FixedWidth.zeroExtend,
          ofBits] <;>
        simp [BitVec.setWidth_signExtend_of_le]
  | i16 =>
      cases signedness <;>
        simp [cast, FixedWidth.signExtend, FixedWidth.zeroExtend,
          ofBits] <;>
        simp [BitVec.setWidth_signExtend_of_le]
  | i32 =>
      simp
  | ibool =>
      cases signedness <;>
        cases equalEquation : FixedWord.equal value zero <;>
        simp [cast, equalEquation]

end Word32

/- CompCert's 64-bit `Int64` module, represented by exact bit patterns. -/
namespace Word64

/-- A 64-bit word, carried as its `UInt64` bit pattern. -/
abbrev Word :=
  UInt64

/-- The `UInt64` with a given 64-bit pattern. -/
def ofBits (value : BitVec 64) : Word :=
  UInt64.ofBitVec value

/-- `UInt64` read as 64-bit patterns through `UInt64.toBitVec`. -/
instance : FixedWord Word 64 where
  toBits := UInt64.toBitVec
  ofBits := Word64.ofBits

/-- The 64-bit word 0. -/
def zero : Word :=
  ofBits (FixedWidth.repr 64 0)

/-- The 64-bit word 1. -/
def one : Word :=
  ofBits (FixedWidth.repr 64 1)

/-- CompCert `Int64.loword`. -/
def lowWord (value : Word) : UInt32 :=
  UInt32.ofBitVec (value.toBitVec.truncate 32)

/-- CompCert long-to-int cast: truncate first, then apply the target cast. -/
def toInt
    (size : Clight.IntSize)
    (signedness : Clight.Signedness)
    (value : Word) :
    UInt32 :=
  Word32.cast size signedness (lowWord value)

end Word64

end CertiLean.CompCert.V318.Concrete

/-!
## Concrete CompCert 3.18 floating-point operations

This section supplies the IEEE binary32 and binary64 operations used by pinned
CompCert 3.18 on x86-64. Values remain raw bit patterns so every NaN sign and
payload is retained at the Clight boundary.

Lean's logical float models provide exact round-to-nearest-even arithmetic for
finite values, infinities, and signed zeros, but intentionally canonicalize
NaNs. The wrappers below implement the additional x86-64 CompCert rules:

* arithmetic selects the first NaN operand and makes it quiet;
* an invalid operation without a NaN operand produces the negative default NaN;
* negation and absolute value preserve the payload;
* single/double conversions preserve the sign and transform payload bits using
  CompCert's pinned x86-64 expansion and reduction rules.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- Truncate a finite unpacked float toward zero and enforce an inclusive range. -/
def floatToIntInRange
    (lower upper : Int)
    (value : Float.Model.UnpackedFloat) :
    Option Int :=
  match value with
  | .notANumber
  | .infinity _ =>
      none
  | .zero _ =>
      if lower ≤ 0 ∧ 0 ≤ upper then some 0 else none
  | .finite sign mantissa exponent _ =>
      let result :=
        Float.Model.UnpackedFloat.roundToInt sign mantissa exponent
      if lower ≤ result ∧ result ≤ upper then some result else none

/- The binary64 format: its masks, default NaN and bit reading; the operations are the
`FloatFormat` ones below. -/
namespace Binary64

/-- A binary64 bit pattern: CompCert's `Float.to_bits` gives an `Int64.int`, a `Word64` word. -/
abbrev Word := Word64.Word

/-- The sign bit of a binary64 pattern (bit 63). -/
def signMask : Word :=
  0x8000000000000000

/-- The 11 exponent bits of a binary64 pattern (bits 52 to 62). -/
def exponentMask : Word :=
  0x7ff0000000000000

/-- The 52 fraction bits of a binary64 pattern (bits 0 to 51). -/
def fractionMask : Word :=
  0x000fffffffffffff

/-- The quiet bit of a binary64 NaN, the top fraction bit (bit 51). -/
def quietMask : Word :=
  0x0008000000000000

/-- Every bit of a binary64 pattern but the sign bit. -/
def magnitudeMask : Word :=
  0x7fffffffffffffff

/-- Pinned x86-64 `Archi.default_nan_64`, after quieting. -/
def defaultNaN : Word :=
  0xfff8000000000000

/-- The binary64 pattern of positive zero. -/
def positiveZero : Word :=
  0

/-- The `Float.Model` value a binary64 pattern reads as (`Float.Model.ofBits`, which reads every NaN
pattern as the one NaN of the model). -/
def model (value : Word) : Float.Model :=
  Float.Model.ofBits value

/-- Absolute value on the bits: the sign bit cleared, a NaN's payload kept. -/
def abs (value : Word) : Word :=
  value &&& magnitudeMask

end Binary64

/- The binary32 format: its masks, default NaN and bit reading; the operations are the
`FloatFormat` ones below. -/
namespace Binary32

/-- The sign bit of a binary32 pattern (bit 31). -/
def signMask : Word32.Word :=
  0x80000000

/-- The 8 exponent bits of a binary32 pattern (bits 23 to 30). -/
def exponentMask : Word32.Word :=
  0x7f800000

/-- The 23 fraction bits of a binary32 pattern (bits 0 to 22). -/
def fractionMask : Word32.Word :=
  0x007fffff

/-- The quiet bit of a binary32 NaN, the top fraction bit (bit 22). -/
def quietMask : Word32.Word :=
  0x00400000

/-- Pinned x86-64 `Archi.default_nan_32`, after quieting. -/
def defaultNaN : Word32.Word :=
  0xffc00000

/-- The binary32 pattern of positive zero. -/
def positiveZero : Word32.Word :=
  0

/-- The `Float32.Model` value a binary32 pattern reads as (`Float32.Model.ofBits`, which reads every
NaN pattern as the one NaN of the model). -/
def model (value : Word32.Word) : Float32.Model :=
  Float32.Model.ofBits value

end Binary32

/-- The exact model of an IEEE binary format: the operations of Lean's `Float.Model` (binary64)
and `Float32.Model` (binary32) that CompCert's float semantics reads. -/
class FloatModel (Model : Type) where
  /-- Whether a value is a NaN. -/
  isNaN : Model → Bool
  /-- Addition. -/
  add : Model → Model → Model
  /-- Subtraction. -/
  sub : Model → Model → Model
  /-- Multiplication. -/
  mul : Model → Model → Model
  /-- Division. -/
  div : Model → Model → Model
  /-- IEEE equality. -/
  beq : Model → Model → Bool
  /-- IEEE less-than. -/
  lt : Model → Model → Bool
  /-- IEEE less-or-equal. -/
  le : Model → Model → Bool
  /-- The conversion of an integer. -/
  ofInt : Int → Model
  /-- The conversion of a natural number. -/
  ofNat : Nat → Model
  /-- The value as an unpacked float: NaN, an infinity, a signed zero, or a finite sign, mantissa and
  exponent. -/
  unpack : Model → Float.Model.UnpackedFloat

/-- An IEEE binary format of CompCert's x86-64 floats: its bit patterns `Word`, the exact float
`model` each pattern reads as, the bits `toBits` of a model, and the masks and the default NaN of
the format. -/
class FloatFormat (Word : Type) (Model : outParam Type) [FloatModel Model] where
  /-- The model value a bit pattern reads as. -/
  model : Word → Model
  /-- The bit pattern of a model value. -/
  toBits : Model → Word
  /-- The sign bit. -/
  signMask : Word
  /-- The exponent bits. -/
  exponentMask : Word
  /-- The fraction bits. -/
  fractionMask : Word
  /-- The quiet bit of a NaN. -/
  quietMask : Word
  /-- The default NaN, the result of an invalid operation without a NaN operand. -/
  defaultNaN : Word
  /-- The pattern of positive zero. -/
  positiveZero : Word

/-- `Float.Model`, Lean's model of binary64 floats, with its own operations. -/
instance binary64Model : FloatModel Float.Model where
  isNaN := Float.Model.isNaN
  add := Float.Model.add
  sub := Float.Model.sub
  mul := Float.Model.mul
  div := Float.Model.div
  beq := Float.Model.beq
  lt := Float.Model.lt
  le := Float.Model.le
  ofInt := Float.Model.ofInt
  ofNat := Float.Model.ofNat
  unpack := Float.Model.unpack

/-- `Float32.Model`, Lean's model of binary32 floats, with its own operations. -/
instance binary32Model : FloatModel Float32.Model where
  isNaN := Float32.Model.isNaN
  add := Float32.Model.add
  sub := Float32.Model.sub
  mul := Float32.Model.mul
  div := Float32.Model.div
  beq := Float32.Model.beq
  lt := Float32.Model.lt
  le := Float32.Model.le
  ofInt := Float32.Model.ofInt
  ofNat := Float32.Model.ofNat
  unpack := Float32.Model.unpack

/-- The binary64 format: CompCert's `float`, read through `Float.Model`. -/
instance binary64Format : FloatFormat Word64.Word Float.Model where
  model := Binary64.model
  toBits := Float.Model.toBits
  signMask := Binary64.signMask
  exponentMask := Binary64.exponentMask
  fractionMask := Binary64.fractionMask
  quietMask := Binary64.quietMask
  defaultNaN := Binary64.defaultNaN
  positiveZero := Binary64.positiveZero

/-- The binary32 format: CompCert's `float32`, read through `Float32.Model`. -/
instance binary32Format : FloatFormat Word32.Word Float32.Model where
  model := Binary32.model
  toBits := Float32.Model.toBits
  signMask := Binary32.signMask
  exponentMask := Binary32.exponentMask
  fractionMask := Binary32.fractionMask
  quietMask := Binary32.quietMask
  defaultNaN := Binary32.defaultNaN
  positiveZero := Binary32.positiveZero

/- Exact IEEE operations of either format with CompCert x86-64 NaN handling. -/
namespace FloatFormat

variable {Word Model : Type} [FloatModel Model] [FloatFormat Word Model]

section Bits

variable [AndOp Word] [OrOp Word] [XorOp Word] [DecidableEq Word] [OfNat Word 0]

/-- The NaN test on the bits: the exponent field is all ones and the fraction is not zero. -/
def isNaN (value : Word) : Bool :=
  decide
    ((value &&& exponentMask) = exponentMask ∧
      (value &&& fractionMask) ≠ 0)

/-- The NaN with the quiet bit set. -/
def quietNaN (value : Word) : Word :=
  value ||| quietMask

/-- Negation flips the sign bit and keeps a NaN's payload. -/
def neg (value : Word) : Word :=
  value ^^^ signMask

/-- A binary operation of the model with CompCert's x86-64 NaN rules: the first NaN operand,
made quiet, or else the model's result, with the default NaN for a NaN result. -/
def binary
    (operation : Model → Model → Model)
    (left right : Word) :
    Word :=
  if isNaN left then
    quietNaN left
  else if isNaN right then
    quietNaN right
  else
    let result := operation (model left) (model right)
    if FloatModel.isNaN result then defaultNaN else toBits result

/-- Addition of two floats of the format: `binary` of the model's addition. -/
def add (left right : Word) : Word :=
  binary FloatModel.add left right

/-- Subtraction of two floats of the format: `binary` of the model's subtraction. -/
def sub (left right : Word) : Word :=
  binary FloatModel.sub left right

/-- Multiplication of two floats of the format: `binary` of the model's multiplication. -/
def mul (left right : Word) : Word :=
  binary FloatModel.mul left right

/-- Division of two floats of the format: `binary` of the model's division. -/
def div (left right : Word) : Word :=
  binary FloatModel.div left right

end Bits

/-- IEEE equality of two floats of the format: `FloatModel.beq` of their models. -/
def equal (left right : Word) : Bool :=
  FloatModel.beq (model left) (model right)

/-- The negation of `equal`. -/
def notEqual (left right : Word) : Bool :=
  !(equal left right)

/-- IEEE less-than of two floats of the format: `FloatModel.lt` of their models. -/
def less (left right : Word) : Bool :=
  FloatModel.lt (model left) (model right)

/-- IEEE less-or-equal of two floats of the format: `FloatModel.le` of their models. -/
def lessEqual (left right : Word) : Bool :=
  FloatModel.le (model left) (model right)

/-- `less` with the operands swapped. -/
def greater (left right : Word) : Bool :=
  less right left

/-- `lessEqual` with the operands swapped. -/
def greaterEqual (left right : Word) : Bool :=
  lessEqual right left

/-- C truth conversion: both signed zeros are false and NaNs are true. -/
def truth (value : Word) : Bool :=
  notEqual value positiveZero

/-- CompCert's conversion of a machine integer of any width, read as signed or unsigned, to
the nearest float of the format (`Float.of_int`, `of_intu`, `of_long`, `of_longu`, and the
`Float32` ones). -/
def ofWord {W : Type} {width : Nat} [FixedWord W width]
    (signedness : Clight.Signedness)
    (value : W) :
    Word :=
  match signedness with
  | .signed =>
      toBits (FloatModel.ofInt (FixedWord.signed value) : Model)
  | .unsigned =>
      toBits (FloatModel.ofNat (FixedWord.unsigned value) : Model)

/-- CompCert's conversion of a float of the format to a machine integer `W` of any width, signed
or unsigned (`Float.to_int`, `to_intu`, `to_long`, `to_longu`, and the `Float32` ones): the
integer part of a finite value, `none` outside the range of `W`. -/
def toWord (W : Type) {width : Nat} [FixedWord W width]
    (signedness : Clight.Signedness)
    (value : Word) :
    Option W :=
  let bounds :=
    match signedness with
    | .signed => (-(2 ^ (width - 1)), 2 ^ (width - 1) - 1)
    | .unsigned => (0, 2 ^ width - 1)
  (floatToIntInRange bounds.1 bounds.2 (FloatModel.unpack (model value))).map FixedWord.repr

end FloatFormat

namespace Binary64

/--
CompCert `Float.of_single` on x86-64. A single-precision NaN payload is shifted
by 29 bits into the double payload and made quiet.
-/
def ofSingle (value : Word32.Word) : Word :=
  if FloatFormat.isNaN value then
    let sign :=
      UInt64.ofBitVec (value.toBitVec.extractLsb 31 31 |>.zeroExtend 64) <<< 63
    let payload :=
      UInt64.ofNat (value &&& Binary32.fractionMask).toNat <<< 29
    sign ||| exponentMask ||| payload ||| quietMask
  else
    match (Binary32.model value).unpack with
    | .finite sign mantissa exponent _ =>
        (Float.Model.pack
          (Float.Model.UnpackedFloat.round
            Float.Model.Format.binary64 sign mantissa exponent)).toBits
    | unpacked =>
        (Float.Model.pack unpacked).toBits

/--
CompCert `Float.to_single` on x86-64. The double payload is first made quiet,
then shifted right by 29 bits and made quiet in the single format.
-/
def toSingle (value : Word) : Word32.Word :=
  if FloatFormat.isNaN value then
    let sign :=
      UInt32.ofBitVec (value.toBitVec.extractLsb 63 63 |>.zeroExtend 32) <<< 31
    let payload :=
      UInt32.ofNat ((value &&& fractionMask ||| quietMask) >>> 29).toNat
    sign ||| Binary32.exponentMask ||| payload ||| Binary32.quietMask
  else
    match (model value).unpack with
    | .finite sign mantissa exponent _ =>
        (Float32.Model.pack
          (Float.Model.UnpackedFloat.round
            Float.Model.Format.binary32 sign mantissa exponent)).toBits
    | unpacked =>
        (Float32.Model.pack unpacked).toBits

end Binary64

end CertiLean.CompCert.V318.Concrete

/-!
## Concrete CompCert 3.18 values

This section fixes the value and pointer-offset representation used by the
concrete LP64 Clight model. The constructors are the six constructors of
CompCert 3.18 `Values.val`; integer and floating values retain their exact bit
patterns, and pointer offsets use 64-bit modular arithmetic.

`Block` reuses `Clight.Positive`, the mirror of CompCert's `positive`. The
memory module is responsible for maintaining CompCert's
strictly positive, monotonically allocated block range.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- CompCert memory blocks are positive identifiers. -/
abbrev Block := Clight.Positive

/-- LP64 CompCert pointer offsets are 64-bit modular words. -/
abbrev Offset := UInt64

namespace Offset

/-- `Ptrofs.zero` for the pinned 64-bit target. -/
def zero : Offset :=
  0

/--
`Ptrofs.repr` for the pinned 64-bit target.

Lean's `%` on integers returns the canonical nonnegative residue for the
positive modulus, after which `UInt64.ofNat` retains the low 64 bits.
-/
def ofInt (value : Int) : Offset :=
  UInt64.ofNat ((value % (2 ^ 64 : Int)).toNat)

/-- `Ptrofs.add` for the pinned 64-bit target. -/
def add (left right : Offset) : Offset :=
  left + right

/-- `Offset.ofInt 0` is `Offset.zero`. -/
@[simp]
theorem ofInt_zero :
    ofInt 0 = zero := by
  rfl

/-- Adding `Offset.zero` on the right leaves an offset unchanged. -/
@[simp]
theorem add_zero (offset : Offset) :
    add offset zero = offset := by
  simp [add, zero]

/-- Adding `Offset.zero` on the left leaves an offset unchanged. -/
@[simp]
theorem zero_add (offset : Offset) :
    add zero offset = offset := by
  simp [add, zero]

end Offset

/--
The six constructors of CompCert 3.18 `Values.val`.

The fixed-width arguments are bit patterns, as in the Clight syntax mirror.
-/
inductive Value where
  | undefined
  | int (bits : UInt32)
  | long (bits : UInt64)
  | float (bits : UInt64)
  | single (bits : UInt32)
  | pointer (block : Block) (offset : Offset)
  deriving DecidableEq

/--
The `size_t`/alignment value form used by Clight `sizeof` and `alignof` on
the pinned LP64 target.
-/
def integer64Value (value : Int) : Value :=
  .long (Offset.ofInt value)

end CertiLean.CompCert.V318.Concrete

/-!
## Concrete fixed-width integer properties

These lemmas connect signed 32-bit array indices and CompCert's 64-bit modular
pointer arithmetic to their mathematical-integer origins.
-/

namespace CertiLean.CompCert.V318.Concrete

/-- A representable nonnegative signed 32-bit index extends without changing. -/
theorem Word32.toLong_signed_ofNat
    {value : Nat}
    (fits : value < 2 ^ 31) :
    Word32.toLong .signed (UInt32.ofNat value) =
      UInt64.ofNat value := by
  apply UInt64.toBitVec_inj.mp
  simp only [Word32.toLong, UInt64.toBitVec_ofBitVec,
    UInt32.toBitVec_ofNat', UInt64.toBitVec_ofNat']
  have fits32 :
      value < 2 ^ 32 := by
    omega
  have msbFalse :
      (BitVec.ofNat 32 value).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt fits32]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msbFalse]
  exact
    BitVec.setWidth_ofNat_of_le_of_lt
      (by omega) fits32

/-- `FixedWord.repr` at 64 bits and the concrete pointer-offset constructor coincide. -/
theorem Word64.repr_eq_offsetOfInt
    (value : Int) :
    (FixedWord.repr value : Word64.Word) = Offset.ofInt value := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [FixedWord.repr, Word64.ofBits, FixedWidth.repr,
    Offset.ofInt]
  apply (Nat.mod_eq_of_lt ?_).symm
  apply (Int.toNat_lt _).mpr
  · exact Int.emod_lt_of_pos value (by decide)
  · exact Int.emod_nonneg value (by decide)

/-- Nonnegative integer casts agree with direct natural-number construction. -/
theorem Offset.ofInt_natCast
    (value : Nat) :
    Offset.ofInt (Int.ofNat value) =
      UInt64.ofNat value := by
  have pow64 : (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) := (Int.natCast_pow 2 64).symm
  have castMod : Int.ofNat value % (2 ^ 64 : Int) = ((value % 2 ^ 64 : Nat) : Int) := by
    rw [pow64]
    exact (Int.natCast_emod value (2 ^ 64)).symm
  apply UInt64.toNat.inj
  show (UInt64.ofNat ((Int.ofNat value % (2 ^ 64 : Int)).toNat)).toNat = (UInt64.ofNat value).toNat
  rw [castMod, Int.toNat_natCast, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod]

/--
The multiplication used by concrete pointer addition matches multiplication
before conversion to the 64-bit modular offset.
-/
theorem Word64.mul_repr_signedIndex
    (size : Int)
    {index : Nat}
    (fits : index < 2 ^ 31) :
    FixedWord.mul (FixedWord.repr size : Word64.Word)
        (Word32.toLong .signed (UInt32.ofNat index)) =
      Offset.ofInt (size * Int.ofNat index) := by
  rw [Word32.toLong_signed_ofNat fits]
  rw [Word64.repr_eq_offsetOfInt]
  change
    UInt64.ofInt size * UInt64.ofNat index =
      UInt64.ofInt (size * Int.ofNat index)
  rw [← Offset.ofInt_natCast index]
  change
    UInt64.ofInt size * UInt64.ofInt (Int.ofNat index) =
      UInt64.ofInt (size * Int.ofNat index)
  exact (UInt64.ofInt_mul size (Int.ofNat index)).symm

/--
The multiplication used by long-index pointer addition agrees with scaling
the natural-number index before conversion to the modular pointer offset.
-/
theorem Word64.mul_repr_nat
    (size : Int)
    (index : Nat) :
    FixedWord.mul (FixedWord.repr size : Word64.Word) (UInt64.ofNat index) =
      Offset.ofInt (size * Int.ofNat index) := by
  rw [Word64.repr_eq_offsetOfInt]
  change
    UInt64.ofInt size * UInt64.ofNat index =
      UInt64.ofInt (size * Int.ofNat index)
  rw [← Offset.ofInt_natCast index]
  change
    UInt64.ofInt size * UInt64.ofInt (Int.ofNat index) =
      UInt64.ofInt (size * Int.ofNat index)
  exact (UInt64.ofInt_mul size (Int.ofNat index)).symm

/-- Multiplication of natural words agrees with conversion after multiplication. -/
theorem Word64.mul_ofNat
    (left right : Nat) :
    FixedWord.mul (UInt64.ofNat left) (UInt64.ofNat right) =
      UInt64.ofNat (left * right) := by
  apply UInt64.toBitVec_inj.mp
  simp [FixedWord.mul, Word64.ofBits, FixedWidth.mul]

/-- Addition of natural words agrees with conversion after addition. -/
theorem Word64.add_ofNat
    (left right : Nat) :
    FixedWord.add (UInt64.ofNat left) (UInt64.ofNat right) =
      UInt64.ofNat (left + right) := by
  apply UInt64.toBitVec_inj.mp
  simp [FixedWord.add, Word64.ofBits, FixedWidth.add]

/-- Unsigned conversion of a natural 64-bit word to 32 bits keeps its low word. -/
theorem Word64.toInt_i32_unsigned_ofNat
    (value : Nat) :
    Word64.toInt .i32 .unsigned (UInt64.ofNat value) =
      UInt32.ofNat value := by
  simp [Word64.toInt, Word64.lowWord]

end CertiLean.CompCert.V318.Concrete

/-!
## Concrete pointer-offset properties

These lemmas expose when the concrete LP64 modular offset representation is
equal to its originating mathematical integer without wraparound.
-/

namespace CertiLean.CompCert.V318.Concrete

/--
An LP64 offset constructed from a nonnegative integer below `2^64` converts
back to that exact integer.
-/
theorem Offset.intOfNat_toNat_ofInt
    {value : Int}
    (nonnegative : 0 ≤ value)
    (belowModulus : value < 2 ^ 64) :
    Int.ofNat (Offset.ofInt value).toNat = value := by
  rw [Offset.ofInt, UInt64.toNat_ofNat']
  rw [Int.emod_eq_of_lt nonnegative belowModulus]
  rw [Nat.mod_eq_of_lt]
  · exact Int.toNat_of_nonneg nonnegative
  · have valueNatBelow :
        value.toNat < 2 ^ 64 := by
      omega
    exact valueNatBelow

end CertiLean.CompCert.V318.Concrete

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas (`eq_<n>`) of the definition below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.FixedWidth.shiftRight?
