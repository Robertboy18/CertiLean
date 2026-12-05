/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/Values.v, lib/Integers.v, cfrontend/Cop.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Clight

/-!
# Concrete CompCert 3.18 values

The value representation of `clightModel`: the six constructors of `Values.val`,
fixed-width integers on `BitVec` with the guarded operations of `Cop.v`, raw-bit
IEEE binary32 and binary64 floats, and the facts linking signed array indices and
modular pointer offsets to their mathematical values.
-/

/-!
## Concrete CompCert 3.18 fixed-width integers

This module mirrors the executable integer operations used by pinned
CompCert 3.18 `lib/Integers.v` and the guarded C operations in
`cfrontend/Cop.v`. The generic layer operates directly on `BitVec`, whose
unsigned and two's-complement interpretations match CompCert's `unsigned`,
`signed`, and `repr` operations.

The `Word32` and `Word64` layers retain the exact bit-pattern types carried by
the repository's Clight syntax. Division and remainder expose the two
undefined signed cases explicitly, and shifts reject an amount outside the
width before applying modular bit-vector operations.
-/

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318

/- Width-parametric operations shared by CompCert's 32- and 64-bit words. -/
namespace FixedWidth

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

def zero (width : Nat) : Word width :=
  repr width 0

def minusOne (width : Nat) : Word width :=
  repr width (-1)

/-- The least signed integer represented at a nonzero word width. -/
def minSigned (width : Nat) : Int :=
  -(2 ^ (width - 1))

def equal {width : Nat} (left right : Word width) : Bool :=
  left == right

def signedLess {width : Nat} (left right : Word width) : Bool :=
  left.slt right

def signedLessEqual {width : Nat} (left right : Word width) : Bool :=
  left.sle right

def unsignedLess {width : Nat} (left right : Word width) : Bool :=
  left.ult right

def unsignedLessEqual {width : Nat} (left right : Word width) : Bool :=
  left.ule right

def neg {width : Nat} (value : Word width) : Word width :=
  -value

def add {width : Nat} (left right : Word width) : Word width :=
  left + right

def sub {width : Nat} (left right : Word width) : Word width :=
  left - right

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

def bitAnd {width : Nat} (left right : Word width) : Word width :=
  left &&& right

def bitOr {width : Nat} (left right : Word width) : Word width :=
  left ||| right

def bitXor {width : Nat} (left right : Word width) : Word width :=
  left ^^^ right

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

/- CompCert's 32-bit `Int` module, represented by exact bit patterns. -/
namespace Word32

abbrev Word :=
  UInt32

def ofBits (value : BitVec 32) : Word :=
  UInt32.ofBitVec value

def repr (value : Int) : Word :=
  ofBits (FixedWidth.repr 32 value)

def unsigned (value : Word) : Nat :=
  FixedWidth.unsigned value.toBitVec

def signed (value : Word) : Int :=
  FixedWidth.signed value.toBitVec

def zero : Word :=
  repr 0

def one : Word :=
  repr 1

def equal (left right : Word) : Bool :=
  FixedWidth.equal left.toBitVec right.toBitVec

def signedLess (left right : Word) : Bool :=
  FixedWidth.signedLess left.toBitVec right.toBitVec

def signedLessEqual (left right : Word) : Bool :=
  FixedWidth.signedLessEqual left.toBitVec right.toBitVec

def unsignedLess (left right : Word) : Bool :=
  FixedWidth.unsignedLess left.toBitVec right.toBitVec

def unsignedLessEqual (left right : Word) : Bool :=
  FixedWidth.unsignedLessEqual left.toBitVec right.toBitVec

def neg (value : Word) : Word :=
  ofBits (FixedWidth.neg value.toBitVec)

def add (left right : Word) : Word :=
  ofBits (FixedWidth.add left.toBitVec right.toBitVec)

def sub (left right : Word) : Word :=
  ofBits (FixedWidth.sub left.toBitVec right.toBitVec)

def mul (left right : Word) : Word :=
  ofBits (FixedWidth.mul left.toBitVec right.toBitVec)

def div?
    (signedness : Clight.Signedness)
    (left right : Word) :
    Option Word :=
  (FixedWidth.div? signedness left.toBitVec right.toBitVec).map ofBits

def rem?
    (signedness : Clight.Signedness)
    (left right : Word) :
    Option Word :=
  (FixedWidth.rem? signedness left.toBitVec right.toBitVec).map ofBits

def bitAnd (left right : Word) : Word :=
  ofBits (FixedWidth.bitAnd left.toBitVec right.toBitVec)

def bitOr (left right : Word) : Word :=
  ofBits (FixedWidth.bitOr left.toBitVec right.toBitVec)

def bitXor (left right : Word) : Word :=
  ofBits (FixedWidth.bitXor left.toBitVec right.toBitVec)

def bitNot (value : Word) : Word :=
  ofBits (FixedWidth.bitNot value.toBitVec)

/-- Checked shift with a 32-bit right operand. -/
def shiftLeft (value amount : Word) : Option Word :=
  (FixedWidth.shiftLeft? value.toBitVec (unsigned amount)).map ofBits

/-- Checked shift with a 64-bit right operand. -/
def shiftLeftLong (value : Word) (amount : UInt64) : Option Word :=
  (FixedWidth.shiftLeft? value.toBitVec amount.toNat).map ofBits

/-- Checked right shift with a 32-bit right operand. -/
def shiftRight
    (signedness : Clight.Signedness)
    (value amount : Word) :
    Option Word :=
  (FixedWidth.shiftRight? signedness value.toBitVec (unsigned amount)).map
    ofBits

/-- Checked right shift with a 64-bit right operand. -/
def shiftRightLong
    (signedness : Clight.Signedness)
    (value : Word)
    (amount : UInt64) :
    Option Word :=
  (FixedWidth.shiftRight? signedness value.toBitVec amount.toNat).map ofBits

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
      if equal value zero then zero else one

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

@[simp]
theorem cast_i32
    (signedness : Clight.Signedness)
    (value : Word) :
    cast .i32 signedness value = value := by
  cases signedness <;> rfl

@[simp]
theorem cast_bool_zero
    (signedness : Clight.Signedness) :
    cast .ibool signedness zero = zero := by
  cases signedness <;> rfl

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

@[simp]
theorem equal_self
    (value : Word) :
    equal value value = true := by
  simp [equal, FixedWidth.equal]

end LawfulBEqFirst

@[simp]
theorem equal_one_zero :
    equal one zero = false := by
  decide

/-- Sign extension to a width at least the original one, truncated back, is the identity. -/
theorem _root_.BitVec.setWidth_signExtend_of_le {w v : Nat} (x : BitVec w) (h : w ≤ v) :
    (x.signExtend v).setWidth w = x := by
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getElem_signExtend, show i < v by omega, hi]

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
        cases equalEquation : equal value zero <;>
        simp [cast, equalEquation]

end Word32

/- CompCert's 64-bit `Int64` module, represented by exact bit patterns. -/
namespace Word64

abbrev Word :=
  UInt64

def ofBits (value : BitVec 64) : Word :=
  UInt64.ofBitVec value

def repr (value : Int) : Word :=
  ofBits (FixedWidth.repr 64 value)

def unsigned (value : Word) : Nat :=
  FixedWidth.unsigned value.toBitVec

def signed (value : Word) : Int :=
  FixedWidth.signed value.toBitVec

def zero : Word :=
  repr 0

def one : Word :=
  repr 1

def equal (left right : Word) : Bool :=
  FixedWidth.equal left.toBitVec right.toBitVec

def signedLess (left right : Word) : Bool :=
  FixedWidth.signedLess left.toBitVec right.toBitVec

def signedLessEqual (left right : Word) : Bool :=
  FixedWidth.signedLessEqual left.toBitVec right.toBitVec

def unsignedLess (left right : Word) : Bool :=
  FixedWidth.unsignedLess left.toBitVec right.toBitVec

def unsignedLessEqual (left right : Word) : Bool :=
  FixedWidth.unsignedLessEqual left.toBitVec right.toBitVec

def neg (value : Word) : Word :=
  ofBits (FixedWidth.neg value.toBitVec)

def add (left right : Word) : Word :=
  ofBits (FixedWidth.add left.toBitVec right.toBitVec)

def sub (left right : Word) : Word :=
  ofBits (FixedWidth.sub left.toBitVec right.toBitVec)

def mul (left right : Word) : Word :=
  ofBits (FixedWidth.mul left.toBitVec right.toBitVec)

def div?
    (signedness : Clight.Signedness)
    (left right : Word) :
    Option Word :=
  (FixedWidth.div? signedness left.toBitVec right.toBitVec).map ofBits

def rem?
    (signedness : Clight.Signedness)
    (left right : Word) :
    Option Word :=
  (FixedWidth.rem? signedness left.toBitVec right.toBitVec).map ofBits

def bitAnd (left right : Word) : Word :=
  ofBits (FixedWidth.bitAnd left.toBitVec right.toBitVec)

def bitOr (left right : Word) : Word :=
  ofBits (FixedWidth.bitOr left.toBitVec right.toBitVec)

def bitXor (left right : Word) : Word :=
  ofBits (FixedWidth.bitXor left.toBitVec right.toBitVec)

def bitNot (value : Word) : Word :=
  ofBits (FixedWidth.bitNot value.toBitVec)

/-- Checked shift with a 32-bit right operand. -/
def shiftLeftInt (value : Word) (amount : UInt32) : Option Word :=
  (FixedWidth.shiftLeft? value.toBitVec amount.toNat).map ofBits

/-- Checked shift with a 64-bit right operand. -/
def shiftLeft (value amount : Word) : Option Word :=
  (FixedWidth.shiftLeft? value.toBitVec (unsigned amount)).map ofBits

/-- Checked right shift with a 32-bit right operand. -/
def shiftRightInt
    (signedness : Clight.Signedness)
    (value : Word)
    (amount : UInt32) :
    Option Word :=
  (FixedWidth.shiftRight? signedness value.toBitVec amount.toNat).map ofBits

/-- Checked right shift with a 64-bit right operand. -/
def shiftRight
    (signedness : Clight.Signedness)
    (value amount : Word) :
    Option Word :=
  (FixedWidth.shiftRight? signedness value.toBitVec (unsigned amount)).map
    ofBits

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

end LeanCodegen.CompCert.V318.Concrete

/-!
## Concrete CompCert 3.18 floating-point operations

This module supplies the IEEE binary32 and binary64 operations used by pinned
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

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318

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

/- Exact IEEE binary64 operations with CompCert x86-64 NaN handling. -/
namespace Binary64

/-- A binary64 bit pattern: CompCert's `Float.to_bits` gives an `Int64.int`, a `Word64` word. -/
abbrev Word := Word64.Word

def signMask : Word :=
  0x8000000000000000

def exponentMask : Word :=
  0x7ff0000000000000

def fractionMask : Word :=
  0x000fffffffffffff

def quietMask : Word :=
  0x0008000000000000

def magnitudeMask : Word :=
  0x7fffffffffffffff

/-- Pinned x86-64 `Archi.default_nan_64`, after quieting. -/
def defaultNaN : Word :=
  0xfff8000000000000

def positiveZero : Word :=
  0

def isNaN (value : Word) : Bool :=
  decide
    ((value &&& exponentMask) = exponentMask ∧
      (value &&& fractionMask) ≠ 0)

def quietNaN (value : Word) : Word :=
  value ||| quietMask

def model (value : Word) : Float.Model :=
  Float.Model.ofBits value

def neg (value : Word) : Word :=
  value ^^^ signMask

def abs (value : Word) : Word :=
  value &&& magnitudeMask

def binary
    (operation : Float.Model → Float.Model → Float.Model)
    (left right : Word) :
    Word :=
  if isNaN left then
    quietNaN left
  else if isNaN right then
    quietNaN right
  else
    let result := operation (model left) (model right)
    if result.isNaN then defaultNaN else result.toBits

def add (left right : Word) : Word :=
  binary Float.Model.add left right

def sub (left right : Word) : Word :=
  binary Float.Model.sub left right

def mul (left right : Word) : Word :=
  binary Float.Model.mul left right

def div (left right : Word) : Word :=
  binary Float.Model.div left right

def equal (left right : Word) : Bool :=
  Float.Model.beq (model left) (model right)

def notEqual (left right : Word) : Bool :=
  !(equal left right)

def less (left right : Word) : Bool :=
  Float.Model.lt (model left) (model right)

def lessEqual (left right : Word) : Bool :=
  Float.Model.le (model left) (model right)

def greater (left right : Word) : Bool :=
  less right left

def greaterEqual (left right : Word) : Bool :=
  lessEqual right left

/-- C truth conversion: both signed zeros are false and NaNs are true. -/
def truth (value : Word) : Bool :=
  notEqual value positiveZero

def ofWord32
    (signedness : Clight.Signedness)
    (value : UInt32) :
    Word :=
  match signedness with
  | .signed =>
      (Float.Model.ofInt (Word32.signed value)).toBits
  | .unsigned =>
      (Float.Model.ofNat (Word32.unsigned value)).toBits

def ofWord64
    (signedness : Clight.Signedness)
    (value : UInt64) :
    Word :=
  match signedness with
  | .signed =>
      (Float.Model.ofInt (Word64.signed value)).toBits
  | .unsigned =>
      (Float.Model.ofNat (Word64.unsigned value)).toBits

def toWord32
    (signedness : Clight.Signedness)
    (value : Word) :
    Option UInt32 :=
  let bounds :=
    match signedness with
    | .signed => (-(2 ^ 31), 2 ^ 31 - 1)
    | .unsigned => (0, 2 ^ 32 - 1)
  (floatToIntInRange bounds.1 bounds.2 (model value).unpack).map Word32.repr

def toWord64
    (signedness : Clight.Signedness)
    (value : Word) :
    Option UInt64 :=
  let bounds :=
    match signedness with
    | .signed => (-(2 ^ 63), 2 ^ 63 - 1)
    | .unsigned => (0, 2 ^ 64 - 1)
  (floatToIntInRange bounds.1 bounds.2 (model value).unpack).map Word64.repr

end Binary64

/- Exact IEEE binary32 operations with CompCert x86-64 NaN handling. -/
namespace Binary32

def signMask : Word32.Word :=
  0x80000000

def exponentMask : Word32.Word :=
  0x7f800000

def fractionMask : Word32.Word :=
  0x007fffff

def quietMask : Word32.Word :=
  0x00400000

/-- Pinned x86-64 `Archi.default_nan_32`, after quieting. -/
def defaultNaN : Word32.Word :=
  0xffc00000

def positiveZero : Word32.Word :=
  0

def isNaN (value : Word32.Word) : Bool :=
  decide
    ((value &&& exponentMask) = exponentMask ∧
      (value &&& fractionMask) ≠ 0)

def quietNaN (value : Word32.Word) : Word32.Word :=
  value ||| quietMask

def model (value : Word32.Word) : Float32.Model :=
  Float32.Model.ofBits value

def neg (value : Word32.Word) : Word32.Word :=
  value ^^^ signMask

def binary
    (operation : Float32.Model → Float32.Model → Float32.Model)
    (left right : Word32.Word) :
    Word32.Word :=
  if isNaN left then
    quietNaN left
  else if isNaN right then
    quietNaN right
  else
    let result := operation (model left) (model right)
    if result.isNaN then defaultNaN else result.toBits

def add (left right : Word32.Word) : Word32.Word :=
  binary Float32.Model.add left right

def sub (left right : Word32.Word) : Word32.Word :=
  binary Float32.Model.sub left right

def mul (left right : Word32.Word) : Word32.Word :=
  binary Float32.Model.mul left right

def div (left right : Word32.Word) : Word32.Word :=
  binary Float32.Model.div left right

def equal (left right : Word32.Word) : Bool :=
  Float32.Model.beq (model left) (model right)

def notEqual (left right : Word32.Word) : Bool :=
  !(equal left right)

def less (left right : Word32.Word) : Bool :=
  Float32.Model.lt (model left) (model right)

def lessEqual (left right : Word32.Word) : Bool :=
  Float32.Model.le (model left) (model right)

def greater (left right : Word32.Word) : Bool :=
  less right left

def greaterEqual (left right : Word32.Word) : Bool :=
  lessEqual right left

/-- C truth conversion: both signed zeros are false and NaNs are true. -/
def truth (value : Word32.Word) : Bool :=
  notEqual value positiveZero

def ofWord32
    (signedness : Clight.Signedness)
    (value : UInt32) :
    Word32.Word :=
  match signedness with
  | .signed =>
      (Float32.Model.ofInt (Word32.signed value)).toBits
  | .unsigned =>
      (Float32.Model.ofNat (Word32.unsigned value)).toBits

def ofWord64
    (signedness : Clight.Signedness)
    (value : UInt64) :
    Word32.Word :=
  match signedness with
  | .signed =>
      (Float32.Model.ofInt (Word64.signed value)).toBits
  | .unsigned =>
      (Float32.Model.ofNat (Word64.unsigned value)).toBits

def toWord32
    (signedness : Clight.Signedness)
    (value : Word32.Word) :
    Option UInt32 :=
  let bounds :=
    match signedness with
    | .signed => (-(2 ^ 31), 2 ^ 31 - 1)
    | .unsigned => (0, 2 ^ 32 - 1)
  (floatToIntInRange bounds.1 bounds.2 (model value).unpack).map Word32.repr

def toWord64
    (signedness : Clight.Signedness)
    (value : Word32.Word) :
    Option UInt64 :=
  let bounds :=
    match signedness with
    | .signed => (-(2 ^ 63), 2 ^ 63 - 1)
    | .unsigned => (0, 2 ^ 64 - 1)
  (floatToIntInRange bounds.1 bounds.2 (model value).unpack).map Word64.repr

end Binary32

namespace Binary64

/--
CompCert `Float.of_single` on x86-64. A single-precision NaN payload is shifted
by 29 bits into the double payload and made quiet.
-/
def ofSingle (value : Word32.Word) : Word :=
  if Binary32.isNaN value then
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
  if isNaN value then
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

end LeanCodegen.CompCert.V318.Concrete

/-!
## Concrete CompCert 3.18 values

This module fixes the value and pointer-offset representation used by the
concrete LP64 Clight model. The constructors are the six constructors of
CompCert 3.18 `Values.val`; integer and floating values retain their exact bit
patterns, and pointer offsets use 64-bit modular arithmetic.

`Block` reuses the repository's constructor-complete mirror of Rocq
`positive`. The memory module is responsible for maintaining CompCert's
strictly positive, monotonically allocated block range.
-/

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318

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

@[simp]
theorem ofInt_zero :
    ofInt 0 = zero := by
  rfl

@[simp]
theorem add_zero (offset : Offset) :
    add offset zero = offset := by
  simp [add, zero]

@[simp]
theorem zero_add (offset : Offset) :
    add zero offset = offset := by
  simp [add, zero]

end Offset

/--
The six constructors of CompCert 3.18 `Values.val`.

The fixed-width arguments are bit patterns, matching the checked Clight
syntax mirror and the existing Rocq encoder.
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

end LeanCodegen.CompCert.V318.Concrete

/-!
## Concrete fixed-width integer properties

These lemmas connect signed 32-bit array indices and CompCert's 64-bit modular
pointer arithmetic to their mathematical-integer origins.
-/

namespace LeanCodegen.CompCert.V318.Concrete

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

/-- `Word64.repr` and the concrete pointer-offset constructor coincide. -/
theorem Word64.repr_eq_offsetOfInt
    (value : Int) :
    Word64.repr value = Offset.ofInt value := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [Word64.repr, Word64.ofBits, FixedWidth.repr,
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
    Word64.mul (Word64.repr size)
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
    Word64.mul (Word64.repr size) (UInt64.ofNat index) =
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
    Word64.mul (UInt64.ofNat left) (UInt64.ofNat right) =
      UInt64.ofNat (left * right) := by
  apply UInt64.toBitVec_inj.mp
  simp [Word64.mul, Word64.ofBits, FixedWidth.mul]

/-- Addition of natural words agrees with conversion after addition. -/
theorem Word64.add_ofNat
    (left right : Nat) :
    Word64.add (UInt64.ofNat left) (UInt64.ofNat right) =
      UInt64.ofNat (left + right) := by
  apply UInt64.toBitVec_inj.mp
  simp [Word64.add, Word64.ofBits, FixedWidth.add]

/-- Unsigned conversion of a natural 64-bit word to 32 bits keeps its low word. -/
theorem Word64.toInt_i32_unsigned_ofNat
    (value : Nat) :
    Word64.toInt .i32 .unsigned (UInt64.ofNat value) =
      UInt32.ofNat value := by
  simp [Word64.toInt, Word64.lowWord]

end LeanCodegen.CompCert.V318.Concrete

/-!
## Concrete pointer-offset properties

These lemmas expose when the concrete LP64 modular offset representation is
equal to its originating mathematical integer without wraparound.
-/

namespace LeanCodegen.CompCert.V318.Concrete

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

end LeanCodegen.CompCert.V318.Concrete

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas (`eq_<n>`) of the definition below. -/
attribute [local simp] LeanCodegen.CompCert.V318.Concrete.FixedWidth.shiftRight?
