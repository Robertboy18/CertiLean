/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CompCert4Lean.Cfrontend.Cop
import CertiLean.CompCert.V318.Concrete.Cop
import CertiLeanAsm.Words

/-!
# Values: our Clight values as CompCert4Lean's

`val` maps every value of our Clight semantics to CompCert4Lean's value, constructor for
constructor: the bits of `int` and `long` values through `Translate.int32` and `Translate.int64`,
of `float` and `single` values through `Translate.float` and `Translate.single`, and a pointer's
block through `Translate.ident` and its offset through `Ptrofs.repr` of its unsigned value.
`Translate.ident` is injective (`ident_injective`), so distinct blocks stay distinct, and so is
`val` (`val_injective`).

For every word, the integer conversions of our casts are CompCert4Lean's: `Word32.cast` is
`cast_int_int`, `Word32.toLong` is `cast_int_long`, `Word64.lowWord` is `Int64.loword`, and
`Word64.toInt` is `cast_int_int` after `Int.repr (Int64.unsigned ·)`; `FixedWord.equal` is `Int.eq`
and `FixedWord.equal` is `Int64.eq`.
These are the integer conversions of `sem_cast`. `comparison` maps our six comparisons to
CompCert4Lean's, constructor for constructor.
-/

namespace CertiLean.Values

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Lib
open CompCert4Lean.Cfrontend.Cop (cast_int_int cast_int_long)
open Translate (int32 int64 intsize signedness)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)

/-- Values, constructor for constructor. -/
def val : Value → CompCert4Lean.Common.Values.val
  | .undefined => .Vundef
  | .int b => .Vint (int32 b)
  | .long b => .Vlong (int64 b)
  | .float b => .Vfloat (Translate.float b)
  | .single b => .Vsingle (Translate.single b)
  | .pointer b o =>
      .Vptr (Translate.ident b) (Integers.Ptrofs.repr (Z.of_nat o.toNat))

/-- A pointer offset is the 64-bit word of its bits. -/
theorem offset_word (o : Offset) :
    Integers.Ptrofs.repr (Z.of_nat o.toNat) =
      Words.word o.toBitVec := rfl

/-- Distinct blocks have distinct CompCert4Lean identifiers. -/
theorem ident_injective : Function.Injective Translate.ident := by
  intro a b h
  induction a generalizing b with
  | one => cases b <;> first | rfl | cases h
  | bit0 p ih => cases b <;> first | cases h | (injection h with h; exact congrArg _ (ih h))
  | bit1 p ih => cases b <;> first | cases h | (injection h with h; exact congrArg _ (ih h))

theorem int32_zero : int32 Word32.zero = Integers.Int.zero := rfl

theorem int32_one : int32 Word32.one = Integers.Int.one := rfl


/-- `Translate.int32` is injective. -/
theorem int32_injective : Function.Injective int32 := fun _ _ h =>
  UInt32.toBitVec_inj.mp (Words.word_injective (Integers.WordCore.ext_of_val_eq
    (congrArg Integers.WordCore.Word.val h)))

/-- `val` is injective: distinct values of ours are distinct values of CompCert4Lean. -/
theorem val_injective : Function.Injective val := by
  intro a b h
  cases a <;> cases b <;> (try injection h)
  case undefined.undefined => rfl
  case int.int x y e => exact congrArg _ (int32_injective e)
  case long.long x y e =>
    exact congrArg _ (UInt64.toBitVec_inj.mp (Words.word_injective (Integers.WordCore.ext_of_val_eq
      (congrArg Integers.WordCore.Word.val e))))
  case float.float x y e =>
    exact congrArg _ (UInt64.toBitVec_inj.mp (Words.word_injective (Integers.WordCore.ext_of_val_eq
      (congrArg (fun f : Floats.float => f.bits.toNat) e))))
  case single.single x y e =>
    exact congrArg _ (UInt32.toBitVec_inj.mp (Words.word_injective (Integers.WordCore.ext_of_val_eq
      (congrArg (fun f : Floats.float32 => f.bits.toNat) e))))
  case pointer.pointer x o y o' e e' =>
    rw [ident_injective e, UInt64.toBitVec_inj.mp (Words.word_injective
      (Integers.WordCore.ext_of_val_eq (congrArg Integers.WordCore.Word.val e')))]

/-- `Int.eq` on the words of `a` and `b` is `FixedWord.equal a b`. -/
theorem eq_int32 (a b : UInt32) :
    Integers.Int.eq (int32 a) (int32 b) = FixedWord.equal a b :=
  Words.eq_word a.toBitVec b.toBitVec

/-- `Int64.eq` on the words of `a` and `b` is `FixedWord.equal a b`. -/
theorem eq_int64 (a b : UInt64) :
    Integers.Int64.eq (int64 a) (int64 b) = FixedWord.equal a b :=
  Words.eq_word a.toBitVec b.toBitVec

/-- `Int.eq` of the word of `a` with zero is `FixedWord.equal a Word32.zero`. -/
theorem eq_int32_zero (a : UInt32) :
    Integers.Int.eq (int32 a) Integers.Int.zero = FixedWord.equal a Word32.zero :=
  eq_int32 a Word32.zero

/-- `Int64.eq` of the word of `a` with zero is `FixedWord.equal a Word64.zero`. -/
theorem eq_int64_zero (a : UInt64) :
    Integers.Int64.eq (int64 a) Integers.Int64.zero = FixedWord.equal a Word64.zero :=
  eq_int64 a Word64.zero

/-- `cast_int_int` on the word of `a` is the word of `Word32.cast a`, at every size and
signedness. -/
theorem int32_cast (sz : Clight.IntSize) (sg : Clight.Signedness) (a : UInt32) :
    int32 (Word32.cast sz sg a) = cast_int_int (intsize sz) (signedness sg) (int32 a) := by
  cases sz <;> cases sg
  · exact Words.word_sign_ext 7 a.toBitVec
  · exact Words.word_zero_ext 8 a.toBitVec
  · exact Words.word_sign_ext 15 a.toBitVec
  · exact Words.word_zero_ext 16 a.toBitVec
  · rfl
  · rfl
  all_goals
    show _ = if Integers.Int.eq (int32 a) Integers.Int.zero
      then _ else _
    rw [← int32_zero, eq_int32]
    cases h : FixedWord.equal a Word32.zero <;> simp only [Word32.cast, h] <;> rfl

/-- `cast_int_long` on the word of `a` is the word of `Word32.toLong a`, at every signedness. -/
theorem int64_toLong (sg : Clight.Signedness) (a : UInt32) :
    int64 (Word32.toLong sg a) = cast_int_long (signedness sg) (int32 a) := by
  cases sg
  · exact Words.word_signExtend a.toBitVec
  · exact Words.word_setWidth a.toBitVec

/-- `Int64.loword` on the word of `a` is the word of `Word64.lowWord a`. -/
theorem int32_lowWord (a : UInt64) : int32 (Word64.lowWord a) = Integers.Int64.loword (int64 a) :=
  Words.word_setWidth a.toBitVec

/-- The long-to-int conversion of `sem_cast` on the word of `a` is the word of `Word64.toInt a`,
at every size and signedness. -/
theorem int32_toInt (sz : Clight.IntSize) (sg : Clight.Signedness) (a : UInt64) :
    int32 (Word64.toInt sz sg a) = cast_int_int (intsize sz) (signedness sg)
      (Integers.Int.repr (Integers.Int64.unsigned (int64 a))) := by
  rw [Word64.toInt, int32_cast, int32_lowWord]
  rfl

/-- Our six comparisons as CompCert4Lean's, constructor for constructor. -/
def comparison : Scalar.Comparison → Integers.comparison
  | .equal => .Ceq
  | .notEqual => .Cne
  | .less => .Clt
  | .lessEqual => .Cle
  | .greater => .Cgt
  | .greaterEqual => .Cge

end CertiLean.Values
