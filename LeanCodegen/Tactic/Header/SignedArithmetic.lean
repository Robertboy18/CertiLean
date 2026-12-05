/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedBitwise

/-!
# `abs`, `div` and `mod` of the signed integer types of `lean.h`

`lean.h` defines `lean_intN_abs`, `lean_intN_div` and `lean_intN_mod` at `N` = 8, 16, 32 and 64
and at `ptrdiff_t` on the bits of the arguments (`SignedHeaderClight.abs`,
`SignedHeaderClight.widened` and `SignedHeaderClight.checked` of
`Runtime.Header.Inline.SignedArithmetic`). For each of the fifteen, `IntN.computes_abs`
(`computes_div`, `computes_mod`) states that this body, run by the concrete model
`Concrete.clightModel program runtime` on the values of the bits of `a b : IntN`, returns the
bits of `IntN.abs a` (of `IntN.div a b`, `IntN.mod a b`), for all `a` and `b`, all distinct
parameter identifiers and distinct temporaries; at `ISize` under the premise
`System.Platform.numBits = 64`, as the theorem of `Int64` at `a.toInt64` and `b.toInt64`
(`ISize.computes_word_of_toInt64`, with `ISize.toInt64_abs`, `ISize.toInt64_div` and the core
`ISize.toInt64_mod`). These are the functions that `lean.h` gives the `@[extern]` declarations
`Int8.abs`, `Int8.div`, `Int8.mod`, ..., `ISize.mod` of `Init.Data.SInt.Basic`, which take
`BitVec.abs`, `BitVec.sdiv` and `BitVec.srem` of the bits.

In CompCert the comparison `(intN_t)a < 0` is the sign bit of the sign extension of `a`
(`BitVec.msb_signExtend`), and the negation of the unsigned word at its promoted type has the low
`N` bits of `-a` (`BitVec.setWidth_neg_of_le`): the body of `abs` runs one statement at a time
(`Checked.abs_run`, at every width) by lemmas over the variable word at `N` < 64
(`Checked.abs_int_exec`, with the casts `Shift.cast_int` and the sizes `Shift.widths` that
`Tactic.Header.SignedShift` shares) and at `int64_t` (`Checked.abs_exec`), so that no step decides
an equation of 32-bit or 64-bit words. The widened division at `N` < 64 is
`Word32.signedDiv?` (`Word64.signedDiv?` at `int32_t`) of the sign extensions, defined because a
sign extension is never the minimum of the wider type (`Division.signExtend_ne_minSigned`), with
the low `N` bits of the quotient (remainder) the signed quotient (remainder) at `N` bits
(`Division.setWidth_sdiv_signExtend`, `Division.setWidth_srem_signExtend`). At `int64_t` the case
`INT64_MIN / -1` is returned before the division, where `BitVec.sdiv` is `INT64_MIN` and
`BitVec.srem` is `0`; there the body runs one statement at a time by the execution lemmas of
`Tactic.Header.Checked`, which are over variable words (its tests with `0`, `INT64_MIN` and `-1`
are instances of `Checked.equal_test` and `Checked.int_test`), and the 64-bit literals enter only
through closed identities of the literals proved over powers of two and the bits
(`Division.longMinimum_value`, `Division.longMinusOne_value`, `Checked.min_minusOne_bits`), so
that no step decides an equation of 64-bit words. `header_signed_abs`, `header_signed_division`
and `header_signed_checked` prove each theorem, and `signed_arithmetic_header_theorems Int8` (and
at `Int16`, `Int32`, `Int64`, `ISize`) generates the three theorems of a type with their
attributes `@[header_row]`, from the tables `signedAbsRows` and `signedDivisionRows` of
`Tactic.Header.Generate.Signed`.

The 15 bodies are entries of the lowering table `UIntHeaderClight.definitions` and the 15 rows are
rows of `Source.Header.rowTable`, generated from the same tables (in `signedBitwiseRows`), so
`lake exe certify` relates a call of `lean_int8_abs` … `lean_isize_mod` to its row.
-/

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. In this module the local instances below find it through `LawfulBEq.toReflBEq` and
the decidable equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

namespace LeanCodegen.Tactic.Header.Division

open LeanCodegen.CompCert.V318

/-- The sign extension to `v` bits of the low `u` bits of the sign extension of `x` to `v` bits
is that sign extension, for `w ≤ u ≤ v`: C's `(wide)(intN_t)a` of a sign-extended `a`. -/
theorem signExtend_setWidth_signExtend {w u v : Nat} (x : BitVec w) (hu : w ≤ u) (hv : u ≤ v) :
    ((x.signExtend v).setWidth u).signExtend v = x.signExtend v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hv, BitVec.toInt_setWidth,
    ← Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 hv), ← BitVec.toInt_eq_toNat_bmod,
    BitVec.toInt_signExtend_of_le (Nat.le_trans hu hv)]
  have pow : (2 : Int) ^ w ≤ 2 ^ u := by exact_mod_cast Nat.pow_le_pow_right (by decide) hu
  have lower := BitVec.le_two_mul_toInt (x := x)
  have upper := BitVec.two_mul_toInt_lt (x := x)
  exact Int.bmod_eq_of_le_mul_two (by push_cast; omega) (by push_cast; omega)

/-- The low `w` bits of the signed quotient of the sign extensions of `x` and `y` to `v ≥ w` bits
are the signed quotient of `x` and `y`. -/
theorem setWidth_sdiv_signExtend {w v : Nat} (h : w ≤ v) (x y : BitVec w) :
    ((x.signExtend v).sdiv (y.signExtend v)).setWidth w = x.sdiv y := by
  apply BitVec.eq_of_toInt_eq
  have dvd : 2 ^ w ∣ 2 ^ v := Nat.pow_dvd_pow 2 h
  rw [BitVec.toInt_setWidth, BitVec.toInt_sdiv, ← Int.bmod_bmod_of_dvd dvd,
    ← BitVec.toInt_eq_toNat_bmod, BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le h,
    BitVec.toInt_signExtend_of_le h, Int.bmod_bmod_of_dvd dvd]

/-- The low `w` bits of the signed remainder of the sign extensions of `x` and `y` to `v ≥ w`
bits are the signed remainder of `x` and `y`. -/
theorem setWidth_srem_signExtend {w v : Nat} (h : w ≤ v) (x y : BitVec w) :
    ((x.signExtend v).srem (y.signExtend v)).setWidth w = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  have dvd : 2 ^ w ∣ 2 ^ v := Nat.pow_dvd_pow 2 h
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd dvd,
    ← BitVec.toInt_eq_toNat_bmod, BitVec.toInt_srem, BitVec.toInt_signExtend_of_le h,
    BitVec.toInt_signExtend_of_le h, ← BitVec.toInt_srem, BitVec.toInt_eq_toNat_bmod (x.srem y),
    Int.bmod_bmod]

/-- A sign extension to `v ≥ w` bits is zero exactly when the word is. -/
theorem signExtend_eq_zero_iff {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    x.signExtend v = 0#v ↔ x = 0#w := by
  rw [← BitVec.signExtend_inj h (x := x) (y := 0#w)]
  have : (0#w).signExtend v = 0#v := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le h]
    simp
  rw [this]

/-- A sign extension to `v > w` bits is never the minimum `FixedWidth.minSigned v` of the wider
type, so CompCert's signed division of sign extensions is defined. -/
theorem signExtend_ne_minSigned {w v : Nat} (h : w < v) (x : BitVec w) :
    x.signExtend v ≠ BitVec.ofInt v (Concrete.FixedWidth.minSigned v) := by
  intro e
  have e := congrArg BitVec.toInt e
  rw [BitVec.toInt_signExtend_of_le (Nat.le_of_lt h)] at e
  simp only [Concrete.FixedWidth.minSigned, BitVec.toInt_ofInt] at e
  have two : (2 : Int) ^ v = 2 ^ (v - 1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  have pow : (2 : Int) ^ w ≤ 2 ^ (v - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have positive : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  rw [Int.bmod_eq_of_le_mul_two (by push_cast; omega) (by push_cast; omega)] at e
  have := BitVec.le_two_mul_toInt (x := x)
  omega

/-- CompCert's signed division of the sign extensions of `x` and a nonzero `y` to `v > w` bits is
defined: the signed quotient. -/
theorem signedDiv?_signExtend {w v : Nat} (h : w < v) (x y : BitVec w) (hy : y ≠ 0#w) :
    Concrete.FixedWidth.signedDiv? (x.signExtend v) (y.signExtend v) =
      some ((x.signExtend v).sdiv (y.signExtend v)) := by
  simp [Concrete.FixedWidth.signedDiv?, Concrete.FixedWidth.signedDiv,
    Concrete.FixedWidth.zero, signExtend_ne_minSigned h, Concrete.FixedWidth.repr,
    signExtend_eq_zero_iff (Nat.le_of_lt h), hy]

/-- CompCert's signed remainder of the sign extensions of `x` and a nonzero `y` to `v > w` bits
is defined: the signed remainder. -/
theorem signedRem?_signExtend {w v : Nat} (h : w < v) (x y : BitVec w) (hy : y ≠ 0#w) :
    Concrete.FixedWidth.signedRem? (x.signExtend v) (y.signExtend v) =
      some ((x.signExtend v).srem (y.signExtend v)) := by
  simp [Concrete.FixedWidth.signedRem?, Concrete.FixedWidth.signedRem,
    Concrete.FixedWidth.zero, signExtend_ne_minSigned h, Concrete.FixedWidth.repr,
    signExtend_eq_zero_iff (Nat.le_of_lt h), hy]

/-- The word of `w` bits with every bit set is `2 ^ w - 1`. -/
theorem allOnes_eq_ofNat (w : Nat) : BitVec.allOnes w = BitVec.ofNat w (2 ^ w - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos)]

/-- At a nonzero width `w`, `-(2 ^ (w - 1) - 1) - 1` is `2 ^ (w - 1)`, the bits of the least signed
word. -/
theorem neg_sub_one_eq_two_pow {w : Nat} (hw : 0 < w) :
    -BitVec.ofNat w (2 ^ (w - 1) - 1) - 1#w = BitVec.ofNat w (2 ^ (w - 1)) := by
  rw [BitVec.neg_eq_not_add, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  have positive := Nat.two_pow_pos (w - 1)
  have lt : 2 ^ (w - 1) < 2 ^ w := by
    rw [← Nat.two_pow_pred_add_two_pow_pred hw]
    exact Nat.lt_add_of_pos_right positive
  rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) lt), Nat.mod_eq_of_lt lt,
    ← Nat.two_pow_pred_add_two_pow_pred hw, Nat.sub_sub, Nat.add_sub_of_le positive,
    Nat.add_sub_cancel]

/-- The value of `-9223372036854775807LL - 1` (`SignedHeaderClight.longMinimum`) is the bits of
`INT64_MIN`. -/
theorem longMinimum_value : Concrete.Word64.sub (Concrete.Word64.neg 9223372036854775807)
    (Concrete.Word32.toLong .signed 1) = 9223372036854775808 := by
  apply UInt64.eq_of_toBitVec_eq
  show -(9223372036854775807#64) - (1#32).signExtend 64 = 9223372036854775808#64
  have one : (1#32).signExtend 64 = 1#64 := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_one (by decide),
      BitVec.toInt_one (by decide)]
  rw [one, ← int64_literals.1, ← int64_literals.2.1]
  exact neg_sub_one_eq_two_pow (by decide)

/-- The value of `-1` at `long` is the bits of `-1`. -/
theorem longMinusOne_value : Concrete.Word32.toLong .signed (Concrete.Word32.neg 1) =
    18446744073709551615 := by
  apply UInt64.eq_of_toBitVec_eq
  show (-1#32).signExtend 64 = 18446744073709551615#64
  have ones : (BitVec.allOnes 32).signExtend 64 = BitVec.allOnes 64 := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_allOnes, BitVec.toInt_allOnes,
      ite_eq_left (by decide), ite_eq_left (by decide)]
  rw [BitVec.neg_one_eq_allOnes, ones, allOnes_eq_ofNat, int64_literals.2.2]

/-- The minimum of the signed 64-bit words is the bits of `INT64_MIN`. -/
theorem minSigned_value : BitVec.ofInt 64 (Concrete.FixedWidth.minSigned 64) =
    9223372036854775808#64 := by
  show BitVec.ofInt 64 (-((2 : Nat) : Int) ^ (64 - 1)) = 9223372036854775808#64
  have self : BitVec.ofNat 64 (2 ^ (64 - 1)) = BitVec.intMin 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_intMin]
  rw [BitVec.ofInt_neg, ← Int.natCast_pow, BitVec.ofInt_natCast, ← int64_literals.2.1, self,
    BitVec.neg_intMin]

/-- `-1` of the 64-bit words is the bits of `-1`. -/
theorem minusOne_value : Concrete.FixedWidth.minusOne 64 = 18446744073709551615#64 := by
  show BitVec.ofInt 64 (-1) = 18446744073709551615#64
  rw [BitVec.ofInt_neg, BitVec.ofInt_ofNat, BitVec.neg_one_eq_allOnes, allOnes_eq_ofNat,
    int64_literals.2.2]

end LeanCodegen.Tactic.Header.Division

namespace LeanCodegen.Tactic.Header.ISize

/-- On 64-bit targets (`System.Platform.numBits = 64`), `ISize.toInt64` commutes with `abs`. -/
theorem toInt64_abs (numBits : System.Platform.numBits = 64) (a : _root_.ISize) :
    a.abs.toInt64 = a.toInt64.abs := by
  apply Int64.toBitVec_inj.mp
  show a.toBitVec.abs.signExtend 64 = (a.toBitVec.signExtend 64).abs
  generalize a.toBitVec = y
  revert y
  generalize System.Platform.numBits = n at numBits ⊢
  subst numBits
  intro y
  simp [BitVec.signExtend_eq]

/-- On 64-bit targets (`System.Platform.numBits = 64`), `ISize.toInt64` commutes with the signed
division (the core library states it under `a ≠ minValue` or `b ≠ -1`). -/
theorem toInt64_div (numBits : System.Platform.numBits = 64) (a b : _root_.ISize) :
    (_root_.ISize.div a b).toInt64 = Int64.div a.toInt64 b.toInt64 := by
  apply Int64.toBitVec_inj.mp
  show (a.toBitVec.sdiv b.toBitVec).signExtend 64 =
    (a.toBitVec.signExtend 64).sdiv (b.toBitVec.signExtend 64)
  generalize a.toBitVec = x
  generalize b.toBitVec = y
  revert x y
  generalize System.Platform.numBits = n at numBits ⊢
  subst numBits
  intro x y
  simp [BitVec.signExtend_eq]

end LeanCodegen.Tactic.Header.ISize

/-- Prove `Computes program runtime (SignedHeaderClight.widened ..) [a, b] v` for `div` or `mod`
at `Int8`, `Int16` or `Int32` at all `a` and `b` (the divisor `b` after the tactic), with the
distinctness of the parameters and of the temporaries (both ways) in the context: the body runs
(`computes_of_execStmt?`), its parameters are casted (`UIntWidth.castedValue`), the zero divisor
returns `0` or the dividend (`Division.signExtend_eq_zero_iff`), and otherwise the operation on the
sign extensions is defined (`Division.signedDiv?_signExtend`, `Division.signedRem?_signExtend`)
with the low bits of the result the result at the width (`Division.setWidth_sdiv_signExtend`,
`Division.setWidth_srem_signExtend`). Its `simp` calls rewrite with `Option.bind_some` by the
step `bindSome` (as `UIntType.computes_add`). -/
macro "header_signed_division " b:term:max : tactic =>
  `(tactic| (
    refine LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, -Option.bind_some, LeanCodegen.Tactic.Header.bindSome,
        LeanCodegen.EmitC.SignedHeaderClight.widened,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction, *])
      (LeanCodegen.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [LeanCodegen.Runtime.Header.Inline.ParametersCasted, header_simp,
        LeanCodegen.EmitC.SignedHeaderClight.widened,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction]
      and_intros <;> first
        | trivial
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
    · intro _ _
      simp [header_simp, -Option.bind_some, LeanCodegen.Tactic.Header.bindSome,
        LeanCodegen.EmitC.SignedHeaderClight.widened,
        LeanCodegen.EmitC.SignedHeaderClight.returnOnZero,
        LeanCodegen.EmitC.SignedHeaderClight.zeroDivisorValue,
        LeanCodegen.EmitC.SignedHeaderClight.lift, LeanCodegen.EmitC.SignedHeaderClight.promoted,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction,
        LeanCodegen.EmitC.BoolHeaderClight.int8Type, LeanCodegen.EmitC.BoolHeaderClight.int16Type,
        LeanCodegen.EmitC.ScalarClight.signedIntType, *,
        LeanCodegen.CompCert.V318.Concrete.FixedWidth.signExtend,
        LeanCodegen.CompCert.V318.Concrete.FixedWidth.zeroExtend,
        LeanCodegen.CompCert.V318.Concrete.Word32.cast,
        LeanCodegen.CompCert.V318.Concrete.Word32.ofBits,
        BitVec.setWidth_signExtend_of_le,
        LeanCodegen.Tactic.Header.Division.signExtend_setWidth_signExtend,
        LeanCodegen.Tactic.Header.Division.signExtend_eq_zero_iff]
      by_cases zero : ($b).toBitVec = 0#_ <;>
        simp [header_simp, -Option.bind_some, LeanCodegen.Tactic.Header.bindSome, zero, *,
          LeanCodegen.Tactic.Header.Division.signedDiv?_signExtend,
          LeanCodegen.Tactic.Header.Division.signedRem?_signExtend,
          LeanCodegen.Tactic.Header.Division.setWidth_sdiv_signExtend,
          LeanCodegen.Tactic.Header.Division.setWidth_srem_signExtend,
          BitVec.setWidth_signExtend_of_le,
          LeanCodegen.Tactic.Header.Division.signExtend_setWidth_signExtend,
          LeanCodegen.CompCert.V318.Concrete.Word32.toLong,
          LeanCodegen.CompCert.V318.Concrete.Word64.ofBits,
          Int8.div, Int16.div, Int32.div, Int8.mod, Int16.mod, Int32.mod, BitVec.sdiv_zero,
          ← UInt32.toBitVec_inj, ← UInt64.toBitVec_inj]))

namespace LeanCodegen.Tactic.Header.Shift

/-! The casts of the concrete model of a 32-bit word to the integer types and the sizes of `int8_t`,
`int16_t` and `int32_t` with their numbers of bits, that the steps of `abs` at these types
(`Checked.abs_int_exec`) and of the shifts (`Tactic.Header.SignedShift`) share. -/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The cast in the concrete model of a 32-bit word `x`, at any integer type, to the integer type of
size `sz` (`_Bool` excluded) and signedness `sg`: the word `Word32.cast sz sg x`. -/
theorem cast_int (x : UInt32) (sz sz' : Clight.IntSize) (sg sg' : Clight.Signedness)
    (a a' : Clight.Attr) (hsz : sz ≠ .ibool) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast (Value.int x) (.int sz' sg' a') (.int sz sg a) memory =
      (some (Value.int (Word32.cast sz sg x)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, hsz, ↓reduceIte]

/-- The sizes `i8`, `i16` and `i32` of `int8_t`, `int16_t` and `int32_t` (and their `unsigned`
types) with their numbers of bits `n`: the size is not `_Bool`, `8 ≤ n ≤ 32`, and the casts of a
32-bit word to the signed and to the unsigned type of the size are the sign and the zero
extensions of its low `n` bits. -/
theorem widths {sz : Clight.IntSize} {n : Nat}
    (hw : (sz = .i8 ∧ n = 8) ∨ (sz = .i16 ∧ n = 16) ∨ (sz = .i32 ∧ n = 32)) :
    sz ≠ .ibool ∧ 8 ≤ n ∧ n ≤ 32 ∧
      (∀ v : UInt32, (Word32.cast sz .signed v).toBitVec = (v.toBitVec.setWidth n).signExtend 32) ∧
      (∀ v : UInt32, (Word32.cast sz .unsigned v).toBitVec = (v.toBitVec.setWidth n).setWidth 32) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨nofun, by decide, by decide, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨nofun, by decide, by decide, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨nofun, by decide, by decide, fun v => ?_, fun v => ?_⟩ <;>
      rw [Word32.cast_i32, BitVec.setWidth_eq]
    · rw [BitVec.signExtend_eq]
    · rw [BitVec.setWidth_eq]


end LeanCodegen.Tactic.Header.Shift

namespace LeanCodegen.Tactic.Header.Checked

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC

section Generic

variable {model : ClightSemantics.Model} {var : Clight.Ident → Clight.CType → Option model.Value}
  {returnType : Clight.CType} {memory : model.Memory}

/-- `s; t` runs `t` from the temporaries that `s` ends normally with. -/
theorem sequence_normal {s t : Clight.Statement} {temps temps' : ClightSemantics.TempEnvironment model}
    (h : execStmt? model var returnType memory s temps = some (.normal temps')) :
    execStmt? model var returnType memory (.sequence s t) temps =
      execStmt? model var returnType memory t temps' := by
  simp only [execStmt?, h]

/-- `s; t` returns `v` when `s` returns `v`. -/
theorem sequence_returned {s t : Clight.Statement} {temps : ClightSemantics.TempEnvironment model}
    {v : model.Value} (h : execStmt? model var returnType memory s temps = some (.returned v)) :
    execStmt? model var returnType memory (.sequence s t) temps = some (.returned v) := by
  simp only [execStmt?, h]

/-- `if (c) s else t` runs `s` when `c` evaluates to a value that is true at the type of `c`. -/
theorem ifThenElse_true {c : Clight.Expr} {s t : Clight.Statement}
    {temps : ClightSemantics.TempEnvironment model} {v : model.Value}
    (hc : evalExpr? model var temps memory c = some v)
    (hb : model.boolValue v c.typeOf memory = some true) :
    execStmt? model var returnType memory (.ifThenElse c s t) temps =
      execStmt? model var returnType memory s temps := by
  simp only [execStmt?, hc, hb]

/-- `if (c) s else t` runs `t` when `c` evaluates to a value that is false at the type of `c`. -/
theorem ifThenElse_false {c : Clight.Expr} {s t : Clight.Statement}
    {temps : ClightSemantics.TempEnvironment model} {v : model.Value}
    (hc : evalExpr? model var temps memory c = some v)
    (hb : model.boolValue v c.typeOf memory = some false) :
    execStmt? model var returnType memory (.ifThenElse c s t) temps =
      execStmt? model var returnType memory t temps := by
  simp only [execStmt?, hc, hb]

end Generic

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second lhs rhs flag : Clight.Ident}

/-- The `int` words `1` and `0` differ, at their bit `0` (no decision on 32-bit words). -/
theorem int_one_ne_zero : BitVec.ofInt 32 1 ≠ BitVec.ofInt 32 0 := by
  intro h
  have := congrArg (BitVec.getLsbD · 0) h
  rw [BitVec.ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat] at this
  exact Bool.noConfusion this

/-- The `int` word `1` is true. -/
theorem boolValue_one (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).boolValue (Value.int ⟨BitVec.ofInt 32 1⟩)
      UIntHeaderClight.intType memory = some true :=
  (Scalar.boolValue_int (Memory.scalarContext program.composites) (type := UIntHeaderClight.intType)
    rfl _ memory).trans (by
      simp only [header_simp, beq_eq_false_iff_ne.2 int_one_ne_zero, Bool.not_false])

/-- The `int` word `0` is false. -/
theorem boolValue_zero (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).boolValue (Value.int ⟨BitVec.ofInt 32 0⟩)
      UIntHeaderClight.intType memory = some false :=
  (Scalar.boolValue_int (Memory.scalarContext program.composites) (type := UIntHeaderClight.intType)
    rfl _ memory).trans (by simp only [header_simp, beq_self_eq_true, Bool.not_true])

/-- The `int` value `intValue 0` of the concrete model is false. -/
theorem boolValue_intZero (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).boolValue ((clightModel program runtime).intValue 0)
      UIntHeaderClight.intType memory = some false :=
  (Scalar.boolValue_int (Memory.scalarContext program.composites) (type := UIntHeaderClight.intType)
    rfl _ memory).trans (by simp only [header_simp, UInt32.toBitVec_zero, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.not_true])

/-- `x == y` at `long` is the `int` word `1` when `x = y`. -/
theorem equal_long_true (x y : UInt64) (h : x = y) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr)
      (Value.long y) (.long .signed Clight.noAttr) memory =
      (some (Value.int ⟨BitVec.ofInt 32 1⟩) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, Option.map_some, beq_iff_eq.2 (congrArg UInt64.toBitVec h), ↓reduceIte]

/-- `x == y` at `long` is the `int` word `0` when `x ≠ y`. -/
theorem equal_long_false (x y : UInt64) (h : x ≠ y) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr)
      (Value.long y) (.long .signed Clight.noAttr) memory =
      (some (Value.int ⟨BitVec.ofInt 32 0⟩) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, Option.map_some,
    beq_eq_false_iff_ne.2 (fun e => h (UInt64.toBitVec_inj.1 e)), Bool.false_eq_true, ↓reduceIte]

/-- `x == w` of a `long` word `x` and an `int` word `w` compares `x` with the sign extension of
`w`. -/
theorem equal_int (x : UInt64) (w : Word32.Word) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr)
      (Value.int w) UIntHeaderClight.intType memory =
    (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr)
      (Value.long (Word32.toLong .signed w)) (.long .signed Clight.noAttr) memory := by
  simp only [header_simp]

/-- The cast of the `int` word `1` to `_Bool` is `1`. -/
theorem boolCast_one (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast (Value.int ⟨BitVec.ofInt 32 1⟩) UIntHeaderClight.intType
      ScalarClight.boolType memory =
      (some (Value.int ⟨BitVec.ofInt 32 1⟩) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, ScalarClight.boolType, ↓reduceIte,
    beq_eq_false_iff_ne.2 int_one_ne_zero, Bool.not_false]

/-- The cast of the `int` word `0` to `_Bool` is `0`. -/
theorem boolCast_zero (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast (Value.int ⟨BitVec.ofInt 32 0⟩) UIntHeaderClight.intType
      ScalarClight.boolType memory =
      (some (Value.int ⟨BitVec.ofInt 32 0⟩) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, ScalarClight.boolType, ↓reduceIte, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true]

/-- `SignedHeaderClight.longMinimum`, `-9223372036854775807LL - 1`, evaluates to the `long` word
`INT64_MIN` (`Division.longMinimum_value`). -/
theorem longMinimum_eval (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) :
    evalExpr? (clightModel program runtime) var temps memory SignedHeaderClight.longMinimum =
      (some (Value.long 9223372036854775808) : Option (clightModel program runtime).Value) := by
  simp only [SignedHeaderClight.longMinimum, evalExpr?, Clight.Expr.typeOf, header_simp,
    bindSome]
  exact congrArg (fun w => some (Value.long w)) Division.longMinimum_value

/-- The `int` comparison `lhs == e` of the `long` temporary `lhs` that reads `x` and an expression
`e` of type `t` that evaluates to `v`: the comparison of `x` at `long` with `v` at `t`, over the
variable words and values, so that no step of it computes on a literal. The tests of
`SignedHeaderClight.checked` with the constants `0`, `INT64_MIN` and `-1` are its instances
(`int_test`, `zero_test`, `minimum_test`, `minusOne_test`). -/
theorem equal_test (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) {e : Clight.Expr} {t : Clight.CType} {x : UInt64}
    {v : (clightModel program runtime).Value}
    (hl : temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value))
    (he : evalExpr? (clightModel program runtime) var temps memory e = some v) (ht : e.typeOf = t) :
    evalExpr? (clightModel program runtime) var temps memory
      (.binary .equal (.tempVariable lhs (.long .signed Clight.noAttr)) e UIntHeaderClight.intType) =
      (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr) v t
        memory := by
  simp only [evalExpr?, hl, he, ht]
  rfl

/-- `equal_test` at an `int` expression `e` that evaluates to the word `w` whose sign extension is
the `long` word `m`: the comparison of the `long` words `x` and `m` (`equal_int`), over the
variable words. -/
theorem int_test (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) {e : Clight.Expr} {x m : UInt64}
    {w : Word32.Word}
    (hl : temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value))
    (he : evalExpr? (clightModel program runtime) var temps memory e = some (Value.int w))
    (ht : e.typeOf = UIntHeaderClight.intType) (hw : Word32.toLong .signed w = m) :
    evalExpr? (clightModel program runtime) var temps memory
      (.binary .equal (.tempVariable lhs (.long .signed Clight.noAttr)) e UIntHeaderClight.intType) =
      (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr)
        (Value.long m) (.long .signed Clight.noAttr) memory := by
  rw [equal_test var temps memory hl he ht, equal_int, hw]

/-- The `int` comparison `rhs == 0` of the `long` temporary `rhs` that reads `y`: the comparison
of the `long` words `y` and `0` (`int_test` at `toLong_signed_zero`). -/
theorem zero_test (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) (y : UInt64)
    (hr : temps rhs = (some (Value.long y) : Option (clightModel program runtime).Value)) :
    evalExpr? (clightModel program runtime) var temps memory
      (.binary .equal (.tempVariable rhs (.long .signed Clight.noAttr))
        (.constInt 0 UIntHeaderClight.intType) UIntHeaderClight.intType) =
      (clightModel program runtime).binary .equal (Value.long y) (.long .signed Clight.noAttr)
        (Value.long 0) (.long .signed Clight.noAttr) memory :=
  int_test var temps memory hr (by simp only [evalExpr?]; rfl) rfl toLong_signed_zero

/-- The `int` comparison `lhs == INT64_MIN` of the `long` temporary `lhs` that reads `x`:
`equal_test` at `longMinimum_eval`. -/
theorem minimum_test (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) (x : UInt64)
    (hl : temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value)) :
    evalExpr? (clightModel program runtime) var temps memory
      (.binary .equal (.tempVariable lhs (.long .signed Clight.noAttr)) SignedHeaderClight.longMinimum
        UIntHeaderClight.intType) =
      (clightModel program runtime).binary .equal (Value.long x) (.long .signed Clight.noAttr)
        (Value.long 9223372036854775808) (.long .signed Clight.noAttr) memory :=
  equal_test var temps memory hl (longMinimum_eval var temps memory) rfl

/-- The `int` comparison `rhs == -1` of the `long` temporary `rhs` that reads `y`: the comparison
of the `long` words `y` and `-1` (`int_test` at `Division.longMinusOne_value`). -/
theorem minusOne_test (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) (y : UInt64)
    (hr : temps rhs = (some (Value.long y) : Option (clightModel program runtime).Value)) :
    evalExpr? (clightModel program runtime) var temps memory
      (.binary .equal (.tempVariable rhs (.long .signed Clight.noAttr))
        (.unary .neg (.constInt 1 UIntHeaderClight.intType) UIntHeaderClight.intType)
        UIntHeaderClight.intType) =
      (clightModel program runtime).binary .equal (Value.long y) (.long .signed Clight.noAttr)
        (Value.long 18446744073709551615) (.long .signed Clight.noAttr) memory := by
  have neg : (clightModel program runtime).unary .neg ((clightModel program runtime).intValue 1)
      UIntHeaderClight.intType memory = some (Value.int (Word32.neg 1)) := by
    simp only [header_simp]
  exact int_test var temps memory hr
    (by simp only [evalExpr?, Clight.Expr.typeOf, bindSome, neg]; rfl) rfl
    Division.longMinusOne_value

/-- The casts of a `long` word to `unsigned long`, of an `unsigned long` word to itself and of an
`unsigned long` word to `long` keep the word. -/
theorem cast_steps (x : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast (Value.long x) (.long .signed Clight.noAttr)
        ScalarClight.uint64Type memory = (some (Value.long x) : Option (clightModel program runtime).Value) ∧
    (clightModel program runtime).cast (Value.long x) ScalarClight.uint64Type
        ScalarClight.uint64Type memory = (some (Value.long x) : Option (clightModel program runtime).Value) ∧
    (clightModel program runtime).cast (Value.long x) ScalarClight.uint64Type
        (.long .signed Clight.noAttr) memory = (some (Value.long x) : Option (clightModel program runtime).Value) :=
  ⟨by simp only [header_simp], by simp only [header_simp], by simp only [header_simp]⟩

/-- `FixedWidth.signedDiv?` and `FixedWidth.signedRem?` of the `long` words `x` and `y` are defined
when `y` is not `0` and not the pair `INT64_MIN`, `-1` (`Division.minSigned_value`,
`Division.minusOne_value`), without deciding an equation of 64-bit words. -/
theorem signed_defined (x y : UInt64) (hy : y ≠ 0)
    (h : ¬ (x = 9223372036854775808 ∧ y = 18446744073709551615)) :
    FixedWidth.signedDiv? x.toBitVec y.toBitVec = some (x.toBitVec.sdiv y.toBitVec) ∧
    FixedWidth.signedRem? x.toBitVec y.toBitVec = some (x.toBitVec.srem y.toBitVec) := by
  have zero : ¬ (y.toBitVec = FixedWidth.zero 64) := by
    show ¬ (y.toBitVec = BitVec.ofInt 64 0)
    rw [BitVec.ofInt_ofNat]
    exact fun e => hy (UInt64.toBitVec_inj.1 (e.trans UInt64.toBitVec_zero.symm))
  have pair : ¬ (x.toBitVec = FixedWidth.repr 64 (FixedWidth.minSigned 64) ∧
      y.toBitVec = FixedWidth.minusOne 64) := by
    rw [show FixedWidth.repr 64 (FixedWidth.minSigned 64) = 9223372036854775808#64 from
      Division.minSigned_value, Division.minusOne_value]
    exact fun e => h ⟨UInt64.toBitVec_inj.1 (e.1.trans (UInt64.toBitVec_ofNat _).symm),
      UInt64.toBitVec_inj.1 (e.2.trans (UInt64.toBitVec_ofNat _).symm)⟩
  unfold FixedWidth.signedDiv? FixedWidth.signedRem?
  rw [ite_eq_right zero, ite_eq_right pair, ite_eq_right zero, ite_eq_right pair]
  exact ⟨rfl, rfl⟩

/-- The bits of `INT64_MIN` and of `-1` as the bits of `BitVec.intMin 64` and `-1#64`. -/
theorem min_minusOne_bits :
    (9223372036854775808 : UInt64).toBitVec = BitVec.intMin 64 ∧
      (18446744073709551615 : UInt64).toBitVec = -1#64 := by
  refine ⟨?_, ?_⟩
  · rw [UInt64.toBitVec_ofNat]
    apply BitVec.eq_of_toNat_eq
    rewrite [BitVec.toNat_ofNat, BitVec.toNat_intMin]
    exact congrArg (· % 2 ^ 64) Division.int64_literals.2.1.symm
  · rewrite [UInt64.toBitVec_ofNat, BitVec.neg_one_eq_allOnes, Division.allOnes_eq_ofNat]
    exact congrArg (BitVec.ofNat 64) Division.int64_literals.2.2.symm

/-- `x.srem (-1)` is `0`: the remainder of the absolute values by `1` (`BitVec.umod_one`). -/
theorem srem_minusOne (x : BitVec 64) : x.srem (-1#64) = 0#64 := by
  have msb : (-1#64).msb = true := by
    rw [BitVec.neg_one_eq_allOnes]; exact BitVec.msb_allOnes (by decide)
  rw [BitVec.srem_eq, msb]
  cases x.msb <;> simp only [BitVec.neg_neg, BitVec.umod_one, BitVec.neg_zero]

/-- The words of `Int64.div a b` and `Int64.mod a b`: at `b = 0`, `0` and `a`
(`Int64.div_zero`, `Int64.mod_zero`); at `INT64_MIN` and `-1`, `INT64_MIN` and `0`
(`BitVec.intMin_sdiv_neg_one`, `srem_minusOne`); otherwise the words of the signed quotient and
remainder of the bits. -/
theorem div_mod_words (a b : Int64) :
    (b.toUInt64 = 0 → (a.div b).toUInt64 = 0 ∧ (a.mod b).toUInt64 = a.toUInt64) ∧
    (a.toUInt64 = 9223372036854775808 → b.toUInt64 = 18446744073709551615 →
      (a.div b).toUInt64 = 9223372036854775808 ∧ (a.mod b).toUInt64 = 0) ∧
    (a.div b).toUInt64 = Word64.ofBits (a.toUInt64.toBitVec.sdiv b.toUInt64.toBitVec) ∧
    (a.mod b).toUInt64 = Word64.ofBits (a.toUInt64.toBitVec.srem b.toUInt64.toBitVec) := by
  refine ⟨fun hb => ?_, fun ha hb => ?_, rfl, rfl⟩
  · have zero : b = 0 := Int64.toBitVec_inj.1 ((congrArg UInt64.toBitVec hb).trans
      (UInt64.toBitVec_zero.trans Int64.toBitVec_zero.symm))
    rw [zero]
    refine ⟨UInt64.toBitVec_inj.1 ?_, ?_⟩
    · show (a / 0).toBitVec = (0 : UInt64).toBitVec
      rw [Int64.div_zero, Int64.toBitVec_zero, UInt64.toBitVec_zero]
    · show (a % 0).toUInt64 = a.toUInt64
      rw [Int64.mod_zero]
  · refine ⟨UInt64.toBitVec_inj.1 ?_, UInt64.toBitVec_inj.1 ?_⟩
    · show a.toUInt64.toBitVec.sdiv b.toUInt64.toBitVec = _
      rw [ha, hb, min_minusOne_bits.1, min_minusOne_bits.2, BitVec.intMin_sdiv_neg_one]
    · show a.toUInt64.toBitVec.srem b.toUInt64.toBitVec = _
      rw [hb, min_minusOne_bits.2, srem_minusOne, UInt64.toBitVec_zero]

/-- The first two statements of `SignedHeaderClight.checked`: `lhs` and `rhs` take the `long`
casts of the `unsigned long` parameters, which keep the words `x` and `y` (`cast_steps`). -/
theorem checked_reads (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (x y : UInt64)
    (hx : var first ScalarClight.uint64Type = (some (Value.long x) : Option (clightModel program runtime).Value))
    (hy : var second ScalarClight.uint64Type = (some (Value.long y) : Option (clightModel program runtime).Value))
    (returnType : Clight.CType) (memory : (clightModel program runtime).Memory)
    (rest : Clight.Statement)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    execStmt? (clightModel program runtime) var returnType memory
      (.sequence (.setTemp lhs (.cast (.variable first ScalarClight.uint64Type) (.long .signed Clight.noAttr)))
        (.sequence (.setTemp rhs (.cast (.variable second ScalarClight.uint64Type)
          (.long .signed Clight.noAttr))) rest)) temps =
      execStmt? (clightModel program runtime) var returnType memory rest
        ((temps.set lhs (Value.long x)).set rhs (Value.long y)) := by
  simp only [execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [hx, hy]
  unfold Option.map Option.bind
  dsimp only
  rw [(cast_steps x memory).2.2]
  dsimp only
  rw [(cast_steps y memory).2.2]

/-- The reads of `lhs`, `rhs` and `flag` after the body sets `lhs`, `rhs` and then `flag`, for
distinct `lhs`, `rhs` and `flag`. -/
theorem checked_temps (hlr : lhs ≠ rhs) (hlf : lhs ≠ flag) (hrf : rhs ≠ flag)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x y w : (clightModel program runtime).Value) :
    (temps.set lhs x).set rhs y lhs = some x ∧ (temps.set lhs x).set rhs y rhs = some y ∧
      ((temps.set lhs x).set rhs y).set flag w lhs = some x ∧
      ((temps.set lhs x).set rhs y).set flag w rhs = some y ∧
      ((temps.set lhs x).set rhs y).set flag w flag = some w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (if lhs = rhs then some y else if lhs = lhs then some x else temps lhs) = some x
    rw [ite_eq_right hlr, ite_eq_left rfl]
  · show (if rhs = rhs then some y else _) = some y
    rw [ite_eq_left rfl]
  · show (if lhs = flag then some w else if lhs = rhs then some y else
      if lhs = lhs then some x else temps lhs) = some x
    rw [ite_eq_right hlf, ite_eq_right hlr, ite_eq_left rfl]
  · show (if rhs = flag then some w else if rhs = rhs then some y else _) = some y
    rw [ite_eq_right hrf, ite_eq_left rfl]
  · show (if flag = flag then some w else _) = some w
    rw [ite_eq_left rfl]

section Steps

variable {model : ClightSemantics.Model} {var : Clight.Ident → Clight.CType → Option model.Value}
  {returnType : Clight.CType} {memory : model.Memory}

/-- `skip` ends normally with the same temporaries. -/
theorem skip_normal (temps : ClightSemantics.TempEnvironment model) :
    execStmt? model var returnType memory .skip temps = some (.normal temps) := by
  simp only [execStmt?]

/-- A temporary evaluates to its value in the temporaries. -/
theorem temp_eval (temps : ClightSemantics.TempEnvironment model) (x : Clight.Ident) (t : Clight.CType) :
    evalExpr? model var temps memory (.tempVariable x t) = temps x := by
  simp only [evalExpr?]

/-- An `int` constant evaluates to the model's value of its word. -/
theorem const_eval (temps : ClightSemantics.TempEnvironment model) (n : Word32.Word) (t : Clight.CType) :
    evalExpr? model var temps memory (.constInt n t) = some (model.intValue n) := by
  simp only [evalExpr?]

/-- A temporary set to `v` reads `v`. -/
theorem set_self (temps : ClightSemantics.TempEnvironment model) (x : Clight.Ident) (v : model.Value) :
    temps.set x v x = some v := by
  show (if x = x then some v else temps x) = some v
  rw [ite_eq_left rfl]

/-- `x = e` ends normally with `x` set to the value of `e`. -/
theorem setTemp_some {x : Clight.Ident} {e : Clight.Expr} {temps : ClightSemantics.TempEnvironment model}
    {v : model.Value} (h : evalExpr? model var temps memory e = some v) :
    execStmt? model var returnType memory (.setTemp x e) temps = some (.normal (temps.set x v)) := by
  simp only [execStmt?, h, Option.map_some]

/-- `(t) e` evaluates to the cast `w` of the value of `e`. -/
theorem cast_some {e : Clight.Expr} {t : Clight.CType} {temps : ClightSemantics.TempEnvironment model}
    {v w : model.Value} (h : evalExpr? model var temps memory e = some v)
    (hc : model.cast v e.typeOf t memory = some w) :
    evalExpr? model var temps memory (.cast e t) = some w := by
  simp only [evalExpr?, h, bindSome, hc]

/-- `return e` returns the cast `w` of the value of `e` to the return type. -/
theorem return_some {e : Clight.Expr} {temps : ClightSemantics.TempEnvironment model}
    {v w : model.Value} (h : evalExpr? model var temps memory e = some v)
    (hc : model.cast v e.typeOf returnType memory = some w) :
    execStmt? model var returnType memory (.return (some e)) temps = some (.returned w) := by
  simp only [execStmt?, h, bindSome, hc, Option.map_some]

/-- A variable evaluates to the value `var` gives it. -/
theorem var_eval (temps : ClightSemantics.TempEnvironment model) (x : Clight.Ident) (t : Clight.CType) :
    evalExpr? model var temps memory (.variable x t) = var x t := by
  simp only [evalExpr?]

/-- `op e` evaluates to the value `w` of the operation on the value of `e`. -/
theorem unary_some {operation : Clight.UnaryOperation} {e : Clight.Expr} {t : Clight.CType}
    {temps : ClightSemantics.TempEnvironment model} {v w : model.Value}
    (h : evalExpr? model var temps memory e = some v)
    (hu : model.unary operation v e.typeOf memory = some w) :
    evalExpr? model var temps memory (.unary operation e t) = some w := by
  simp only [evalExpr?, h, bindSome, hu]

/-- `l op r` evaluates to the operation on the values of `l` and `r` at their types. -/
theorem binary_eval {operation : Clight.BinaryOperation} {l r : Clight.Expr} {t : Clight.CType}
    {temps : ClightSemantics.TempEnvironment model} {a b : model.Value}
    (hl : evalExpr? model var temps memory l = some a) (hr : evalExpr? model var temps memory r = some b) :
    evalExpr? model var temps memory (.binary operation l r t) =
      model.binary operation a l.typeOf b r.typeOf memory := by
  simp only [evalExpr?, hl, hr]

end Steps

/-- The cast of the `int` value `0` to `unsigned long` is the `long` word `0`. -/
theorem cast_intZero (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast ((clightModel program runtime).intValue 0) UIntHeaderClight.intType
      ScalarClight.uint64Type memory = (some (Value.long 0) : Option (clightModel program runtime).Value) := by
  simp only [header_simp]

/-- `x / y` and `x % y` at `long` are the words of the signed quotient and remainder of the bits
when `y` is not `0` and the pair is not `INT64_MIN`, `-1` (`signed_defined`). -/
theorem binary_steps (x y : UInt64) (hy : y ≠ 0) (h : ¬ (x = 9223372036854775808 ∧ y = 18446744073709551615))
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .div (Value.long x) (.long .signed Clight.noAttr) (Value.long y)
        (.long .signed Clight.noAttr) memory = (some (Value.long (Word64.ofBits (x.toBitVec.sdiv y.toBitVec))) :
          Option (clightModel program runtime).Value) ∧
      (clightModel program runtime).binary .mod (Value.long x) (.long .signed Clight.noAttr) (Value.long y)
        (.long .signed Clight.noAttr) memory = (some (Value.long (Word64.ofBits (x.toBitVec.srem y.toBitVec))) :
          Option (clightModel program runtime).Value) := by
  constructor
  · simp only [header_simp, (signed_defined x y hy h).1, Option.map_some]
  · simp only [header_simp, (signed_defined x y hy h).2, Option.map_some]

/-- `return 0` at `unsigned long` returns the word `0`. -/
theorem return_zero (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (.return (some (.constInt 0 UIntHeaderClight.intType))) temps = some (.returned (Value.long 0)) :=
  return_some (const_eval temps 0 _) (cast_intZero memory)

/-- `return (unsigned long)lhs` returns the word `x` of `lhs`. -/
theorem return_lhs (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x : UInt64) (hl : temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (.return (some (.cast (.tempVariable lhs (.long .signed Clight.noAttr)) ScalarClight.uint64Type))) temps =
      some (.returned (Value.long x)) :=
  return_some (cast_some ((temp_eval temps lhs _).trans hl) (cast_steps x memory).1) (cast_steps x memory).2.1

/-- `return (unsigned long)INT64_MIN` returns the word `INT64_MIN` (`longMinimum_eval`). -/
theorem return_minimum (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (.return (some (.cast SignedHeaderClight.longMinimum ScalarClight.uint64Type))) temps =
      some (.returned (Value.long 9223372036854775808)) :=
  return_some (cast_some (longMinimum_eval var temps memory) (cast_steps _ memory).1) (cast_steps _ memory).2.1

/-- `return (unsigned long)(lhs op rhs)` returns `r` when `x op y` at `long` is `r`. -/
theorem return_binary (operation : Clight.BinaryOperation)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x y r : UInt64) (hl : temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value))
    (hr : temps rhs = (some (Value.long y) : Option (clightModel program runtime).Value))
    (h : (clightModel program runtime).binary operation (Value.long x) (.long .signed Clight.noAttr) (Value.long y)
        (.long .signed Clight.noAttr) memory = (some (Value.long r) : Option (clightModel program runtime).Value)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (.return (some (.cast (.binary operation (.tempVariable lhs (.long .signed Clight.noAttr))
        (.tempVariable rhs (.long .signed Clight.noAttr)) (.long .signed Clight.noAttr)) ScalarClight.uint64Type)))
        temps = some (.returned (Value.long r)) := by
  have hb : evalExpr? (clightModel program runtime) var temps memory
      (.binary operation (.tempVariable lhs (.long .signed Clight.noAttr))
        (.tempVariable rhs (.long .signed Clight.noAttr)) (.long .signed Clight.noAttr)) =
      (some (Value.long r) : Option (clightModel program runtime).Value) := by
    simp only [evalExpr?, Clight.Expr.typeOf, hl, hr, h]
  exact return_some (cast_some hb (cast_steps r memory).1) (cast_steps r memory).2.1

/-- `SignedHeaderClight.returnOnZero` at a `rhs` that reads `0` returns the value of its
`return`. -/
theorem zero_return (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (value : Clight.Expr) (rest : Clight.Statement) (v : (clightModel program runtime).Value)
    (hr : temps rhs = (some (Value.long 0) : Option (clightModel program runtime).Value))
    (h : execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory (.return (some value)) temps =
      some (.returned v)) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (.sequence (SignedHeaderClight.returnOnZero (.long .signed Clight.noAttr) rhs value) rest) temps =
      some (.returned v) :=
  sequence_returned ((ifThenElse_true ((zero_test var temps memory 0 hr).trans (equal_long_true 0 0 rfl memory))
    (boolValue_one memory)).trans h)

/-- `SignedHeaderClight.returnOnZero` at a `rhs` that reads a word `y ≠ 0` runs the statements after
it. -/
theorem zero_skip (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (value : Clight.Expr) (rest : Clight.Statement) (y : UInt64)
    (hr : temps rhs = (some (Value.long y) : Option (clightModel program runtime).Value)) (hy : y ≠ 0) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (.sequence (SignedHeaderClight.returnOnZero (.long .signed Clight.noAttr) rhs value) rest) temps =
      execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory rest temps :=
  sequence_normal ((ifThenElse_false ((zero_test var temps memory y hr).trans (equal_long_false y 0 hy memory))
    (boolValue_zero memory)).trans (skip_normal temps))

/-- The overflow test of `SignedHeaderClight.checked`,
`if (lhs == INT64_MIN) flag = (_Bool)(rhs == -1); else flag = 0; if (flag) return overflow;`:
when the words `x` and `y` of `lhs` and `rhs` are not the pair `INT64_MIN`, `-1`, the statements
after it run from the temporaries with `flag` set; at the pair, it returns what
`return overflow` returns. Each step is one lemma over the variable words. -/
theorem flag_steps (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x y : UInt64) (overflow : Clight.Expr) (rest : Clight.Statement)
    (hl : temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value))
    (hr : temps rhs = (some (Value.long y) : Option (clightModel program runtime).Value)) :
    (¬ (x = 9223372036854775808 ∧ y = 18446744073709551615) → ∃ w,
      execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
        (.sequence (.sequence
          (.ifThenElse (.binary .equal (.tempVariable lhs (.long .signed Clight.noAttr))
              SignedHeaderClight.longMinimum UIntHeaderClight.intType)
            (.setTemp flag (.cast (.binary .equal (.tempVariable rhs (.long .signed Clight.noAttr))
              (.unary .neg (.constInt 1 UIntHeaderClight.intType) UIntHeaderClight.intType)
              UIntHeaderClight.intType) ScalarClight.boolType))
            (.setTemp flag (.constInt 0 UIntHeaderClight.intType)))
          (.ifThenElse (.tempVariable flag UIntHeaderClight.intType) (.return (some overflow)) .skip)) rest) temps =
        execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory rest (temps.set flag w)) ∧
    (x = 9223372036854775808 → y = 18446744073709551615 → ∀ v,
      (∀ temps', execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
        (.return (some overflow)) temps' = some (.returned v)) →
      execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
        (.sequence (.sequence
          (.ifThenElse (.binary .equal (.tempVariable lhs (.long .signed Clight.noAttr))
              SignedHeaderClight.longMinimum UIntHeaderClight.intType)
            (.setTemp flag (.cast (.binary .equal (.tempVariable rhs (.long .signed Clight.noAttr))
              (.unary .neg (.constInt 1 UIntHeaderClight.intType) UIntHeaderClight.intType)
              UIntHeaderClight.intType) ScalarClight.boolType))
            (.setTemp flag (.constInt 0 UIntHeaderClight.intType)))
          (.ifThenElse (.tempVariable flag UIntHeaderClight.intType) (.return (some overflow)) .skip)) rest) temps =
        some (.returned v)) := by
  refine ⟨fun h => ?_, fun hx hy v hv => ?_⟩
  · by_cases hx : x = 9223372036854775808
    · have hy : y ≠ 18446744073709551615 := fun e => h ⟨hx, e⟩
      exact ⟨_, sequence_normal ((sequence_normal ((ifThenElse_true
        ((minimum_test var temps memory x hl).trans (equal_long_true x _ hx memory)) (boolValue_one memory)).trans
        (setTemp_some (cast_some ((minusOne_test var temps memory y hr).trans (equal_long_false y _ hy memory))
          (boolCast_zero memory))))).trans
        ((ifThenElse_false ((temp_eval _ flag _).trans (set_self temps flag _)) (boolValue_zero memory)).trans
          (skip_normal _)))⟩
    · exact ⟨_, sequence_normal ((sequence_normal ((ifThenElse_false
        ((minimum_test var temps memory x hl).trans (equal_long_false x _ hx memory)) (boolValue_zero memory)).trans
        (setTemp_some (const_eval temps 0 _)))).trans
        ((ifThenElse_false ((temp_eval _ flag _).trans (set_self temps flag _)) (boolValue_intZero memory)).trans
          (skip_normal _)))⟩
  · exact sequence_returned ((sequence_normal ((ifThenElse_true
      ((minimum_test var temps memory x hl).trans (equal_long_true x _ hx memory)) (boolValue_one memory)).trans
      (setTemp_some (cast_some ((minusOne_test var temps memory y hr).trans (equal_long_true y _ hy memory))
        (boolCast_one memory))))).trans
      ((ifThenElse_true ((temp_eval _ flag _).trans (set_self temps flag _)) (boolValue_one memory)).trans (hv _)))

/-- The body of `SignedHeaderClight.checked operation` on the `long` words `x` and `y` returns `r`:
at `y = 0` the value of `zeroDivisorValue` (`zero_return`), at the pair `INT64_MIN`, `-1` the value
of `overflowValue` (`flag_steps`), and otherwise `x operation y` at `long` (`zero_skip`,
`flag_steps`, `return_binary`). The three cases are hypotheses, discharged at `div` and `mod`. -/
theorem checked_exec (operation : Clight.BinaryOperation) (distinct : first ≠ second) (hlr : lhs ≠ rhs)
    (hlf : lhs ≠ flag) (hrf : rhs ≠ flag) (x y r : UInt64)
    (zero : y = 0 → ∀ var memory (temps : ClightSemantics.TempEnvironment (clightModel program runtime)),
      temps lhs = (some (Value.long x) : Option (clightModel program runtime).Value) →
      execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
        (.return (some (SignedHeaderClight.zeroDivisorValue operation (.long .signed Clight.noAttr)
          UIntHeaderClight.Width.uint64 lhs))) temps = some (.returned (Value.long r)))
    (overflow : x = 9223372036854775808 → y = 18446744073709551615 →
      ∀ var memory (temps : ClightSemantics.TempEnvironment (clightModel program runtime)),
      execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
        (.return (some (SignedHeaderClight.overflowValue operation))) temps = some (.returned (Value.long r)))
    (defined : y ≠ 0 → ¬ (x = 9223372036854775808 ∧ y = 18446744073709551615) →
      ∀ memory, (clightModel program runtime).binary operation (Value.long x) (.long .signed Clight.noAttr)
        (Value.long y) (.long .signed Clight.noAttr) memory =
        (some (Value.long r) : Option (clightModel program runtime).Value)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.checked operation first second lhs rhs flag).parameters
        [Value.long x, Value.long y])
      (SignedHeaderClight.checked operation first second lhs rhs flag).returnType memory
      (SignedHeaderClight.checked operation first second lhs rhs flag).body temps =
      some (.returned (Value.long r)) := by
  intro memory temps
  simp only [SignedHeaderClight.checked, UIntHeaderClight.binaryFunction]
  rw [show UIntHeaderClight.Width.uint64.type = ScalarClight.uint64Type from rfl,
    checked_reads _ x y
      (UIntType.parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
        (Value.long x) (Value.long y))
      (UIntType.parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
        (Value.long x) (Value.long y))]
  obtain ⟨hl, hr, -, -, -⟩ := checked_temps hlr hlf hrf temps (Value.long x) (Value.long y) (Value.long 0)
  by_cases hy : y = 0
  · subst hy
    exact zero_return _ memory _ _ _ _ hr (zero rfl _ memory _ hl)
  rw [zero_skip _ memory _ _ _ y hr hy]
  by_cases ho : x = 9223372036854775808 ∧ y = 18446744073709551615
  · exact (flag_steps _ memory _ x y _ _ hl hr).2 ho.1 ho.2 _ (overflow ho.1 ho.2 _ memory)
  obtain ⟨w, hw⟩ := (flag_steps _ memory _ x y _ _ hl hr).1 ho
  obtain ⟨-, -, hl', hr', -⟩ := checked_temps hlr hlf hrf temps (Value.long x) (Value.long y) w
  rw [hw]
  exact return_binary operation _ memory _ x y r hl' hr' (defined hy ho memory)

/-- The body of `SignedHeaderClight.checked .div` on the bits of `a b : Int64` returns the bits of
`Int64.div a b` (`checked_exec`, `div_mod_words`, `binary_steps`). -/
theorem div_exec (distinct : first ≠ second) (hlr : lhs ≠ rhs) (hlf : lhs ≠ flag) (hrf : rhs ≠ flag)
    (a b : Int64) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.checked .div first second lhs rhs flag).parameters
        [Value.long a.toUInt64, Value.long b.toUInt64])
      (SignedHeaderClight.checked .div first second lhs rhs flag).returnType memory
      (SignedHeaderClight.checked .div first second lhs rhs flag).body temps =
      some (.returned (Value.long (a.div b).toUInt64)) :=
  checked_exec .div distinct hlr hlf hrf a.toUInt64 b.toUInt64 (a.div b).toUInt64
    (fun hy var memory temps _ => by
      rewrite [((div_mod_words a b).1 hy).1]
      exact return_zero var memory temps)
    (fun hx hy var memory temps => by
      rewrite [((div_mod_words a b).2.1 hx hy).1]
      exact return_minimum var memory temps)
    (fun hy ho memory => by
      rewrite [(div_mod_words a b).2.2.1]
      exact (binary_steps _ _ hy ho memory).1)

/-- The body of `SignedHeaderClight.checked .mod` on the bits of `a b : Int64` returns the bits of
`Int64.mod a b` (`checked_exec`, `div_mod_words`, `binary_steps`). -/
theorem mod_exec (distinct : first ≠ second) (hlr : lhs ≠ rhs) (hlf : lhs ≠ flag) (hrf : rhs ≠ flag)
    (a b : Int64) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.checked .mod first second lhs rhs flag).parameters
        [Value.long a.toUInt64, Value.long b.toUInt64])
      (SignedHeaderClight.checked .mod first second lhs rhs flag).returnType memory
      (SignedHeaderClight.checked .mod first second lhs rhs flag).body temps =
      some (.returned (Value.long (a.mod b).toUInt64)) :=
  checked_exec .mod distinct hlr hlf hrf a.toUInt64 b.toUInt64 (a.mod b).toUInt64
    (fun hy var memory temps hl => by
      rewrite [((div_mod_words a b).1 hy).2]
      exact return_lhs var memory temps _ hl)
    (fun hx hy var memory temps => by
      rewrite [((div_mod_words a b).2.1 hx hy).2]
      exact return_zero var memory temps)
    (fun hy ho memory => by
      rewrite [(div_mod_words a b).2.2.2]
      exact (binary_steps _ _ hy ho memory).2)

variable {temporary : Clight.Ident}

/-- The read of the one parameter `first` of a type `τ` that `scalarTypeBEq` accepts. -/
theorem parameter_read {V : Type} (τ : Clight.CType) (hτ : scalarTypeBEq τ τ = true) (x : V) :
    parameterValue? [(first, τ)] [x] first τ = some x := by
  simp only [parameterValue?, hτ, ↓reduceIte]

/-- The read of the one parameter `first` of type `unsigned long` (`parameter_read`). -/
theorem single_read (x : (clightModel program runtime).Value) :
    parameterValue? [(first, ScalarClight.uint64Type)] [x] first ScalarClight.uint64Type = some x :=
  parameter_read _ rfl x

/-- `Word64.signedLess x 0` is the sign bit of `x`. -/
theorem signedLess_zero (x : UInt64) : Word64.signedLess x 0 = x.toBitVec.msb := by
  unfold Word64.signedLess FixedWidth.signedLess
  rw [UInt64.toBitVec_zero, BitVec.slt_zero_eq_msb]

/-- `x < 0` of a `long` word `x` and the `int` value `0` is the `int` word `1` when the sign bit of
`x` is set. -/
theorem less_zero_true (x : UInt64) (h : x.toBitVec.msb = true) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .less (Value.long x) (.long .signed Clight.noAttr)
      ((clightModel program runtime).intValue 0) UIntHeaderClight.intType memory =
      (some (Value.int ⟨BitVec.ofInt 32 1⟩) : Option (clightModel program runtime).Value) := by
  rw [show (clightModel program runtime).intValue 0 = Value.int 0 from rfl]
  simp only [header_simp, Option.map_some, signedLess_zero, h, ↓reduceIte]

/-- `x < 0` of a `long` word `x` and the `int` value `0` is the `int` word `0` when the sign bit of
`x` is clear. -/
theorem less_zero_false (x : UInt64) (h : x.toBitVec.msb = false) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .less (Value.long x) (.long .signed Clight.noAttr)
      ((clightModel program runtime).intValue 0) UIntHeaderClight.intType memory =
      (some (Value.int ⟨BitVec.ofInt 32 0⟩) : Option (clightModel program runtime).Value) := by
  rw [show (clightModel program runtime).intValue 0 = Value.int 0 from rfl]
  simp only [header_simp, Option.map_some, signedLess_zero, h, Bool.false_eq_true, ↓reduceIte]

/-- `-x` of an `unsigned long` word `x` is `Word64.neg x`. -/
theorem neg_long (x : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).unary .neg (Value.long x) ScalarClight.uint64Type memory =
      (some (Value.long (Word64.neg x)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp]

/-- The bits of `Int64.abs a`: the negation of the word of `a` when its sign bit is set, and the
word of `a` when it is clear (`BitVec.abs_eq`). -/
theorem abs_words (a : Int64) :
    (a.toUInt64.toBitVec.msb = true → a.abs.toUInt64 = Word64.neg a.toUInt64) ∧
    (a.toUInt64.toBitVec.msb = false → a.abs.toUInt64 = a.toUInt64) := by
  refine ⟨fun h => UInt64.toBitVec_inj.1 ?_, fun h => UInt64.toBitVec_inj.1 ?_⟩
  · show a.toBitVec.abs = -a.toBitVec
    rw [BitVec.abs_eq, ite_eq_left (show a.toBitVec.msb = true from h)]
  · show a.toBitVec.abs = a.toBitVec
    rw [BitVec.abs_eq, ite_eq_right (fun e : a.toBitVec.msb = true => Bool.false_ne_true (h.symm.trans e))]

/-- The run of the body of `SignedHeaderClight.abs signed width first temporary`, at every signed
type `signed` and width `width`, from the values of its expressions: when the comparison
`(signed)a < 0` evaluates to a value `c` whose truth value is `b`, the negation `(T)(-a)` (at
`b = true`) or the cast `(T)a` (at `b = false`) at the promoted type `T` evaluates to `v`, and the
cast of `v` to the return type is `r`, the body returns `r`. `abs_steps` (at `int64_t`) and
`abs_int_exec` (at `int8_t`, `int16_t` and `int32_t`) give these values one step at a time. -/
theorem abs_run {signed : Clight.CType} {width : UIntHeaderClight.Width}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {memory : (clightModel program runtime).Memory}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {c v r : (clightModel program runtime).Value} (b : Bool)
    (test : evalExpr? (clightModel program runtime) var temps memory
      (.binary .less (.cast (.variable first width.type) signed) (.constInt 0 UIntHeaderClight.intType)
        UIntHeaderClight.intType) = some c)
    (hb : (clightModel program runtime).boolValue c UIntHeaderClight.intType memory = some b)
    (neg : b = true → evalExpr? (clightModel program runtime) var temps memory
      (.cast (.unary .neg (.variable first width.type) width.operationType) width.operationType) = some v)
    (pos : b = false → evalExpr? (clightModel program runtime) var temps memory
      (.cast (.variable first width.type) width.operationType) = some v)
    (ret : (clightModel program runtime).cast v width.operationType width.type memory = some r) :
    execStmt? (clightModel program runtime) var width.type memory
      (SignedHeaderClight.abs signed width first temporary).body temps = some (.returned r) := by
  cases b
  · exact sequence_normal (sequence_normal (skip_normal temps) |>.trans
      ((ifThenElse_false test hb).trans ((sequence_normal (skip_normal temps)).trans
        (setTemp_some (pos rfl))))) |>.trans
      (return_some ((temp_eval _ temporary _).trans (set_self temps temporary _)) ret)
  · exact sequence_normal (sequence_normal (skip_normal temps) |>.trans
      ((ifThenElse_true test hb).trans ((sequence_normal (skip_normal temps)).trans
        (setTemp_some (neg rfl))))) |>.trans
      (return_some ((temp_eval _ temporary _).trans (set_self temps temporary _)) ret)

/-- The body of `SignedHeaderClight.abs` at `int64_t` on a parameter that reads the `unsigned long`
word `x` returns `r`: `Word64.neg x` when the sign bit of `x` is set, `x` when it is clear
(`abs_run`). Each step is one lemma over the variable word. -/
theorem abs_steps (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (x r : UInt64)
    (hx : var first ScalarClight.uint64Type = (some (Value.long x) : Option (clightModel program runtime).Value))
    (neg : x.toBitVec.msb = true → Word64.neg x = r) (pos : x.toBitVec.msb = false → x = r) :
    execStmt? (clightModel program runtime) var ScalarClight.uint64Type memory
      (SignedHeaderClight.abs (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64 first temporary).body
        temps = some (.returned (Value.long r)) := by
  have hv := (var_eval (memory := memory) temps first ScalarClight.uint64Type).trans hx
  have test := binary_eval (operation := .less) (t := UIntHeaderClight.intType)
    (cast_some (t := .long .signed Clight.noAttr) hv (cast_steps x memory).2.2)
    (const_eval temps 0 UIntHeaderClight.intType)
  cases hm : x.toBitVec.msb
  · rw [← pos hm]
    exact abs_run false (test.trans (less_zero_false x hm memory)) (boolValue_zero memory) nofun
      (fun _ => cast_some hv (cast_steps x memory).2.1) (cast_steps x memory).2.1
  · rw [← neg hm]
    exact abs_run true (test.trans (less_zero_true x hm memory)) (boolValue_one memory)
      (fun _ => cast_some (unary_some hv (neg_long x memory)) (cast_steps _ memory).2.1) nofun
      (cast_steps _ memory).2.1

/-- The body of `SignedHeaderClight.abs` at `int64_t` on the bits of `a : Int64` returns the bits of
`Int64.abs a` (`abs_steps`, `abs_words`). -/
theorem abs_exec (a : Int64) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.abs (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64
        first temporary).parameters [Value.long a.toUInt64])
      (SignedHeaderClight.abs (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64 first temporary).returnType
        memory
      (SignedHeaderClight.abs (.long .signed Clight.noAttr) UIntHeaderClight.Width.uint64 first temporary).body temps =
      some (.returned (Value.long a.abs.toUInt64)) := fun memory temps =>
  abs_steps _ memory temps a.toUInt64 _ (single_read _) (fun h => ((abs_words a).1 h).symm)
    (fun h => ((abs_words a).2 h).symm)

/-- `x < 0` of a word `x` at the signed integer type of size `sz` and the `int` value `0`, both at
`int`, is the `int` word `1` when the sign bit of `x` is set. -/
theorem less_int_true (x : UInt32) (sz : Clight.IntSize) (h : x.toBitVec.msb = true)
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .less (Value.int x) (.int sz .signed Clight.noAttr)
      ((clightModel program runtime).intValue 0) UIntHeaderClight.intType memory =
      (some (Value.int ⟨BitVec.ofInt 32 1⟩) : Option (clightModel program runtime).Value) := by
  rw [show (clightModel program runtime).intValue 0 = Value.int 0 from rfl]
  cases sz <;> simp only [header_simp, Word32.cast_i32, Word32.signedLess, FixedWidth.signedLess,
    UInt32.toBitVec_zero, BitVec.slt_zero_eq_msb, h, ↓reduceIte, reduceCtorEq, Option.map_some]

/-- `x < 0` of a word `x` at the signed integer type of size `sz` and the `int` value `0`, both at
`int`, is the `int` word `0` when the sign bit of `x` is clear. -/
theorem less_int_false (x : UInt32) (sz : Clight.IntSize) (h : x.toBitVec.msb = false)
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .less (Value.int x) (.int sz .signed Clight.noAttr)
      ((clightModel program runtime).intValue 0) UIntHeaderClight.intType memory =
      (some (Value.int ⟨BitVec.ofInt 32 0⟩) : Option (clightModel program runtime).Value) := by
  rw [show (clightModel program runtime).intValue 0 = Value.int 0 from rfl]
  cases sz <;> simp only [header_simp, Word32.cast_i32, Word32.signedLess, FixedWidth.signedLess,
    UInt32.toBitVec_zero, BitVec.slt_zero_eq_msb, h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
    Option.map_some]

/-- `-x` of a word `x` at an integer type is `Word32.neg x`. -/
theorem neg_int (x : UInt32) (sz : Clight.IntSize) (sg : Clight.Signedness)
    (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).unary .neg (Value.int x) (.int sz sg Clight.noAttr) memory =
      (some (Value.int (Word32.neg x)) : Option (clightModel program runtime).Value) := by
  cases sz <;> cases sg <;> simp only [header_simp]

/-- The body of `SignedHeaderClight.abs` at `int8_t`, `int16_t` or `int32_t` (`hw`: the size `sz`
of `n` bits), with the promoted type `int` or `unsigned int` (`sgO`), run on the value of its
parameter, the word `x` whose low `n` bits are `A`, returns every word `r` of the bits of `A.abs`
(`abs_run`): the comparison `(intN_t)a < 0` is the sign bit of `A` (`Shift.widths`,
`less_int_true`, `less_int_false`), `-a` is `Word32.neg x` (`neg_int`), and the return casts the
result to `uintN_t`, whose low `n` bits are those of `-A` (`BitVec.setWidth_neg_of_le`) or of `A`.
Each step is one lemma over the variable word. -/
theorem abs_int_exec {sz : Clight.IntSize} {n : Nat}
    (hw : (sz = .i8 ∧ n = 8) ∨ (sz = .i16 ∧ n = 16) ∨ (sz = .i32 ∧ n = 32)) {sgO : Clight.Signedness}
    {P : Clight.CType} {N : UInt32} (x r : UInt32) (A : BitVec n) (hx : x.toBitVec = A.setWidth 32)
    (hr : r.toBitVec = A.abs.setWidth 32) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.abs (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, N⟩ first temporary).parameters
        [Value.int x])
      (SignedHeaderClight.abs (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, N⟩ first temporary).returnType memory
      (SignedHeaderClight.abs (.int sz .signed Clight.noAttr)
        ⟨.int sz .unsigned Clight.noAttr, .int .i32 sgO Clight.noAttr, P, N⟩ first temporary).body temps =
      some (.returned (Value.int r)) := by
  intro memory temps
  obtain ⟨hsz, -, le32, castS, castU⟩ := Shift.widths hw
  have hA : x.toBitVec.setWidth n = A := by
    rw [hx, BitVec.setWidth_setWidth_of_le _ le32, BitVec.setWidth_eq]
  have msb : (Word32.cast sz .signed x).toBitVec.msb = A.msb := by
    rw [castS, hA, BitVec.msb_signExtend]
    by_cases e : n ≥ 32
    · rw [ite_eq_left e, Nat.sub_eq_zero_of_le le32]; rfl
    · rw [ite_eq_right e]; rfl
  have hv := (var_eval (model := clightModel program runtime) (memory := memory) temps first
    (.int sz .unsigned Clight.noAttr)).trans
    (parameter_read (V := (clightModel program runtime).Value) (first := first)
      (.int sz .unsigned Clight.noAttr) (by cases sz <;> rfl) (Value.int x))
  have test := binary_eval (operation := .less) (t := UIntHeaderClight.intType)
    (cast_some (t := .int sz .signed Clight.noAttr) hv
      (Shift.cast_int x sz sz .signed .unsigned Clight.noAttr Clight.noAttr hsz memory))
    (const_eval temps 0 UIntHeaderClight.intType)
  have ret (w : UInt32) :=
    Shift.cast_int (program := program) (runtime := runtime) w sz .i32 .unsigned sgO Clight.noAttr
      Clight.noAttr hsz memory
  cases hm : A.msb
  · have word : Word32.cast sz .unsigned (Word32.cast .i32 sgO x) = r := UInt32.toBitVec_inj.1 (by
      rw [hr, Word32.cast_i32, castU, hA, BitVec.abs_eq,
        ite_eq_right (by rw [hm]; exact Bool.false_ne_true)])
    rw [← word]
    exact abs_run false (test.trans (less_int_false _ sz (msb.trans hm) memory)) (boolValue_zero memory)
      nofun (fun _ => cast_some hv (Shift.cast_int x .i32 sz sgO .unsigned _ _ nofun memory)) (ret _)
  · have word : Word32.cast sz .unsigned (Word32.cast .i32 sgO (Word32.neg x)) = r :=
      UInt32.toBitVec_inj.1 (by
        rw [hr, Word32.cast_i32, castU, BitVec.abs_eq, ite_eq_left hm, ← hA]
        exact congrArg (BitVec.setWidth 32) (BitVec.setWidth_neg_of_le le32))
    rw [← word]
    exact abs_run true (test.trans (less_int_true _ sz (msb.trans hm) memory)) (boolValue_one memory)
      (fun _ => cast_some (unary_some hv (neg_int x sz .unsigned memory))
        (Shift.cast_int _ .i32 .i32 sgO sgO _ _ nofun memory)) nofun (ret _)

end LeanCodegen.Tactic.Header.Checked

/-- Prove `Computes program runtime (SignedHeaderClight.abs ..) [a] v` for `abs` at a signed type
of `lean.h` at all `a`: the body runs (`computes_of_execStmt?`) and its parameter is casted
(`UIntWidth.castedValue`). `header_signed_abs exec` takes the run of the body from the term `exec`:
`Checked.abs_int_exec` at `int8_t`, `int16_t` and `int32_t`, `Checked.abs_exec` at `int64_t`, both
`Checked.abs_run` from one lemma per statement over the variable word. -/
macro "header_signed_abs " exec:term : tactic =>
  `(tactic| (
    refine LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, LeanCodegen.EmitC.SignedHeaderClight.abs])
      (LeanCodegen.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [LeanCodegen.Runtime.Header.Inline.ParametersCasted, header_simp,
        LeanCodegen.EmitC.SignedHeaderClight.abs]
      and_intros <;> first
        | trivial
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
    · exact $exec))

/-- Prove `Computes program runtime (SignedHeaderClight.checked ..) [a, b] v` for `div` or `mod`
at `Int64` at all `a` and `b` (the dividend and the divisor after the tactic), with the
distinctness of the parameters and of the three temporaries (both ways) in the context: the body
runs (`computes_of_execStmt?`), its parameters are casted (`UIntWidth.castedValue`), and it
returns the bits of the result (`Checked.div_exec`, `Checked.mod_exec`: one lemma per statement
over the variable words, in the cases of a zero divisor, of `INT64_MIN` and `-1` and otherwise). -/
macro "header_signed_checked " a:term "," b:term : tactic =>
  `(tactic| (
    refine LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, LeanCodegen.EmitC.SignedHeaderClight.checked,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction, *])
      (LeanCodegen.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [LeanCodegen.Runtime.Header.Inline.ParametersCasted, header_simp,
        LeanCodegen.EmitC.SignedHeaderClight.checked,
        LeanCodegen.EmitC.UIntHeaderClight.binaryFunction]
      and_intros <;> first
        | trivial
        | exact LeanCodegen.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
    · first
        | exact LeanCodegen.Tactic.Header.Checked.div_exec (by assumption) (by assumption)
            (by assumption) (by assumption) $a $b
        | exact LeanCodegen.Tactic.Header.Checked.mod_exec (by assumption) (by assumption)
            (by assumption) (by assumption) $a $b))

namespace LeanCodegen.Tactic.Header.Generate

open Lean Elab Command

/-- The width premise `hw` of `Shift.widths` and the equation `x.toBitVec = (a.toBitVec).setWidth 32`
of the 32-bit word `x` of the bits of a word `a` of the signed type `s` (`UInt8.toBitVec_toUInt32`,
`UInt16.toBitVec_toUInt32`, `BitVec.setWidth_eq`) at `Int8`, `Int16` and `Int32`, whose bits are
passed as an `int` word; `none` at `Int64` and `ISize`. The runs of the bodies of `abs`
(`Checked.abs_int_exec`) and of the shifts (`Shift.shiftRight_exec`, `Shift.shiftLeft_exec`) at
these types take them. -/
def narrowWidth (s : Signed) : MacroM (Option (Term × Term)) := do
  match s.type with
  | "Int8" => pure (some (← `(Or.inl ⟨rfl, rfl⟩), ← `($(mkCIdent ``UInt8.toBitVec_toUInt32) _)))
  | "Int16" => pure (some (← `(Or.inr (Or.inl ⟨rfl, rfl⟩)),
      ← `($(mkCIdent ``UInt16.toBitVec_toUInt32) _)))
  | "Int32" => pure (some (← `(Or.inr (Or.inr ⟨rfl, rfl⟩)),
      ← `(($(mkCIdent ``BitVec.setWidth_eq) _).symm)))
  | _ => pure none

/-- The lemma `ISize.toInt64_abs` (`ISize.toInt64_div` of this module, `ISize.toInt64_mod` of the
core library) of the operation `name`: `ISize.toInt64` commutes with it. -/
def arithmeticToInt64Lemma (name : String) : Ident :=
  if name == "mod" then mkCIdent `ISize.toInt64_mod
  else mkCIdent (.str `LeanCodegen.Tactic.Header.ISize ("toInt64_" ++ name))

/-- The theorem `computes_abs`, `computes_div` or `computes_mod` of the operation `op` of
`signedAbsRows` or `signedDivisionRows` at the signed type `s`: the Clight body
`signedBitwiseBody` (`SignedHeaderClight.abs`, `SignedHeaderClight.widened` or
`SignedHeaderClight.checked`) on the bits of the arguments returns the bits of the Lean function,
by `header_signed_abs`, `header_signed_division` or `header_signed_checked`. At a type of 64-bit
targets (`ISize`) the theorem assumes `System.Platform.numBits = 64` and is that of `Int64` at the
conversions `a.toInt64` and `b.toInt64`, by `ISize.computes_word_of_toInt64` and the lemma
`arithmeticToInt64Lemma` of the operation. -/
def signedArithmeticTheorem (s : Signed) (op : Operation) : MacroM Command := do
  let first := mkIdent `first
  let second := mkIdent `second
  let lhs := mkIdent `lhs
  let rhs := mkIdent `rhs
  let temporary := mkIdent `temporary
  let distinct := mkIdent `distinct
  let distinctTemporaries := mkIdent `distinctTemporaries
  let lhsTemporary := mkIdent `lhsTemporary
  let rhsTemporary := mkIdent `rhsTemporary
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `LeanCodegen.CompCert.V318.Clight.Ident
  let type := mkCIdent (.mkSimple s.type)
  let numBits := mkIdent `numBits
  let computes := mkCIdent `LeanCodegen.Runtime.Header.Inline.Computes
  let program := mkIdent `program
  let runtime := mkIdent `runtime
  let function := s.const op.name
  let symm := mkCIdent ``Ne.symm
  let premise : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← if s.platform then
      pure #[← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64))]
    else pure #[]
  let note := if s.platform then ", when `System.Platform.numBits = 64`" else ""
  let toFixed := s.const ("to" ++ s.fixed.type)
  let fixedTheorem := mkCIdent (`LeanCodegen.Tactic.Header ++ .mkSimple s.fixed.type ++
    .mkSimple ("computes_" ++ op.name))
  let transfer := mkCIdent `LeanCodegen.Tactic.Header.ISize.computes_word_of_toInt64
  let toInt64 := arithmeticToInt64Lemma op.name
  if op.name == "abs" then
    -- The run of the body: `Checked.abs_int_exec` at the width premise and the equation of the
    -- 32-bit word of the bits (`narrowWidth`) of `Int8`, `Int16` and `Int32`, on the bits of `a`
    -- and of `a.abs`; `Checked.abs_exec` at `Int64`.
    let exec ← match ← narrowWidth s with
      | some (hw, word) => `($(mkCIdent ``Checked.abs_int_exec) $hw _ _ ($a).toBitVec $word $word)
      | none => `($(mkCIdent ``Checked.abs_exec) $a)
    signedHeaderCommand s op.name op.symbol
      s!"`lean_{s.symbol}_abs` on the bits of `a` returns the bits of `{s.type}.abs a`{note}."
      ((← modelBinders) ++ #[← `(bracketedBinder| {$first $temporary : $ident})] ++ premise ++
        #[← `(bracketedBinder| ($a : $type))])
      (← `($computes $program $runtime $(← signedBitwiseBody s op #[first, temporary])
        [$(← s.value a)] $(← s.value (← `($function $a)))))
      (← if s.platform then
          `($transfer $numBits (args := [$a]) ($toInt64 $numBits $a)
            ($fixedTheorem ($toFixed $a)))
        else `(by header_signed_abs $exec))
  else
    let checked := s.fixed.wide.isNone
    let names := if checked then #[first, second, lhs, rhs, temporary]
      else #[first, second, lhs, rhs]
    let temporaries ← if checked then
        pure #[← `(bracketedBinder| {$lhs $rhs $temporary : $ident}),
          ← `(bracketedBinder| ($distinctTemporaries : $lhs ≠ $rhs)),
          ← `(bracketedBinder| ($lhsTemporary : $lhs ≠ $temporary)),
          ← `(bracketedBinder| ($rhsTemporary : $rhs ≠ $temporary))]
      else pure #[← `(bracketedBinder| {$lhs $rhs : $ident}),
          ← `(bracketedBinder| ($distinctTemporaries : $lhs ≠ $rhs))]
    let toInt64Arguments : Array Term :=
      if op.name == "mod" then #[a, b] else #[numBits, a, b]
    let proof ← if s.platform then
        `($transfer $numBits (args := [$a, $b]) ($toInt64 $toInt64Arguments*)
          ($fixedTheorem $distinct $distinctTemporaries $lhsTemporary $rhsTemporary
            ($toFixed $a) ($toFixed $b)))
      else if checked then
        `(by
            have := $symm $distinct
            have := $symm $distinctTemporaries
            have := $symm $lhsTemporary
            have := $symm $rhsTemporary
            header_signed_checked $a, $b)
      else
        `(by
            have := $symm $distinct
            have := $symm $distinctTemporaries
            header_signed_division $b)
    signedHeaderCommand s op.name op.symbol
      s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` and `b` returns the bits of \
        `{s.type}.{op.name} a b`{note}: {if op.name == "div" then "`0`" else "`a`"} at `b = 0`."
      ((← modelBinders) ++ #[← `(bracketedBinder| {$first $second : $ident})] ++ premise ++
        #[← `(bracketedBinder| ($distinct : $first ≠ $second))] ++ temporaries ++
        #[← `(bracketedBinder| ($a $b : $type))])
      (← `($computes $program $runtime $(← signedBitwiseBody s op names)
        [$(← s.value a), $(← s.value b)] $(← s.value (← `($function $a $b)))))
      proof

/-- `signed_arithmetic_header_theorems Int8` declares the header theorems `computes_abs`,
`computes_div` and `computes_mod` of the signed type `Int8` (or `Int16`, `Int32`, `Int64`,
`ISize`) in the current namespace, each with its attribute `@[header_row]`, from the tables
`signedAbsRows` and `signedDivisionRows`. -/
elab "signed_arithmetic_header_theorems " type:ident : command => do
  let some s := Signed.find? type.getId Signed.compared
    | throwErrorAt type "{type.getId} is not a signed type of `abs`, `div` and `mod` (Int8, \
        Int16, Int32, Int64, ISize)"
  for (t, op) in signedAbsRows ++ signedDivisionRows do
    if t == s then
      elabCommand (← liftMacroM (signedArithmeticTheorem s op))

end LeanCodegen.Tactic.Header.Generate

namespace LeanCodegen.Tactic.Header.Int8

signed_arithmetic_header_theorems Int8

end LeanCodegen.Tactic.Header.Int8

namespace LeanCodegen.Tactic.Header.Int16

signed_arithmetic_header_theorems Int16

end LeanCodegen.Tactic.Header.Int16

namespace LeanCodegen.Tactic.Header.Int32

signed_arithmetic_header_theorems Int32

end LeanCodegen.Tactic.Header.Int32

namespace LeanCodegen.Tactic.Header.Int64

signed_arithmetic_header_theorems Int64

end LeanCodegen.Tactic.Header.Int64

namespace LeanCodegen.Tactic.Header.ISize

signed_arithmetic_header_theorems ISize

end LeanCodegen.Tactic.Header.ISize
