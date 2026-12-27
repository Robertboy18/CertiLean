/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Elab.Term
import CertiLean.CompCert.V318.Concrete.Value
import CertiLeanAsm.Translate
import CertiLeanAsm.Names

/-!
# Machine words: CertiLean's words are CompCert4Lean's words

`word`, for every width `w`, maps a bit vector `b : BitVec w` (CertiLean's `FixedWidth.Word w`,
which carries the `int`, `long` and pointer-offset values of our Clight semantics) to
CompCert4Lean's word `WordCore.Word w` (the carrier of its `Int`, `Int64` and `Ptrofs`): `repr` of
the unsigned value of `b`. `Translate.int32` and `Translate.int64`, the translations of integer
constants, are `word` at widths 32 and 64.

For every width, `word` is injective, its unsigned and signed values are those of the bit vector,
and it commutes with every integer operation of CompCert's `Int` and `Int64` that our Clight
semantics uses: the CompCert4Lean operation on the words of `a` and `b` is the word of our
operation on `a` and `b`. These are negation, addition, subtraction, multiplication, signed and
unsigned division and remainder (at every divisor, `0` and the overflowing `-2 ^ (w - 1) / -1`
included), `and`, `or`, `xor`, `not`, the three shifts (at every amount), zero extension and sign
extension from `n + 1` bits, zero and sign extension or truncation to every width (`setWidth`,
`signExtend`), equality, and unsigned and signed less-than. They are the integer
operations of the value relation of H1 (`ClightAgrees`). Not covered: rotations and the `Int64`
shifts by an `Int` amount (`shl'`, `shru'`, `shr'`), which only CompCert's back end uses.
The guards of CompCert4Lean's signed and unsigned division and remainder (a zero divisor, and
`-2 ^ (w - 1) / -1`) are ours as well (`signed_checked`, `unsigned_checked`), and so is the range
check of the shifts, with its conversion of the amount (`shift_checked`).

On integers, `zOfInt` commutes with CompCert4Lean's `Z.add`, `Z.sub`, `Z.mul`, `Z.max`, `Z.min`,
`Z.lt`, `Z.le`, `Z.ge` and `two_power_nat`, and with `Z.div` (floor division) at nonnegative
divisors, where it is our Euclidean `/` (`zOfInt_add`, ..., `ge_iff`).

Some proofs use lemmas that CompCert4Lean declares `private` (in `Lib.Integers` and
`Foundation.Numbers`): `private% n` names the imported private declaration `n`, and the kernel
checks each use as any other.
-/

namespace CertiLean.Words

open CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

open Lean Elab Term Meta in
/-- `private% n`: the private declaration `n` of the one imported module that declares it
(`CertiLean.Tactic.privateConst?`); an error when no imported module declares `n` `private`, and
an error that names the modules when more than one does. -/
elab "private% " n:ident : term => do
  match ← withRef n (CertiLean.Tactic.privateConst? n.getId) with
  | some c => mkConstWithFreshMVarLevels c
  | none => throwError "no imported private declaration {n.getId}"

variable {w : Nat}

/-- The value of `repr` of an integer: its residue modulo `2 ^ w`. -/
theorem val_repr (z : Z) : (WordCore.repr w z).val = (intOfZ z % ((2 ^ w : Nat) : Int)).toNat := by
  rw [← zOfInt_intOfZ z, intOfZ_zOfInt]
  exact (private% CompCert4Lean.Lib.Integers.WordCore.val_repr) w (intOfZ z)

/-- The unsigned value of a word, as an integer, is its value. -/
theorem intOfZ_unsigned (x : WordCore.Word w) : intOfZ (WordCore.unsigned x) = x.val := by
  change intOfZ x.intval = _
  rw [(private% CompCert4Lean.Lib.Integers.WordCore.intval_eq_zOfNat_val) x]
  exact intOfZ_zOfInt _

/-- The `w`-bit CompCert4Lean word of a bit vector: `repr` of its unsigned value. -/
def word (b : BitVec w) : WordCore.Word w :=
  WordCore.repr w (ZArith.BinInt.Z.of_nat b.toNat)

/-- The value of the word of `b` is the unsigned value of `b`. -/
theorem val_word (b : BitVec w) : (word b).val = b.toNat := by
  rw [word, val_repr]
  change (intOfZ (zOfInt (b.toNat : Int)) % ((2 ^ w : Nat) : Int)).toNat = _
  rw [intOfZ_zOfInt, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt b.isLt]

/-- The unsigned value of the word of a bit vector is the vector's value, at every width. -/
theorem unsigned_word (b : BitVec w) :
    WordCore.unsigned (word b) = ZArith.BinInt.Z.of_nat b.toNat := by
  rw [← zOfInt_intOfZ (WordCore.unsigned _), intOfZ_unsigned, val_word]
  rfl

/-- `zOfInt` is injective. -/
theorem zOfInt_injective : Function.Injective zOfInt := fun a b h => by
  rw [← intOfZ_zOfInt a, ← intOfZ_zOfInt b, h]

/-- Distinct bit vectors have distinct words. -/
theorem word_injective : Function.Injective (word (w := w)) := fun a b h =>
  BitVec.eq_of_toNat_eq (by rw [← val_word a, ← val_word b, h])

/-- `Int.neg` on words is negation modulo `2 ^ w`. -/
theorem word_neg (a : BitVec w) : word (FixedWidth.neg a) = WordCore.neg (word a) := by
  apply WordCore.ext_of_val_eq
  rw [val_word, WordCore.neg, val_repr]
  change _ = (intOfZ (zOfInt (-intOfZ (WordCore.unsigned (word a)))) % _).toNat
  rw [intOfZ_zOfInt, intOfZ_unsigned, val_word, FixedWidth.neg, BitVec.toNat_neg]
  have h : -(a.toNat : Int) = ((2 ^ w - a.toNat : Nat) : Int) + (-1) * ((2 ^ w : Nat) : Int) := by
    have := a.isLt; omega
  rw [h, Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast]

/-- `Int.add` on words is addition modulo `2 ^ w`. -/
theorem word_add (a b : BitVec w) :
    word (FixedWidth.add a b) = WordCore.add (word a) (word b) :=
  WordCore.ext_of_val_eq (by
    rw [(private% CompCert4Lean.Lib.Integers.WordCore.add_val), val_word, val_word, val_word,
      FixedWidth.add, BitVec.toNat_add])

/-- `Int.sub` on words is subtraction modulo `2 ^ w`. -/
theorem word_sub (a b : BitVec w) :
    word (FixedWidth.sub a b) = WordCore.sub (word a) (word b) :=
  WordCore.ext_of_val_eq (by
    rw [(private% CompCert4Lean.Lib.Integers.WordCore.sub_val), val_word, val_word, val_word,
      FixedWidth.sub, BitVec.toNat_sub])

/-- `Int.mul` on words is multiplication modulo `2 ^ w`. -/
theorem word_mul (a b : BitVec w) :
    word (FixedWidth.mul a b) = WordCore.mul (word a) (word b) := by
  apply WordCore.ext_of_val_eq
  rw [val_word, WordCore.mul, val_repr]
  change _ = (intOfZ (zOfInt (intOfZ (WordCore.unsigned (word a)) *
    intOfZ (WordCore.unsigned (word b)))) % _).toNat
  rw [intOfZ_zOfInt, intOfZ_unsigned, intOfZ_unsigned, val_word, val_word, FixedWidth.mul,
    BitVec.toNat_mul, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]

/-- A bitwise operation of `Nat` whose result on two `w`-bit values is a `w`-bit value. -/
private theorem word_bitwise {f : Nat → Nat → Nat} {g : BitVec w → BitVec w → BitVec w}
    (hg : ∀ a b, (g a b).toNat = f a.toNat b.toNat) (a b : BitVec w) :
    (WordCore.repr w (ZArith.BinInt.Z.of_nat (f (word a).val (word b).val))).val =
      (g a b).toNat := by
  rw [val_repr, val_word, val_word, ← hg]
  change (intOfZ (zOfInt ((g a b).toNat : Int)) % _).toNat = _
  rw [intOfZ_zOfInt, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (g a b).isLt]

/-- `Int.and` on words is bitwise `and`. -/
theorem word_and (a b : BitVec w) :
    word (FixedWidth.bitAnd a b) = WordCore.and (word a) (word b) :=
  WordCore.ext_of_val_eq
    ((val_word _).trans (word_bitwise (f := Nat.land) BitVec.toNat_and a b).symm)

/-- `Int.or` on words is bitwise `or`. -/
theorem word_or (a b : BitVec w) :
    word (FixedWidth.bitOr a b) = WordCore.or (word a) (word b) :=
  WordCore.ext_of_val_eq
    ((val_word _).trans (word_bitwise (f := Nat.lor) BitVec.toNat_or a b).symm)

/-- `Int.xor` on words is bitwise `xor`. -/
theorem word_xor (a b : BitVec w) :
    word (FixedWidth.bitXor a b) = WordCore.xor (word a) (word b) :=
  WordCore.ext_of_val_eq
    ((val_word _).trans (word_bitwise (f := Nat.xor) BitVec.toNat_xor a b).symm)

/-- `Int.eq` on words is equality of the bit vectors. -/
theorem eq_word (a b : BitVec w) : WordCore.eq (word a) (word b) = FixedWidth.equal a b := by
  unfold WordCore.eq FixedWidth.equal
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, beq_iff_eq]
  exact ⟨fun h => word_injective (WordCore.ext h), fun h => h ▸ rfl⟩

/-- CompCert4Lean's selection on its `zlt` test is `if` on `<` of the integers. -/
private theorem zlt_select {A : Type} (x y : Z) (p q : A) :
    (private% CompCert4Lean.Lib.Integers.sumboolSelect) (CompCert4Lean.Lib.Coqlib.zlt x y) p q =
      if intOfZ x < intOfZ y then p else q := by
  cases h : CompCert4Lean.Lib.Coqlib.zlt x y with
  | left hl => exact (ite_eq_left (show intOfZ x < intOfZ y from hl)).symm
  | right hg => exact (ite_eq_right (Int.not_lt.mpr (show intOfZ x ≥ intOfZ y from hg))).symm

/-- `Int.ltu` on words is unsigned less-than of the bit vectors. -/
theorem ltu_word (a b : BitVec w) :
    WordCore.ltu (word a) (word b) = FixedWidth.unsignedLess a b := by
  show (private% CompCert4Lean.Lib.Integers.sumboolSelect)
    (CompCert4Lean.Lib.Coqlib.zlt (WordCore.unsigned (word a)) (WordCore.unsigned (word b)))
    true false = _
  rw [zlt_select, intOfZ_unsigned, intOfZ_unsigned, val_word, val_word]
  simp only [FixedWidth.unsignedLess, BitVec.ult, Int.ofNat_lt]
  split <;> simp_all

/-- `two_power_nat n`, as an integer, is `2 ^ n`. -/
theorem intOfZ_two_power_nat (n : Nat) :
    intOfZ (two_power_nat n) = ((2 ^ n : Nat) : Int) :=
  (congrArg intOfZ
    ((private% CompCert4Lean.Lib.Integers.WordCore.twoPowerNat_eq_zOfNat_twoPow) n)).trans
    (intOfZ_zOfInt _)

/-- The signed value of a word is the two's-complement value of the bit vector. -/
theorem signed_word (a : BitVec w) : intOfZ (WordCore.signed (word a)) = a.toInt := by
  show intOfZ ((private% CompCert4Lean.Lib.Integers.sumboolSelect)
    (CompCert4Lean.Lib.Coqlib.zlt (WordCore.unsigned (word a)) (two_power_nat (w - 1)))
    (WordCore.unsigned (word a))
    (zOfInt (intOfZ (WordCore.unsigned (word a)) - intOfZ (two_power_nat w)))) = _
  rw [zlt_select, apply_ite intOfZ, BitVec.toInt_eq_toNat_cond, intOfZ_zOfInt, intOfZ_unsigned,
    val_word, intOfZ_two_power_nat, intOfZ_two_power_nat]
  have hlt := a.isLt
  cases w with
  | zero =>
    have : a.toNat = 0 := by omega
    simp [this]
  | succ n =>
    rw [Nat.add_sub_cancel, Nat.pow_succ] at *
    generalize 2 ^ n = m at *
    push_cast
    split <;> split <;> omega

/-- `Int.lt` on words is signed less-than of the bit vectors. -/
theorem lt_word (a b : BitVec w) :
    WordCore.lt (word a) (word b) = FixedWidth.signedLess a b := by
  show (private% CompCert4Lean.Lib.Integers.sumboolSelect)
    (CompCert4Lean.Lib.Coqlib.zlt (WordCore.signed (word a)) (WordCore.signed (word b)))
    true false = _
  rw [zlt_select, signed_word, signed_word]
  simp only [FixedWidth.signedLess, BitVec.slt]
  split <;> simp_all

/-- The word of `BitVec.ofInt w z` is `repr` of `z`. -/
theorem word_ofInt (z : Int) : word (BitVec.ofInt w z) = WordCore.repr w (zOfInt z) :=
  WordCore.ext_of_val_eq (by rw [val_word, val_repr, intOfZ_zOfInt, BitVec.toNat_ofInt])

/-- The word of `BitVec.ofNat w n` is `repr` of `n`. -/
theorem word_ofNat (n : Nat) :
    word (BitVec.ofNat w n) = WordCore.repr w (ZArith.BinInt.Z.of_nat n) := by
  rw [← BitVec.ofInt_natCast, word_ofInt]
  rfl

/-- The word of `b` zero-extended or truncated to `v` bits is `repr` at `v` of the unsigned value
of the word of `b`. -/
theorem word_setWidth {v : Nat} (b : BitVec w) :
    word (b.setWidth v) = WordCore.repr v (WordCore.unsigned (word b)) :=
  WordCore.ext_of_val_eq (by
    rw [val_word, val_repr, intOfZ_unsigned, val_word, BitVec.toNat_setWidth, ← Int.natCast_emod,
      Int.toNat_natCast])

/-- The word of `b` sign-extended or truncated to `v` bits is `repr` at `v` of the signed value of
the word of `b`. -/
theorem word_signExtend {v : Nat} (b : BitVec w) :
    word (b.signExtend v) = WordCore.repr v (WordCore.signed (word b)) := by
  rw [← zOfInt_intOfZ (WordCore.signed (word b)), signed_word, ← word_ofInt]
  rfl

/-- The word of `b` is `repr` of the unsigned value of `b`, as an integer. -/
private theorem word_eq_toNat (b : BitVec w) :
    word b = WordCore.repr w (zOfInt (b.toNat : Int)) := rfl

/-- The word of `b` is `repr` of the signed value of `b`. -/
private theorem word_eq_toInt (b : BitVec w) : word b = WordCore.repr w (zOfInt b.toInt) := by
  rw [← word_ofInt, BitVec.ofInt_toInt]

/-- `Int.not` on words is bitwise complement. -/
theorem word_not (a : BitVec w) : word (FixedWidth.bitNot a) = WordCore.not (word a) := by
  have h := word_bitwise (f := Nat.xor) BitVec.toNat_xor a (BitVec.allOnes w)
  rw [val_word (BitVec.allOnes w), BitVec.toNat_allOnes, BitVec.xor_allOnes] at h
  exact WordCore.ext_of_val_eq ((val_word _).trans h.symm)

/-- `Int.divu` on words is unsigned division, with `x / 0 = 0`. -/
theorem word_divu (a b : BitVec w) :
    word (FixedWidth.unsignedDiv a b) = WordCore.divu (word a) (word b) := by
  show _ = WordCore.repr w
    (zOfInt ((private% CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.zDivEucl)
      (intOfZ (WordCore.unsigned (word a))) (intOfZ (WordCore.unsigned (word b)))))
  rw [intOfZ_unsigned, intOfZ_unsigned, val_word, val_word,
    (private% CompCert4Lean.Foundation.Numbers.Rocq.Coq.zDivEucl_eq_fdiv), word_eq_toNat,
    FixedWidth.unsignedDiv, ← Int.ofNat_fdiv]
  rfl

/-- `repr` of an integer depends only on its residue modulo `2 ^ w`. -/
private theorem repr_emod (z : Int) :
    WordCore.repr w (zOfInt (z % ((2 ^ w : Nat) : Int))) = WordCore.repr w (zOfInt z) :=
  WordCore.ext_of_val_eq (by rw [val_repr, val_repr, intOfZ_zOfInt, intOfZ_zOfInt, Int.emod_emod])

/-- `Int.modu` on words is unsigned remainder, with `x % 0 = x`. -/
theorem word_modu (a b : BitVec w) :
    word (FixedWidth.unsignedRem a b) = WordCore.modu (word a) (word b) := by
  have h := congrArg intOfZ
    (ZArith.Zdiv.Z_div_mod_eq_full (WordCore.unsigned (word a)) (WordCore.unsigned (word b)))
  simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.mul, ZArith.BinInt.Z.div, intOfZ_zOfInt,
    intOfZ_unsigned, val_word,
    (private% CompCert4Lean.Foundation.Numbers.Rocq.Coq.zDivEucl_eq_fdiv)] at h
  show _ = WordCore.repr w
    (ZArith.BinInt.Z.modulo (WordCore.unsigned (word a)) (WordCore.unsigned (word b)))
  rw [← zOfInt_intOfZ (ZArith.BinInt.Z.modulo _ _), word_eq_toNat, FixedWidth.unsignedRem]
  change WordCore.repr w (zOfInt ((a.toNat % b.toNat : Nat) : Int)) = _
  rw [Int.ofNat_fmod, Int.fmod_def]
  congr 2
  omega

/-- `Int.divs` on words is signed division rounded toward zero (`Int.tdiv`), wrapping at
`-2 ^ (w - 1) / -1`. -/
theorem word_divs (a b : BitVec w) :
    word (FixedWidth.signedDiv a b) = WordCore.divs (word a) (word b) := by
  show _ = WordCore.repr w (zOfInt (Int.tdiv (intOfZ (WordCore.signed (word a)))
    (intOfZ (WordCore.signed (word b)))))
  rw [signed_word, signed_word, ← word_ofInt]
  exact congrArg word (BitVec.eq_of_toInt_eq (by
    rw [FixedWidth.signedDiv, BitVec.toInt_sdiv, BitVec.toInt_ofInt]))

/-- `Int.mods` on words is the remainder of signed division rounded toward zero (`Int.tmod`). -/
theorem word_mods (a b : BitVec w) :
    word (FixedWidth.signedRem a b) = WordCore.mods (word a) (word b) := by
  simp only [WordCore.mods, ZArith.BinInt.Z.sub, ZArith.BinInt.Z.mul, ZArith.BinInt.Z.quot,
    intOfZ_zOfInt, signed_word]
  rw [word_eq_toInt, FixedWidth.signedRem, BitVec.toInt_srem, Int.tmod_def, Int.mul_comm]

/-- `WordCore.zero` is the word of zero. -/
theorem word_zero : word (FixedWidth.zero w) = WordCore.zero w :=
  word_ofInt 0

/-- `WordCore.mone` is the word of minus one. -/
theorem word_minusOne : word (FixedWidth.minusOne w) = WordCore.mone w :=
  word_ofInt (-1)

/-- The word of our least signed value is `repr` of `-two_power_nat (w - 1)`, CompCert4Lean's
`min_signed`. -/
theorem word_minSigned :
    word (FixedWidth.repr w (FixedWidth.minSigned w)) =
      WordCore.repr w (ZArith.BinInt.Z.opp (two_power_nat (w - 1))) := by
  rw [FixedWidth.repr, word_ofInt]
  congr 1
  show _ = zOfInt (-intOfZ _)
  rw [intOfZ_two_power_nat, FixedWidth.minSigned]
  push_cast
  rfl

/-- CompCert4Lean's guarded signed operation `F` (division or remainder) on the words of `a` and
`b` is ours, `f` under the guard of `FixedWidth.signedDiv?`, given that `F` is `f` on words: both
are undefined when the divisor is zero or the operands are `-2 ^ (w - 1)` and `-1`. -/
theorem signed_checked {V : Type} (f : BitVec w → BitVec w → BitVec w)
    {F : WordCore.Word w → WordCore.Word w → WordCore.Word w}
    (hF : ∀ a b, word (f a b) = F (word a) (word b)) (k : WordCore.Word w → V) (a b : BitVec w) :
    (if WordCore.eq (word b) (WordCore.zero w) ||
        (WordCore.eq (word a) (WordCore.repr w (ZArith.BinInt.Z.opp (two_power_nat (w - 1)))) &&
          WordCore.eq (word b) (WordCore.mone w))
      then none else some (k (F (word a) (word b)))) =
    (if b = FixedWidth.zero w then none
      else if a = FixedWidth.repr w (FixedWidth.minSigned w) ∧ b = FixedWidth.minusOne w then none
      else some (f a b)).map (k ∘ word) := by
  rw [← hF, ← word_zero, ← word_minusOne, ← word_minSigned, eq_word, eq_word, eq_word]
  simp only [FixedWidth.equal, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true]
  by_cases h0 : b = FixedWidth.zero w
  · simp only [eq_true h0, true_or, ↓reduceIte, Option.map_none]
  by_cases h1 : a = FixedWidth.repr w (FixedWidth.minSigned w) ∧ b = FixedWidth.minusOne w
  · simp only [eq_false h0, eq_true h1, or_true, ↓reduceIte, Option.map_none]
  · simp only [eq_false h0, eq_false h1, or_false, ↓reduceIte, Option.map_some, Function.comp]

/-- CompCert4Lean's guarded unsigned operation `F` (division or remainder) on the words of `a` and
`b` is ours, `f` under the guard of `FixedWidth.unsignedDiv?`, given that `F` is `f` on words: both
are undefined when the divisor is zero. -/
theorem unsigned_checked {V : Type} (f : BitVec w → BitVec w → BitVec w)
    {F : WordCore.Word w → WordCore.Word w → WordCore.Word w}
    (hF : ∀ a b, word (f a b) = F (word a) (word b)) (k : WordCore.Word w → V) (a b : BitVec w) :
    (if WordCore.eq (word b) (WordCore.zero w) then none else some (k (F (word a) (word b)))) =
    (if b = FixedWidth.zero w then none else some (f a b)).map (k ∘ word) := by
  rw [← hF, ← word_zero, eq_word]
  simp only [FixedWidth.equal, beq_iff_eq]
  by_cases h0 : b = FixedWidth.zero w
  · simp only [eq_true h0, ↓reduceIte, Option.map_none]
  · simp only [eq_false h0, ↓reduceIte, Option.map_some, Function.comp]

/-- `Int.shl` on words is the left shift by the unsigned value of the amount. -/
theorem word_shl (a b : BitVec w) :
    word (FixedWidth.shiftLeft a b.toNat) = WordCore.shl (word a) (word b) := by
  simp only [WordCore.shl, ZArith.BinInt.Z.shiftl, intOfZ_unsigned, val_word, Int.natCast_nonneg,
    ite_true, Int.toNat_natCast]
  rw [word_eq_toNat, FixedWidth.shiftLeft, BitVec.toNat_shiftLeft, Int.natCast_emod, repr_emod,
    Nat.shiftLeft_eq]
  rfl

/-- `Int.shru` on words is the logical right shift by the unsigned value of the amount. -/
theorem word_shru (a b : BitVec w) :
    word (FixedWidth.unsignedShiftRight a b.toNat) = WordCore.shru (word a) (word b) := by
  simp only [WordCore.shru, ZArith.BinInt.Z.shiftr, intOfZ_unsigned, val_word, Int.natCast_nonneg,
    ite_true, Int.toNat_natCast]
  rw [word_eq_toNat, FixedWidth.unsignedShiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rfl

/-- `Int.shr` on words is the arithmetic right shift by the unsigned value of the amount. -/
theorem word_shr (a b : BitVec w) :
    word (FixedWidth.signedShiftRight a b.toNat) = WordCore.shr (word a) (word b) := by
  simp only [WordCore.shr, ZArith.BinInt.Z.shiftr, intOfZ_unsigned, val_word, Int.natCast_nonneg,
    ite_true, Int.toNat_natCast, signed_word]
  rw [word_eq_toInt, FixedWidth.signedShiftRight, BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow]
  rfl

/-- The range check of CompCert4Lean's shifts is ours: for a shift `F` of `w`-bit words that is our
`f` by the unsigned value of the amount, a `v`-bit amount `b` checked by `ltu` against the word `n`
of `w` (with `w < 2 ^ v`) and converted to `w` bits by `c`, which is truncation, the guarded shift
of the word of `a` by the word of `b` is ours, at every `a` and `b`. -/
theorem shift_checked {V : Type} {v : Nat} (f : BitVec w → Nat → BitVec w)
    {F : WordCore.Word w → WordCore.Word w → WordCore.Word w}
    (hF : ∀ a b, word (f a b.toNat) = F (word a) (word b)) (k : WordCore.Word w → V)
    {n : WordCore.Word v} (hn : n = word (BitVec.ofNat v w)) (hw : w < 2 ^ v)
    (c : WordCore.Word v → WordCore.Word w) (hc : ∀ b, c (word b) = word (b.setWidth w))
    (a : BitVec w) (b : BitVec v) :
    (if WordCore.ltu (word b) n then some (k (F (word a) (c (word b)))) else none) =
      (if b.toNat < w then some (f a b.toNat) else none).map (k ∘ word) := by
  rw [hn, ltu_word, hc, ← hF]
  simp only [FixedWidth.unsignedLess, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    BitVec.toNat_setWidth, decide_eq_true_eq]
  by_cases h : b.toNat < w
  · rw [Nat.mod_eq_of_lt (Nat.lt_trans h Nat.lt_two_pow_self)]
    simp only [h, ↓reduceIte, Option.map_some, Function.comp]
  · simp only [h, ↓reduceIte, Option.map_none]

/-- `Int.zero_ext n` on words keeps the low `n` bits and clears the others. -/
theorem word_zero_ext (n : Nat) (a : BitVec w) :
    word (FixedWidth.zeroExtend n a) =
      WordCore.zero_ext (ZArith.BinInt.Z.of_nat n) (word a) := by
  show _ = WordCore.repr w (CompCert4Lean.Lib.Zbits.Zzero_ext (ZArith.BinInt.Z.of_nat n)
    (WordCore.unsigned (word a)))
  rw [← zOfInt_intOfZ (WordCore.unsigned (word a)), intOfZ_unsigned, val_word]
  rw [show zOfInt (a.toNat : Int) = ZArith.BinInt.Z.of_nat a.toNat from rfl,
    (private% CompCert4Lean.Lib.Integers.Int.zzero_ext_nat), word_eq_toNat, FixedWidth.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Int.natCast_emod, repr_emod]
  rfl

/-- `Int.sign_ext (n + 1)` on words keeps the low `n + 1` bits and fills the others with bit `n`. -/
theorem word_sign_ext (n : Nat) (a : BitVec w) :
    word (FixedWidth.signExtend (n + 1) a) =
      WordCore.sign_ext (ZArith.BinInt.Z.of_nat (n + 1)) (word a) := by
  have hpred :
      ZArith.BinInt.Z.pred (ZArith.BinInt.Z.of_nat (n + 1)) = ZArith.BinInt.Z.of_nat n := by
    apply intOfZ_injective
    simp only [ZArith.BinInt.Z.pred, ZArith.BinInt.Z.sub, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
    change Int.ofNat (n + 1) - 1 = Int.ofNat n
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]
    omega
  have hsel : (private% CompCert4Lean.Lib.Integers.sumboolSelect)
      (CompCert4Lean.Lib.Coqlib.zlt Z0 (ZArith.BinInt.Z.of_nat (n + 1)))
      (ZArith.BinInt.Z.opp (Zpos xH)) Z0 = ZArith.BinInt.Z.opp (Zpos xH) := by
    rw [zlt_select]
    exact ite_eq_left (show (0 : Int) < intOfZ (zOfInt ((n + 1 : Nat) : Int)) by
      rw [intOfZ_zOfInt]; omega)
  unfold WordCore.sign_ext
  rw [hpred]
  dsimp only
  simp only [hsel]
  rw [← zOfInt_intOfZ (WordCore.unsigned (word a)), intOfZ_unsigned, val_word]
  change _ = WordCore.repr w (ZArith.BinInt.Z.iter (ZArith.BinInt.Z.of_nat n)
    (private% CompCert4Lean.Lib.Integers.Int.suffixSignStep)
    (private% CompCert4Lean.Lib.Integers.Int.suffixSignBase) (ZArith.BinInt.Z.of_nat a.toNat))
  rw [← zOfInt_intOfZ ((ZArith.BinInt.Z.iter _ _ _ : Z → Z) _),
    (private% CompCert4Lean.Lib.Integers.Int.suffix_sign_iter_nat), ← word_ofInt,
    FixedWidth.signExtend, BitVec.signExtend, BitVec.toInt_setWidth]
  congr 2
  unfold Int.bmod
  simp only [Int.ofNat_eq_natCast]
  rw [← Int.natCast_emod, Nat.pow_succ]
  generalize 2 ^ n = m
  generalize a.toNat % (m * 2) = r
  push_cast
  split <;> split <;> omega

/-- `Translate.int32` is `word` at width 32. -/
theorem int32_eq (b : UInt32) : Translate.int32 b = word b.toBitVec := rfl

/-- `Translate.int64` is `word` at width 64. -/
theorem int64_eq (b : UInt64) : Translate.int64 b = word b.toBitVec := rfl

/-! ## Integer arithmetic through `zOfInt` -/

section
open ZArith.BinInt

/-- `intOfZ` of `Z.of_nat n` is `n`. -/
theorem intOfZ_of_nat (n : Nat) : intOfZ (Z.of_nat n) = (n : Int) :=
  intOfZ_zOfInt _

/-- `Z.add` of translated integers is the translated sum. -/
theorem zOfInt_add (a b : Int) : Z.add (zOfInt a) (zOfInt b) = zOfInt (a + b) := by
  simp only [Z.add, intOfZ_zOfInt]

/-- `Z.sub` of translated integers is the translated difference. -/
theorem zOfInt_sub (a b : Int) : Z.sub (zOfInt a) (zOfInt b) = zOfInt (a - b) := by
  simp only [Z.sub, intOfZ_zOfInt]

/-- `Z.mul` of translated integers is the translated product. -/
theorem zOfInt_mul (a b : Int) : Z.mul (zOfInt a) (zOfInt b) = zOfInt (a * b) := by
  simp only [Z.mul, intOfZ_zOfInt]

/-- `Z.div` (floor division) of translated integers is the translated quotient `a / b`
(Euclidean division) when `b` is not negative. -/
theorem zOfInt_div (a : Int) {b : Int} (h : 0 ≤ b) :
    Z.div (zOfInt a) (zOfInt b) = zOfInt (a / b) := by
  simp only [Z.div, intOfZ_zOfInt,
    (private% CompCert4Lean.Foundation.Numbers.Rocq.Coq.zDivEucl_eq_fdiv),
    Int.fdiv_eq_ediv_of_nonneg a h]

/-- `Z.max` of translated integers is the translated maximum. -/
theorem zOfInt_max (a b : Int) : Z.max (zOfInt a) (zOfInt b) = zOfInt (max a b) := by
  simp only [Z.max, intOfZ_zOfInt]
  exact (apply_ite zOfInt (a ≤ b) b a).symm

/-- `Z.min` of translated integers is the translated minimum. -/
theorem zOfInt_min (a b : Int) : Z.min (zOfInt a) (zOfInt b) = zOfInt (min a b) := by
  simp only [Z.min, intOfZ_zOfInt]
  exact (apply_ite zOfInt (a ≤ b) a b).symm

/-- `two_power_nat n` is the translation of `2 ^ n`. -/
theorem zOfInt_pow (n : Nat) : ZArith.Zpower.two_power_nat n = zOfInt (2 ^ n) :=
  (zOfInt_intOfZ _).symm.trans (congrArg zOfInt
    ((intOfZ_two_power_nat n).trans (Int.natCast_pow 2 n)))

/-- `Z.lt` of translated integers is `<`. -/
theorem lt_iff {a b : Int} : Z.lt (zOfInt a) (zOfInt b) ↔ a < b := by
  simp only [Z.lt, intOfZ_zOfInt]

/-- `Z.le` of translated integers is `≤`. -/
theorem le_iff {a b : Int} : Z.le (zOfInt a) (zOfInt b) ↔ a ≤ b := by
  simp only [Z.le, intOfZ_zOfInt]

/-- `Z.ge` of translated integers is `≥`. -/
theorem ge_iff {a b : Int} : Z.ge (zOfInt a) (zOfInt b) ↔ b ≤ a := by
  simp only [Z.ge, intOfZ_zOfInt]

end

end CertiLean.Words
