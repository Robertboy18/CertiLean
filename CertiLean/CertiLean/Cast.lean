/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Classify
import CertiLean.Values

/-!
# Casts, the usual arithmetic conversions and the operators: ours are CompCert4Lean's

For every value and every pair of types (so for all programs), at every memory whose weak pointer
validity is ours (`WeakValid`), given `FloatOps`:
* `sem_cast_val`: if our cast `Scalar.cast` of `v` from `s` to `t` gives `v'`, then
  CompCert4Lean's `sem_cast` of `val v` from `type s` to `type t` gives `val v'`;
* `sem_binarith_val`: if our `binaryArithmetic` of an operation gives `r`, then `sem_binarith` gives
  `val r`, for any per-kind operations of CompCert4Lean that are ours on every word;
* its corollaries for `*`, `/`, `%`, `&`, `|` and `^` (`sem_mul_val`, `sem_div_val`, `sem_mod_val`,
  `sem_and_val`, `sem_or_val`, `sem_xor_val`); like `sem_binarith_val` they carry successful
  evaluations only (if ours gives `r`, CompCert4Lean's gives `val r`); floating-point `/` is IEEE
  division, and `%` is defined at integer operands only;
* `sem_add_val`, `sem_sub_val`: `+` and `-`, pointer cases included (a pointer plus or minus an
  `int` or a `long`, and the difference of two pointers into one block), given also a composite
  environment whose `sizeof` is our size at the translation of every type;
* `bool_val_val`, `sem_unary_val`: `bool_val` of the translations is our `boolValue`, and
  `sem_unary_operation` of the translations (`!`, `~`, `-` and the absolute value) is the
  translation of our `Scalar.unary`, undefined cases included;
* `sem_shl_val`, `sem_shr_val` (at every memory and without `FloatOps`): `sem_shl` and `sem_shr`
  of the translations are the translations of our `<<` and `>>`, for every pair of operands and
  types, so both are undefined at the same operands, among them the amounts not below the width
  of the left operand.

The comparisons need the pointer validity itself (`Valid`, which gives `WeakValid` by
`Valid.weak`): `cmplu_bool_val` (our `pointerCompare` is CompCert4Lean's `cmplu_bool`, distinct
blocks included), `cmp_ptr_val`, and `sem_cmp_val` (our `compare` is `sem_cmp` at the translated
comparison `comparison c`, pointer cases included). `sem_binary_val` collects all sixteen binary
operators: if our `Scalar.binary` gives `r`, then `sem_binary_operation` gives `val r`.

`FloatOps` says that our floating-point conversions, truth values, arithmetic and comparisons are
CompCert4Lean's. It is not proved here: it is part of the floating-point agreement of H1.
-/

namespace CertiLean.Cast

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Lib
open CompCert4Lean.Cfrontend.Cop (sem_cast bool_val sem_unary_operation sem_notbool sem_notint
  sem_neg sem_absfloat sem_binarith sem_mul sem_div sem_mod sem_and sem_or sem_xor sem_shift sem_shl
  sem_shr sem_add sem_sub sem_cmp cmp_ptr sem_binary_operation sem_add_ptr_int sem_add_ptr_long
  cast_int_float cast_int_single cast_long_float cast_long_single cast_float_int cast_single_int
  cast_float_long cast_single_long)
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt intOfZ intOfZ_zOfInt)
open Translate (int32 int64 float single signedness type)
open Values (val)
open CompCert4Lean.Common.Values.val (Vint Vlong Vfloat Vsingle Vptr)

/-- The value of a boolean is CompCert4Lean's `Vint` of one or zero. -/
theorem val_valueOfBool (x : Bool) :
    val (Scalar.valueOfBool x) =
      .Vint (if x then Integers.Int.one else Integers.Int.zero) := by
  cases x <;> rfl

/-- `Val.of_bool` is the value of our boolean. -/
private theorem of_bool_val (x : Bool) :
    CompCert4Lean.Common.Values.Val.of_bool x = val (Scalar.valueOfBool x) := by
  cases x <;> rfl

/-- CompCert4Lean's memory `m` has the weak pointer validity of our memory `memory`, at every
block and offset. -/
def WeakValid {M : Type} (ctx : Scalar.Context M) (memory : M)
    (m : CompCert4Lean.Common.Memory.Mem.mem) : Prop :=
  ∀ b o, CompCert4Lean.Common.Memory.Mem.weak_valid_pointer m (Translate.ident b)
    (Integers.Ptrofs.unsigned (Integers.Ptrofs.repr (Z.of_nat o.toNat))) =
      ctx.weakValidPointer memory b o

/-- CompCert4Lean's memory `m` has the pointer validity of our memory `memory`, at every block and
every integer offset. -/
def Valid {M : Type} (ctx : Scalar.Context M) (memory : M)
    (m : CompCert4Lean.Common.Memory.Mem.mem) : Prop :=
  ∀ b (z : Int), CompCert4Lean.Common.Memory.Mem.valid_pointer m (Translate.ident b) (zOfInt z) =
    ctx.validPointer memory b z

/-- The unsigned value of the word of an offset is the offset. -/
theorem unsigned_offset (o : Offset) :
    Integers.Ptrofs.unsigned (Integers.Ptrofs.repr (Z.of_nat o.toNat)) = zOfInt o.toNat := by
  rw [← CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt_intOfZ (Integers.Ptrofs.unsigned _)]
  exact congrArg zOfInt ((Words.intOfZ_unsigned _).trans
    (congrArg Nat.cast (Words.val_word o.toBitVec)))

/-- `Z.sub` of `zOfInt z` and one is `zOfInt (z - 1)`. -/
private theorem sub_one (z : Int) :
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.sub (zOfInt z) (.Zpos .xH) =
      zOfInt (z - 1) := by
  show zOfInt (intOfZ (zOfInt z) - intOfZ (.Zpos .xH)) = _
  rw [intOfZ_zOfInt]
  rfl

/-- Pointer validity gives the weak pointer validity. -/
theorem Valid.weak {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : Valid ctx memory m) :
    WeakValid ctx memory m := fun b o => by
  unfold Valid at valid
  unfold CompCert4Lean.Common.Memory.Mem.weak_valid_pointer
  simp only [unsigned_offset, sub_one, valid]
  rfl

/-- Our six comparisons as CompCert4Lean's, constructor for constructor. -/
def comparison : Scalar.Comparison → Integers.comparison
  | .equal => .Ceq
  | .notEqual => .Cne
  | .less => .Clt
  | .lessEqual => .Cle
  | .greater => .Cgt
  | .greaterEqual => .Cge

/-- A truth test with the zero comparison `c` is the boolean value of `!c`. -/
theorem truth (c : Bool) :
    (if c = true then Integers.Int.zero else Integers.Int.one) =
      if (!c) = true then Integers.Int.one else Integers.Int.zero := by
  cases c <;> rfl

/-- `decide (a = a)` is `true` at every decision procedure (CompCert4Lean's equality of
identifiers uses its own). -/
private theorem decide_self {α : Type} (a : α) (d : Decidable (a = a)) :
    @decide (a = a) d = true :=
  @decide_eq_true _ d rfl

/-- Closes the per-word premise of `sem_binarith_val` for a checked division or remainder: at
every signedness, CompCert4Lean's guarded operation on the words of `a` and `b` is ours. `s` and
`u` are our signed and unsigned operations, `k` the value constructor, `ws` and `wu` their word
lemmas. -/
local macro "checked" k:term:max s:term:max u:term:max ws:term:max wu:term:max :
    tactic => `(tactic| (
  intro g a b
  cases g
  · simp only [Scalar.evaluateWord32, Scalar.evaluateWord64, Word32.div?, Word32.rem?,
      Word64.div?, Word64.rem?, FixedWidth.div?, FixedWidth.rem?, Option.map_map]
    exact Words.signed_checked $s $ws $k a.toBitVec b.toBitVec
  · simp only [Scalar.evaluateWord32, Scalar.evaluateWord64, Word32.div?, Word32.rem?,
      Word64.div?, Word64.rem?, FixedWidth.div?, FixedWidth.rem?, Option.map_map]
    exact Words.unsigned_checked $u $wu $k a.toBitVec b.toBitVec))

/-- Closes the four cases of `sem_shift` for a shift that is our `f` with the word lemma `hf`, one
per combination of `int` and `long` operands, each with its range check and conversion of the
amount. Each `case` takes the first goal whose tag starts with its own, so `>>` calls it once per
signedness. -/
local macro "shifted" f:term:max hf:term:max : tactic => `(tactic| (
  case intInt.int.int =>
    exact Words.shift_checked (w := 32) (v := 32) $f $hf Vint (Words.word_ofNat 32).symm
      (by decide) id (fun _ => by rw [BitVec.setWidth_eq]; rfl) _ _
  case intLong.int.long =>
    exact Words.shift_checked (w := 32) (v := 64) $f $hf Vint (Words.word_ofNat 32).symm
      (by decide) Integers.Int64.loword (fun b => (Words.word_setWidth b).symm) _ _
  case longInt.long.int =>
    exact Words.shift_checked (w := 64) (v := 32) $f $hf Vlong (Words.word_ofNat 64).symm
      (by decide) (fun x => Integers.Int64.repr (Integers.Int.unsigned x))
      (fun b => (Words.word_setWidth b).symm) _ _
  case longLong.long.long =>
    exact Words.shift_checked (w := 64) (v := 64) $f $hf Vlong (Words.word_ofNat 64).symm
      (by decide) id (fun _ => by rw [BitVec.setWidth_eq]; rfl) _ _))

/-- `<<` agrees, for every pair of operands and types: CompCert4Lean's `sem_shl` of the
translations is the translation of our `Scalar.shift`, undefined cases included. -/
theorem sem_shl_val (v w : Value) (s t : Clight.CType) :
    sem_shl (val v) (type s) (val w) (type t) = (Scalar.shift .shiftLeft v s w t).map val := by
  unfold sem_shl sem_shift Scalar.shift
  rw [Classify.classify_shift_type]
  generalize classifyShift s t = c
  cases c <;> cases v <;> cases w <;>
    simp only [Classify.shiftCase, val, Option.map_none, Option.map_map, Word32.shiftLeft,
      Word32.shiftLeftLong, Word64.shiftLeftInt, Word64.shiftLeft, FixedWidth.shiftLeft?]
  shifted FixedWidth.shiftLeft Words.word_shl

/-- `>>` agrees, for every pair of operands and types: CompCert4Lean's `sem_shr` of the
translations is the translation of our `Scalar.shift`, undefined cases included; it is the
arithmetic shift for signed and the logical shift for unsigned left operands. -/
theorem sem_shr_val (v w : Value) (s t : Clight.CType) :
    sem_shr (val v) (type s) (val w) (type t) = (Scalar.shift .shiftRight v s w t).map val := by
  unfold sem_shr sem_shift Scalar.shift
  rw [Classify.classify_shift_type]
  generalize classifyShift s t = c
  cases c <;> cases v <;> cases w <;>
    simp only [Classify.shiftCase, val, Option.map_none, Option.map_map, Word32.shiftRight,
      Word32.shiftRightLong, Word64.shiftRightInt, Word64.shiftRight]
  all_goals
    rename_i g _ _
    cases g <;> simp only [Translate.signedness, FixedWidth.shiftRight?]
  shifted FixedWidth.signedShiftRight Words.word_shr
  shifted FixedWidth.unsignedShiftRight Words.word_shru

/-- The scaled offset of pointer arithmetic: `Int64.mul` of `repr` of the size and the word of the
index, at every size and index. -/
theorem int64_scaled (size : Int) (b : UInt64) :
    int64 (Scalar.scaledOffset size b) =
      Integers.Int64.mul (Integers.Int64.repr (zOfInt size)) (int64 b) :=
  (Words.word_mul _ b.toBitVec).trans
    (congrArg (Integers.WordCore.mul · _) (Words.word_ofInt size))

/-- `ptrofs_of_int` on the word of `a` is the word of `Word32.toLong a`, at every signedness. -/
theorem ptrofs_of_int_int32 (g : Clight.Signedness) (a : UInt32) :
    CompCert4Lean.Cfrontend.Cop.ptrofs_of_int (signedness g) (int32 a) =
      int64 (Word32.toLong g a) := by
  rw [Values.int64_toLong]
  cases g <;> rfl

/-- `Ptrofs.of_int64` on the word of `b` is the word of `b`. -/
theorem ptrofs_of_int64 (b : UInt64) : Integers.Ptrofs.of_int64 (int64 b) = int64 b := by
  have h := (Words.word_setWidth (v := 64) b.toBitVec).symm
  rw [BitVec.setWidth_eq] at h
  exact h

/-- Adding a scaled index to an offset or a long, or subtracting it: for every word operation `f`
that is CompCert4Lean's `F` on words (`Words.word_add`, `Words.word_sub`), the word of `f` of `a` and
the scaled index is `F` of the word of `a` and `Int64.mul` of `repr` of the size and the word of the
index. -/
theorem int64_scaled_op {f : BitVec 64 → BitVec 64 → BitVec 64}
    {F : Integers.WordCore.Word 64 → Integers.WordCore.Word 64 → Integers.WordCore.Word 64}
    (hF : ∀ a b, Words.word (f a b) = F (Words.word a) (Words.word b)) (size : Int) (a b : UInt64) :
    int64 (UInt64.ofBitVec (f a.toBitVec (Scalar.scaledOffset size b).toBitVec)) =
      F (int64 a) (Integers.Int64.mul (Integers.Int64.repr (zOfInt size)) (int64 b)) :=
  (hF a.toBitVec _).trans (congrArg (F _) (int64_scaled size b))

/-- Pointer plus `int`: if our `addPointerInt` gives `r`, then `sem_add_ptr_int` of the
translations gives `val r`, given that `sizeof` of `cenv` is our size at the translation of every
type. -/
theorem add_pointer_int {M : Type} {ctx : Scalar.Context M}
    {cenv : CompCert4Lean.Cfrontend.Ctypes.composite_env}
    (sizes : ∀ t, CompCert4Lean.Cfrontend.Ctypes.sizeof cenv (type t) = zOfInt (ctx.sizeOf t))
    {e : Clight.CType} {g : Clight.Signedness} {p i r : Value}
    (h : Scalar.addPointerInt ctx e g p i = some r) :
    sem_add_ptr_int cenv (type e) (signedness g) (val p) (val i) = some (val r) := by
  unfold Scalar.addPointerInt at h
  cases p <;> cases i <;> cases h <;>
    simp only [sem_add_ptr_int, val, sizes, ptrofs_of_int_int32, CompCert4Lean.X86_64.Archi.ptr64,
      ↓reduceIte, ← Values.int64_toLong]
  · exact congrArg (some ∘ Vlong) (int64_scaled_op Words.word_add _ _ _).symm
  · exact congrArg (some ∘ Vptr _) (int64_scaled_op Words.word_add _ _ _).symm

/-- Pointer plus `long`: if our `addPointerLong` gives `r`, then `sem_add_ptr_long` of the
translations gives `val r`, given that `sizeof` of `cenv` is our size at the translation of every
type. -/
theorem add_pointer_long {M : Type} {ctx : Scalar.Context M}
    {cenv : CompCert4Lean.Cfrontend.Ctypes.composite_env}
    (sizes : ∀ t, CompCert4Lean.Cfrontend.Ctypes.sizeof cenv (type t) = zOfInt (ctx.sizeOf t))
    {e : Clight.CType} {p i r : Value} (h : Scalar.addPointerLong ctx e p i = some r) :
    sem_add_ptr_long cenv (type e) (val p) (val i) = some (val r) := by
  unfold Scalar.addPointerLong at h
  cases p <;> cases i <;> cases h <;>
    simp only [sem_add_ptr_long, val, sizes, ptrofs_of_int64, CompCert4Lean.X86_64.Archi.ptr64,
      ↓reduceIte]
  · exact congrArg (some ∘ Vlong) (int64_scaled_op Words.word_add _ _ _).symm
  · exact congrArg (some ∘ Vptr _) (int64_scaled_op Words.word_add _ _ _).symm

/-- Closes CompCert4Lean's `cmp` or `cmpu` of the words of `a` and `b` against our
`compareWord32` or `compareWord64` at one comparison and signedness. -/
local macro "compared" : tactic => `(tactic| (
  simp only [comparison, Scalar.compareWord32, Scalar.compareWord64, Translate.signedness,
    Integers.Int.cmp, Integers.Int.cmpu, Integers.Int64.cmp, Integers.Int64.cmpu,
    Integers.Ptrofs.cmpu, Integers.WordCore.cmp, Integers.WordCore.cmpu, Integers.Int.eq,
    Integers.Int.lt, Integers.Int.ltu, Integers.Int64.eq, Integers.Int64.lt, Integers.Int64.ltu,
    Integers.Ptrofs.eq, Integers.Ptrofs.ltu, Words.int32_eq, Words.int64_eq, Values.offset_word,
    Word32.equal, Word32.signedLess, Word32.unsignedLess, Word32.signedLessEqual,
    Word32.unsignedLessEqual, Word64.equal, Word64.signedLess, Word64.unsignedLess,
    Word64.signedLessEqual, Word64.unsignedLessEqual]
  first | erw [Words.eq_word] | erw [Words.lt_word] | erw [Words.ltu_word]
  try simp only [FixedWidth.signedLess, FixedWidth.unsignedLess, FixedWidth.signedLessEqual,
    FixedWidth.unsignedLessEqual, BitVec.sle_eq_not_slt, BitVec.ule_eq_not_ult]
  try rfl))

/-- CompCert4Lean's test of equal blocks holds on equal blocks. -/
private theorem eq_block_self (x : CompCert4Lean.Foundation.Numbers.Rocq.Coq.positive) :
    (private% CompCert4Lean.Common.Values.boolOfSumbool)
      (CompCert4Lean.Common.Values.eq_block x x) = true := by
  cases h : CompCert4Lean.Common.Values.eq_block x x with
  | left _ => rfl
  | right e => exact (e rfl).elim

/-- CompCert4Lean's test of equal blocks fails on distinct blocks. -/
private theorem eq_block_ne {x y : CompCert4Lean.Foundation.Numbers.Rocq.Coq.positive} (ne : x ≠ y) :
    (private% CompCert4Lean.Common.Values.boolOfSumbool)
      (CompCert4Lean.Common.Values.eq_block x y) = false := by
  cases h : CompCert4Lean.Common.Values.eq_block x y with
  | left e => exact (ne e).elim
  | right _ => rfl

/-- **Pointer comparisons agree**, for every comparison and pair of values: if our
`pointerCompare` of `v` and `w` gives `x`, then CompCert4Lean's `cmplu_bool` of the translations
gives `x`, at every memory `m` with the pointer validity of ours. -/
theorem cmplu_bool_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : Valid ctx memory m)
    {c : Scalar.Comparison} {v w : Value} {x : Bool}
    (h : Scalar.pointerCompare ctx memory c v w = some x) :
    CompCert4Lean.Common.Values.Val.cmplu_bool (CompCert4Lean.Common.Memory.Mem.valid_pointer m)
      (comparison c) (val v) (val w) = some x := by
  have blocks : CompCert4Lean.Common.Values.Val.cmp_different_blocks (comparison c) =
      Scalar.compareDifferentBlocks c := by
    cases c <;> rfl
  unfold Valid at valid
  unfold Scalar.pointerCompare at h
  cases v <;> cases w <;> simp only [reduceCtorEq] at h <;>
    simp only [val, CompCert4Lean.Common.Values.Val.cmplu_bool, CompCert4Lean.X86_64.Archi.ptr64,
      Bool.true_and, ↓reduceIte, Values.eq_int64_zero, unsigned_offset, sub_one, valid,
      Scalar.Context.weakValidPointer, Int.ofNat_eq_natCast, blocks] at h ⊢
  · cases h; cases c <;> compared
  · exact h
  · exact h
  · rename_i lb lo rb ro
    by_cases same : lb = rb
    · subst same
      have q : Integers.Ptrofs.cmpu (comparison c) (Integers.Ptrofs.repr (Z.of_nat lo.toNat))
          (Integers.Ptrofs.repr (Z.of_nat ro.toNat)) = Scalar.compareWord64 .unsigned c lo ro := by
        cases c <;> compared
      simp only [eq_block_self, q, ↓reduceIte] at h ⊢
      exact h
    · have e := eq_block_ne (fun h' => same (Values.ident_injective h'))
      simp only [same, e, ↓reduceIte, Bool.false_eq_true] at h ⊢
      exact h

/-- `Vptrofs` of the word of `b` is the value of `.long b`. -/
theorem vptrofs_int64 (b : UInt64) :
    CompCert4Lean.Common.Values.Vptrofs (int64 b) = val (.long b) :=
  congrArg Vlong (Integers.Int64.repr_unsigned_proof _)

/-- `cmp_ptr` agrees: if our pointer comparison of `v` and `w`, as a value, is `r`, then
CompCert4Lean's `cmp_ptr` of the translations is `val r`, at every memory with the pointer validity
of ours. -/
theorem cmp_ptr_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : Valid ctx memory m)
    {c : Scalar.Comparison} {v w r : Value}
    (h : (Scalar.pointerCompare ctx memory c v w).map Scalar.valueOfBool = some r) :
    cmp_ptr m (comparison c) (val v) (val w) = some (val r) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [cmp_ptr, CompCert4Lean.X86_64.Archi.ptr64, ↓reduceIte, cmplu_bool_val valid hx,
    Option.map_some, of_bool_val]

/-- CompCert4Lean's comparison of the words of `a` and `b` is `compareWord32`, for every
comparison and signedness. -/
theorem cmp_int32 (c : Scalar.Comparison) (g : Clight.Signedness) (a b : UInt32) :
    (match signedness g with
      | .Signed => Integers.Int.cmp (comparison c) (int32 a) (int32 b)
      | .Unsigned => Integers.Int.cmpu (comparison c) (int32 a) (int32 b)) =
      Scalar.compareWord32 g c a b := by
  cases g <;> cases c <;> compared

/-- CompCert4Lean's comparison of the words of `a` and `b` is `compareWord64`, for every
comparison and signedness. -/
theorem cmp_int64 (c : Scalar.Comparison) (g : Clight.Signedness) (a b : UInt64) :
    (match signedness g with
      | .Signed => Integers.Int64.cmp (comparison c) (int64 a) (int64 b)
      | .Unsigned => Integers.Int64.cmpu (comparison c) (int64 a) (int64 b)) =
      Scalar.compareWord64 g c a b := by
  cases g <;> cases c <;> compared

/-- `zltBool` of CompCert4Lean's C semantics is `decide` of `<` of the integers. -/
theorem zlt_bool (x y : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z) :
    (private% CompCert4Lean.Cfrontend.Cop.zltBool) x y = decide (intOfZ x < intOfZ y) := by
  show (match CompCert4Lean.Lib.Coqlib.zlt x y with | .left _ => true | .right _ => false) = _
  cases h : CompCert4Lean.Lib.Coqlib.zlt x y with
  | left hl => exact (decide_eq_true (show intOfZ x < intOfZ y from hl)).symm
  | right hg => exact (decide_eq_false (Int.not_lt.mpr (show intOfZ x ≥ intOfZ y from hg))).symm

/-- `zleBool` of CompCert4Lean's C semantics is `decide` of `≤` of the integers. -/
private theorem zle_bool (x y : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z) :
    (private% CompCert4Lean.Cfrontend.Cop.zleBool) x y = decide (intOfZ x ≤ intOfZ y) := by
  show (match CompCert4Lean.Lib.Coqlib.zle x y with | .left _ => true | .right _ => false) = _
  cases h : CompCert4Lean.Lib.Coqlib.zle x y with
  | left hl => exact (decide_eq_true (show intOfZ x ≤ intOfZ y from hl)).symm
  | right hg => exact (decide_eq_false (Int.not_le.mpr (show intOfZ x > intOfZ y from hg))).symm

variable [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]

/-- Our floating-point operations are CompCert4Lean's, on every bit pattern and word and at every
signedness: the conversions, the truth values, addition, subtraction, multiplication, division,
negation and the six comparisons at both widths, and the absolute value of doubles. -/
structure FloatOps : Prop where
  toSingle : ∀ b, single (Binary64.toSingle b) = Floats.Float.to_single (float b)
  ofSingle : ∀ b, float (Binary64.ofSingle b) = Floats.Float.of_single (single b)
  intToFloat : ∀ g b, float (Binary64.ofWord32 g b) = cast_int_float (signedness g) (int32 b)
  intToSingle : ∀ g b, single (Binary32.ofWord32 g b) = cast_int_single (signedness g) (int32 b)
  longToFloat : ∀ g b, float (Binary64.ofWord64 g b) = cast_long_float (signedness g) (int64 b)
  longToSingle : ∀ g b,
    single (Binary32.ofWord64 g b) = cast_long_single (signedness g) (int64 b)
  floatToInt : ∀ g b, (Binary64.toWord32 g b).map int32 = cast_float_int (signedness g) (float b)
  singleToInt : ∀ g b,
    (Binary32.toWord32 g b).map int32 = cast_single_int (signedness g) (single b)
  floatToLong : ∀ g b,
    (Binary64.toWord64 g b).map int64 = cast_float_long (signedness g) (float b)
  singleToLong : ∀ g b,
    (Binary32.toWord64 g b).map int64 = cast_single_long (signedness g) (single b)
  floatTruth : ∀ b, Binary64.truth b = !Floats.Float.cmp .Ceq (float b) Floats.Float.zero
  singleTruth : ∀ b, Binary32.truth b = !Floats.Float32.cmp .Ceq (single b) Floats.Float32.zero
  floatAdd : ∀ a b, float (Binary64.add a b) = Floats.Float.add (float a) (float b)
  floatSub : ∀ a b, float (Binary64.sub a b) = Floats.Float.sub (float a) (float b)
  floatMul : ∀ a b, float (Binary64.mul a b) = Floats.Float.mul (float a) (float b)
  floatDiv : ∀ a b, float (Binary64.div a b) = Floats.Float.div (float a) (float b)
  singleAdd : ∀ a b, single (Binary32.add a b) = Floats.Float32.add (single a) (single b)
  singleSub : ∀ a b, single (Binary32.sub a b) = Floats.Float32.sub (single a) (single b)
  singleMul : ∀ a b, single (Binary32.mul a b) = Floats.Float32.mul (single a) (single b)
  singleDiv : ∀ a b, single (Binary32.div a b) = Floats.Float32.div (single a) (single b)
  floatNeg : ∀ b, float (Binary64.neg b) = Floats.Float.neg (float b)
  singleNeg : ∀ b, single (Binary32.neg b) = Floats.Float32.neg (single b)
  floatAbs : ∀ b, float (Binary64.abs b) = Floats.Float.abs (float b)
  floatCompare : ∀ c a b, Floats.Float.cmp (comparison c) (float a) (float b) =
    Scalar.compareBinary64 c a b
  singleCompare : ∀ c a b, Floats.Float32.cmp (comparison c) (single a) (single b) =
    Scalar.compareBinary32 c a b

/-- **Casts agree**, for every value `v` and every pair of types `s`, `t`: if our cast of `v`
gives `v'`, then `sem_cast` of `val v` gives `val v'`, at every CompCert4Lean memory `m` with the
weak pointer validity of ours, given `FloatOps`. -/
theorem sem_cast_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v v' : Value} {s t : Clight.CType} (h : Scalar.cast ctx v s t memory = some v') :
    sem_cast (val v) (type s) (type t) m = some (val v') := by
  unfold WeakValid at valid
  unfold sem_cast
  rw [Classify.classify_cast_type]
  unfold Scalar.cast at h
  generalize classifyCast s t = c at h
  cases c <;> cases v <;> simp only [Classify.castCase] at h ⊢
  all_goals (try split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, h, rfl⟩ := h
    simp only [val, ← floats.floatToInt, ← floats.singleToInt, ← floats.floatToLong,
      ← floats.singleToLong, h, Option.map_some]
  all_goals (try subst h)
  all_goals (try subst_vars)
  all_goals try simp only [val_valueOfBool]
  all_goals try simp only [val, Values.int32_cast, Values.int64_toLong, Values.int32_toInt,
    floats.toSingle, floats.ofSingle, floats.intToFloat, floats.intToSingle,
    floats.longToFloat, floats.longToSingle, floats.floatTruth, floats.singleTruth,
    CompCert4Lean.X86_64.Archi.ptr64, truth, Values.eq_int32_zero, Values.eq_int64_zero, valid,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals (try simp only [*, ↓reduceIte])
  all_goals (try rfl)
  all_goals
    split
    · rfl
    · rename_i hc; exact (hc (decide_self _ _)).elim

/-- **The usual arithmetic conversions agree**, for every operation `op`, values `v`, `w` and
types `s`, `t`: if `binaryArithmetic` gives `r`, then `sem_binarith` of the translations gives
`val r`, for any per-kind operations `onInt`, `onLong`, `onFloat`, `onSingle` of CompCert4Lean that
are ours for `op` on every word, at every memory `m` with the weak pointer validity of ours, given
`FloatOps`. -/
theorem sem_binarith_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {op : Clight.BinaryOperation}
    {onInt : CompCert4Lean.Cfrontend.Ctypes.signedness → Integers.int → Integers.int →
      Option CompCert4Lean.Common.Values.val}
    {onLong : CompCert4Lean.Cfrontend.Ctypes.signedness → Integers.int64 → Integers.int64 →
      Option CompCert4Lean.Common.Values.val}
    {onFloat : Floats.float → Floats.float → Option CompCert4Lean.Common.Values.val}
    {onSingle : Floats.float32 → Floats.float32 → Option CompCert4Lean.Common.Values.val}
    (int : ∀ g a b, onInt (signedness g) (int32 a) (int32 b) =
      (Scalar.evaluateWord32 op g a b).map val)
    (long : ∀ g a b, onLong (signedness g) (int64 a) (int64 b) =
      (Scalar.evaluateWord64 op g a b).map val)
    (float : ∀ a b, onFloat (Translate.float a) (Translate.float b) =
      (Scalar.evaluateBinary64 op a b).map val)
    (single : ∀ a b, onSingle (Translate.single a) (Translate.single b) =
      (Scalar.evaluateBinary32 op a b).map val)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx op v s w t memory = some r) :
    sem_binarith onInt onLong onFloat onSingle (val v) (type s) (val w) (type t) m =
      some (val r) := by
  unfold Scalar.binaryArithmetic at h
  unfold sem_binarith
  simp only [Classify.classify_binarith_type, Classify.binarith_type_case]
  generalize classifyBinaryArithmetic s t = c at h ⊢
  dsimp only at h ⊢
  split at h
  next v1 w1 h1 h2 =>
    rw [sem_cast_val valid floats h1, sem_cast_val valid floats h2]
    cases c <;> cases v1 <;> cases w1 <;>
      simp only [Classify.binarithCase, val, reduceCtorEq] at h ⊢ <;>
      simp only [int, long, float, single, h, Option.map_some] <;> rfl
  next => simp only [reduceCtorEq] at h

/-- `*` agrees, for every pair of operands and types (`sem_binarith_val`). -/
theorem sem_mul_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx .mul v s w t memory = some r) :
    sem_mul (val v) (type s) (val w) (type t) m = some (val r) :=
  sem_binarith_val valid floats
    (fun _ a b => congrArg (some ∘ Vint) (Words.word_mul a.toBitVec b.toBitVec).symm)
    (fun _ a b => congrArg (some ∘ Vlong) (Words.word_mul a.toBitVec b.toBitVec).symm)
    (fun a b => congrArg (some ∘ Vfloat) (floats.floatMul a b).symm)
    (fun a b => congrArg (some ∘ Vsingle) (floats.singleMul a b).symm) h

/-- `&` agrees, for every pair of operands and types (`sem_binarith_val`). -/
theorem sem_and_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx .and v s w t memory = some r) :
    sem_and (val v) (type s) (val w) (type t) m = some (val r) :=
  sem_binarith_val valid floats
    (fun _ a b => congrArg (some ∘ Vint) (Words.word_and a.toBitVec b.toBitVec).symm)
    (fun _ a b => congrArg (some ∘ Vlong) (Words.word_and a.toBitVec b.toBitVec).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) h

/-- `|` agrees, for every pair of operands and types (`sem_binarith_val`). -/
theorem sem_or_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx .or v s w t memory = some r) :
    sem_or (val v) (type s) (val w) (type t) m = some (val r) :=
  sem_binarith_val valid floats
    (fun _ a b => congrArg (some ∘ Vint) (Words.word_or a.toBitVec b.toBitVec).symm)
    (fun _ a b => congrArg (some ∘ Vlong) (Words.word_or a.toBitVec b.toBitVec).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) h

/-- `^` agrees, for every pair of operands and types (`sem_binarith_val`). -/
theorem sem_xor_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx .xor v s w t memory = some r) :
    sem_xor (val v) (type s) (val w) (type t) m = some (val r) :=
  sem_binarith_val valid floats
    (fun _ a b => congrArg (some ∘ Vint) (Words.word_xor a.toBitVec b.toBitVec).symm)
    (fun _ a b => congrArg (some ∘ Vlong) (Words.word_xor a.toBitVec b.toBitVec).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) h

/-- `/` agrees on successful evaluations, for every pair of operands and types
(`sem_binarith_val`): if our `/` gives `r`, CompCert4Lean's `sem_div` gives `val r`. The statement
says nothing where ours is undefined (at integer words: a zero divisor, and `-2 ^ (w - 1)` by `-1`
when signed); at floats both are IEEE division, given `FloatOps`. -/
theorem sem_div_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx .div v s w t memory = some r) :
    sem_div (val v) (type s) (val w) (type t) m = some (val r) :=
  sem_binarith_val valid floats
    (by checked Vint FixedWidth.signedDiv FixedWidth.unsignedDiv Words.word_divs Words.word_divu)
    (by checked Vlong FixedWidth.signedDiv FixedWidth.unsignedDiv Words.word_divs Words.word_divu)
    (fun a b => congrArg (some ∘ Vfloat) (floats.floatDiv a b).symm)
    (fun a b => congrArg (some ∘ Vsingle) (floats.singleDiv a b).symm) h

/-- `%` agrees on successful evaluations, for every pair of operands and types
(`sem_binarith_val`): if our `%` gives `r`, CompCert4Lean's `sem_mod` gives `val r`. Ours is defined
at integer operands only. -/
theorem sem_mod_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binaryArithmetic ctx .mod v s w t memory = some r) :
    sem_mod (val v) (type s) (val w) (type t) m = some (val r) :=
  sem_binarith_val valid floats
    (by checked Vint FixedWidth.signedRem FixedWidth.unsignedRem Words.word_mods Words.word_modu)
    (by checked Vlong FixedWidth.signedRem FixedWidth.unsignedRem Words.word_mods Words.word_modu)
    (fun _ _ => rfl) (fun _ _ => rfl) h

/-- **Truth values agree**, for every value `v` and type `t`: `bool_val` of the translations is our
`boolValue`, at every CompCert4Lean memory `m` with the weak pointer validity of ours, given
`FloatOps`. -/
theorem bool_val_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    (v : Value) (t : Clight.CType) :
    bool_val (val v) (type t) m = Scalar.boolValue ctx v t memory := by
  unfold WeakValid at valid
  unfold bool_val Scalar.boolValue
  rw [Classify.classify_bool_type]
  cases classifyBool t <;> cases v <;>
    simp only [Classify.boolCase, val, Values.eq_int32_zero, Values.eq_int64_zero,
      floats.floatTruth, floats.singleTruth, valid, CompCert4Lean.X86_64.Archi.ptr64,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **The unary operators agree**, for every operator `op`, value `v` and type `t`:
`sem_unary_operation` of the translations is the translation of our `Scalar.unary`, undefined
cases included, at every CompCert4Lean memory `m` with the weak pointer validity of ours, given
`FloatOps`. -/
theorem sem_unary_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    (op : Clight.UnaryOperation) (v : Value) (t : Clight.CType) :
    sem_unary_operation (Translate.unop op) (val v) (type t) m =
      (Scalar.unary ctx op v t memory).map val := by
  cases op
  · show (bool_val (val v) (type t) m).map _ = _
    rw [bool_val_val valid floats]
    unfold Scalar.unary Scalar.notBool
    cases Scalar.boolValue ctx v t memory with
    | none => rfl
    | some x => cases x <;> rfl
  all_goals
    unfold Scalar.unary
    simp only [Translate.unop, sem_unary_operation, sem_notint, sem_neg, sem_absfloat,
      Scalar.notInt, Scalar.negative, Scalar.absFloat, Classify.classify_notint_type,
      Classify.classify_neg_type]
  · cases classifyNotInt t <;> cases v <;> simp only [Classify.notintCase, val, Option.map_some,
      Option.map_none]
    · exact congrArg (some ∘ Vint) (Words.word_not _).symm
    · exact congrArg (some ∘ Vlong) (Words.word_not _).symm
  · cases classifyNegative t <;> cases v <;> simp only [Classify.negCase, val, Option.map_some,
      Option.map_none, floats.floatNeg, floats.singleNeg]
    · exact congrArg (some ∘ Vint) (Words.word_neg _).symm
    · exact congrArg (some ∘ Vlong) (Words.word_neg _).symm
  · cases classifyNegative t <;> cases v <;> simp only [Classify.negCase, val, Option.map_some,
      Option.map_none, floats.floatAbs, floats.intToFloat, floats.ofSingle, floats.longToFloat] <;>
      rfl

/-- **`+` agrees**, for every pair of values and types: if our `+` of `v` and `w` gives `r`, then
`sem_add` of the translations gives `val r`, pointer cases included, at every CompCert4Lean memory
`m` with the weak pointer validity of ours, given `FloatOps` and a composite environment `cenv`
whose `sizeof` is our size at the translation of every type. -/
theorem sem_add_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {cenv : CompCert4Lean.Cfrontend.Ctypes.composite_env}
    (sizes : ∀ t, CompCert4Lean.Cfrontend.Ctypes.sizeof cenv (type t) = zOfInt (ctx.sizeOf t))
    {v w r : Value} {s t : Clight.CType} (h : Scalar.add ctx v s w t memory = some r) :
    sem_add cenv (val v) (type s) (val w) (type t) m = some (val r) := by
  unfold Scalar.add at h
  unfold sem_add
  rw [Classify.classify_add_type]
  cases c : classifyAdd s t <;> rw [c] at h <;> simp only [Classify.addCase]
  · exact add_pointer_int sizes h
  · exact add_pointer_long sizes h
  · exact add_pointer_int sizes h
  · exact add_pointer_long sizes h
  · exact sem_binarith_val valid floats
      (fun _ a b => congrArg (some ∘ Vint) (Words.word_add a.toBitVec b.toBitVec).symm)
      (fun _ a b => congrArg (some ∘ Vlong) (Words.word_add a.toBitVec b.toBitVec).symm)
      (fun a b => congrArg (some ∘ Vfloat) (floats.floatAdd a b).symm)
      (fun a b => congrArg (some ∘ Vsingle) (floats.singleAdd a b).symm) h

/-- **`-` agrees**, for every pair of values and types: if our `-` of `v` and `w` gives `r`, then
`sem_sub` of the translations gives `val r`, pointer cases included (pointer minus `int` or `long`,
and the difference of two pointers into one block), at every CompCert4Lean memory `m` with the weak
pointer validity of ours, given `FloatOps` and a composite environment `cenv` whose `sizeof` is our
size at the translation of every type. -/
theorem sem_sub_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : WeakValid ctx memory m) (floats : FloatOps)
    {cenv : CompCert4Lean.Cfrontend.Ctypes.composite_env}
    (sizes : ∀ t, CompCert4Lean.Cfrontend.Ctypes.sizeof cenv (type t) = zOfInt (ctx.sizeOf t))
    {v w r : Value} {s t : Clight.CType} (h : Scalar.subtract ctx v s w t memory = some r) :
    sem_sub cenv (val v) (type s) (val w) (type t) m = some (val r) := by
  unfold Scalar.subtract at h
  unfold sem_sub
  rw [Classify.classify_sub_type]
  cases c : classifySubtract s t <;> rw [c] at h <;> simp only [Classify.subCase]
  case pointerInt e g =>
    unfold Scalar.subtractPointerInt at h
    cases v <;> cases w <;> cases h <;>
      simp only [val, sizes, ptrofs_of_int_int32, CompCert4Lean.X86_64.Archi.ptr64, ↓reduceIte,
        ← Values.int64_toLong]
    · exact congrArg (some ∘ Vlong) (int64_scaled_op Words.word_sub _ _ _).symm
    · exact congrArg (some ∘ Vptr _) (int64_scaled_op Words.word_sub _ _ _).symm
  case pointerLong e =>
    unfold Scalar.subtractPointerLong at h
    cases v <;> cases w <;> cases h <;>
      simp only [val, sizes, ptrofs_of_int64, CompCert4Lean.X86_64.Archi.ptr64, ↓reduceIte]
    · exact congrArg (some ∘ Vlong) (int64_scaled_op Words.word_sub _ _ _).symm
    · exact congrArg (some ∘ Vptr _) (int64_scaled_op Words.word_sub _ _ _).symm
  case pointerPointer e =>
    unfold Scalar.subtractPointers at h
    cases v <;> cases w <;> try cases h
    rename_i lb lo rb ro
    by_cases same : lb = rb
    · subst same
      simp only [↓reduceIte] at h
      by_cases range : 0 < ctx.sizeOf e ∧ ctx.sizeOf e ≤ 2 ^ 63 - 1
      · rw [ite_eq_left range] at h
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hd
        simp only [FixedWidth.div?, FixedWidth.signedDiv?] at hq
        repeat' split at hq
        all_goals cases hq
        simp only [val, sizes, zlt_bool, zle_bool, intOfZ_zOfInt]
        have max : intOfZ Integers.Ptrofs.max_signed = 2 ^ 63 - 1 := rfl
        split
        · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, max]; exact range)]
          have q : Words.word (FixedWidth.signedDiv (FixedWidth.sub lo.toBitVec ro.toBitVec)
              (BitVec.ofInt 64 (ctx.sizeOf e))) = Integers.WordCore.divs
                (Integers.WordCore.sub (Words.word lo.toBitVec) (Words.word ro.toBitVec))
                (Integers.WordCore.repr 64 (zOfInt (ctx.sizeOf e))) := by
            rw [Words.word_divs, Words.word_sub, Words.word_ofInt]
          exact congrArg (some ∘ Vlong) ((Integers.Int64.repr_unsigned_proof _).trans q.symm)
        · rename_i hc; exact (hc (decide_self _ _)).elim
      · rw [ite_eq_right range] at h; cases h
    · simp only [same, ↓reduceIte] at h; cases h
  case default =>
    exact sem_binarith_val valid floats
      (fun _ a b => congrArg (some ∘ Vint) (Words.word_sub a.toBitVec b.toBitVec).symm)
      (fun _ a b => congrArg (some ∘ Vlong) (Words.word_sub a.toBitVec b.toBitVec).symm)
      (fun a b => congrArg (some ∘ Vfloat) (floats.floatSub a b).symm)
      (fun a b => congrArg (some ∘ Vsingle) (floats.singleSub a b).symm) h

/-- **Comparisons agree**, for every comparison and pair of operands and types, pointer cases
included: if our `compare` gives `r`, then `sem_cmp` of the translations gives `val r`, at every
memory `m` with the pointer validity of ours, given `FloatOps`. -/
theorem sem_cmp_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : Valid ctx memory m) (floats : FloatOps)
    {c : Scalar.Comparison} {v w r : Value} {s t : Clight.CType}
    (h : Scalar.compare ctx c v s w t memory = some r) :
    sem_cmp (comparison c) (val v) (type s) (val w) (type t) m = some (val r) := by
  unfold Scalar.compare at h
  unfold sem_cmp
  rw [Classify.classify_cmp_type]
  dsimp only at h
  cases k : classifyCompare s t <;> rw [k] at h <;> simp only [Classify.cmpCase]
  case pointerPointer => exact cmp_ptr_val valid h
  case pointerInt g =>
    cases w <;> simp only [reduceCtorEq] at h
    simp only [val, ptrofs_of_int_int32, vptrofs_int64]
    exact cmp_ptr_val valid h
  case intPointer g =>
    cases v <;> simp only [reduceCtorEq] at h
    simp only [val, ptrofs_of_int_int32, vptrofs_int64]
    exact cmp_ptr_val valid h
  case pointerLong =>
    cases w <;> simp only [reduceCtorEq] at h
    · simp only [val, ptrofs_of_int64, vptrofs_int64]
      exact cmp_ptr_val valid h
    · simp only [val, CompCert4Lean.X86_64.Archi.ptr64, ↓reduceIte]
      exact cmp_ptr_val valid h
  case longPointer =>
    cases v <;> simp only [reduceCtorEq] at h
    · simp only [val, ptrofs_of_int64, vptrofs_int64]
      exact cmp_ptr_val valid h
    · simp only [val, CompCert4Lean.X86_64.Archi.ptr64, ↓reduceIte]
      exact cmp_ptr_val valid h
  case default =>
    have ic := cmp_int32 c
    have lc := cmp_int64 c
    have fc := floats.floatCompare c
    have sc := floats.singleCompare c
    cases c <;>
      exact sem_binarith_val valid.weak floats
        (fun g a b => (congrArg some (of_bool_val _)).trans
          (congrArg (some ∘ val ∘ Scalar.valueOfBool) (ic g a b)))
        (fun g a b => (congrArg some (of_bool_val _)).trans
          (congrArg (some ∘ val ∘ Scalar.valueOfBool) (lc g a b)))
        (fun a b => (congrArg some (of_bool_val _)).trans
          (congrArg (some ∘ val ∘ Scalar.valueOfBool) (fc a b)))
        (fun a b => (congrArg some (of_bool_val _)).trans
          (congrArg (some ∘ val ∘ Scalar.valueOfBool) (sc a b))) h

/-- **Binary operators agree**, for every operator and pair of operands and types: if our
`Scalar.binary` gives `r`, then `sem_binary_operation` of the translations gives `val r`, at every
memory `m` with the pointer validity of ours, given `FloatOps` and a composite environment `cenv`
whose `sizeof` is our size at the translation of every type. -/
theorem sem_binary_val {M : Type} {ctx : Scalar.Context M} {memory : M}
    {m : CompCert4Lean.Common.Memory.Mem.mem} (valid : Valid ctx memory m) (floats : FloatOps)
    {cenv : CompCert4Lean.Cfrontend.Ctypes.composite_env}
    (sizes : ∀ t, CompCert4Lean.Cfrontend.Ctypes.sizeof cenv (type t) = zOfInt (ctx.sizeOf t))
    {op : Clight.BinaryOperation} {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binary ctx op v s w t memory = some r) :
    sem_binary_operation cenv (Translate.binop op) (val v) (type s) (val w) (type t) m =
      some (val r) := by
  cases op
  case add => exact sem_add_val valid.weak floats sizes h
  case sub => exact sem_sub_val valid.weak floats sizes h
  case mul => exact sem_mul_val valid.weak floats h
  case div => exact sem_div_val valid.weak floats h
  case mod => exact sem_mod_val valid.weak floats h
  case and => exact sem_and_val valid.weak floats h
  case or => exact sem_or_val valid.weak floats h
  case xor => exact sem_xor_val valid.weak floats h
  case shiftLeft => exact (sem_shl_val v w s t).trans (congrArg (Option.map val) h)
  case shiftRight => exact (sem_shr_val v w s t).trans (congrArg (Option.map val) h)
  case equal => exact sem_cmp_val (c := .equal) valid floats h
  case notEqual => exact sem_cmp_val (c := .notEqual) valid floats h
  case less => exact sem_cmp_val (c := .less) valid floats h
  case greater => exact sem_cmp_val (c := .greater) valid floats h
  case lessEqual => exact sem_cmp_val (c := .lessEqual) valid floats h
  case greaterEqual => exact sem_cmp_val (c := .greaterEqual) valid floats h

end CertiLean.Cast
