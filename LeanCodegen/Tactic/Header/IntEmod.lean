/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.IntEmodDefinitions
import LeanCodegen.Tactic.Header.IntArith

/-!
# `lean_int_emod` on small `Int`s: its word arithmetic and its header row

The 64-bit fast path of `lean_int_emod` (lean.h:2045-2058, Lean 4.35.0) on two scalar objects:

```c
int64_t n = lean_scalar_to_int64(a1);
int64_t d = lean_scalar_to_int64(a2);
if (d == 0) {
    return a1;
} else {
    int64_t r = n % d;
    if (r < 0)
        r = (d > 0) ? r + d : r - d;
    return lean_int64_to_int(r);
}
```

On the `int64_t` words `UInt64.ofNat (i % 2 ^ 64).toNat` of a small `a` and a small `b ≠ 0`
(`Source.Model.IntSmall`, as `Tactic.Header.IntArith.computes_intBinary_small`):

* `rem?_ofNat_emod`: the C remainder `n % d` (CompCert `mods`, `Word64.rem?` at `.signed`) is
  defined (`d` is not `0` and `n` is not `INT64_MIN`), and its signed value is `Int.tmod a b`;
* `emodCorrection_word`: the correction `r < 0 ? (0 < d ? r + d : r - d) : r` of that word is the
  word of `a % b`, for every `a`;
* `emodFastPath_word`: the two together, the word of `a % b` from the words of `a` and `b`;
* `emod_small`: `a % b` is small for every `a` and every small `b ≠ 0`, so `lean_int64_to_int`
  boxes it (`computes_int64ToInt_small`);
* `emod_eq_tmod_correction`: `a % b` is `Int.tmod a b`, plus `b.natAbs` when that is negative, for
  every `a` and `b`;
* `tmod_bounds`: `|Int.tmod a b| < |b|` for every `a` and every `b ≠ 0`.

The branch `d == 0` returns `a1`, the scalar object of `a = a % 0` (`Int.emod_zero`). These are
word arithmetic for all small values, not a statement about C.

The header row of `Int.emod` uses them:

* `equal_zero_ofNat_emod`: the test `d == 0` (CompCert `Ceq` at `long`, against the `int`
  constant `0` converted to `int64_t`) on the word of a small `b` is `decide (b = 0)`;
* `toLong_zero`: that converted `0` is the word `Word64.zero` of `emodFastPath_word`;
* `computes_intEmod_small`: the Clight1 body of `lean_int_emod`
  (`IntArithClight.clight1IntEmodFunction` of `Runtime.Header.Inline.IntEmodDefinitions`,
  lean.h:2045-2075 as `SimplExpr` translates it) has an execution returning, on the scalar objects
  of every small `a` and every small `b`, `b = 0` included, the scalar object of `a % b`, in every
  program that provides the callees it reaches on LP64 (`Computes`: for every initial memory there
  exists a final memory preserving its existing blocks such that, for every continuation, some
  finite execution returns the stated value to `continuation.callContinuation` in that final memory;
  it says nothing about the other executions).

The row is a statement about that one Clight1 function. No dispatcher node calls it and
`ToClight.intArithDefinitions` does not lower it, so no generated program reaches it.
-/

namespace LeanCodegen.Tactic.Header.IntArith

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Source.Model (IntSmall)

/-- `Int.emod` (`%`) is `Int.tmod` corrected by `b.natAbs` when `Int.tmod` is negative, for every
`a` and `b`: the step `if (r < 0) r = (d > 0) ? r + d : r - d;` of `lean_int_emod`. -/
theorem emod_eq_tmod_correction (a b : Int) :
    a % b = if a.tmod b < 0 then a.tmod b + b.natAbs else a.tmod b := by
  rw [Int.emod_eq_tmod]
  by_cases h : 0 ≤ a ∨ b ∣ a
  · have notNeg : ¬ a.tmod b < 0 := by
      rcases h with h | h
      · exact Int.not_lt.mpr (Int.tmod_nonneg b h)
      · rw [Int.tmod_eq_zero_of_dvd h]; exact Int.lt_irrefl 0
    rw [ite_eq_left h, ite_eq_right notNeg]
    omega
  · rw [ite_eq_right h]
    have negative : a < 0 := by
      have := (not_or.mp h).1
      omega
    have neg : a.tmod b < 0 := by
      have nonpos : a.tmod b ≤ 0 := by
        have := Int.tmod_nonneg b (a := -a) (by omega)
        rw [Int.neg_tmod] at this
        omega
      have nonzero : a.tmod b ≠ 0 := fun zero =>
        (not_or.mp h).2 (Int.dvd_of_tmod_eq_zero zero)
      omega
    rw [ite_eq_left neg]

/-- `|Int.tmod a b| < |b|` for every `a` and every `b ≠ 0`. -/
theorem tmod_bounds {a b : Int} (nonzero : b ≠ 0) :
    a.tmod b < b.natAbs ∧ -(b.natAbs : Int) < a.tmod b := by
  rcases Int.lt_or_gt_of_ne nonzero with negative | positive
  · have upper := Int.tmod_lt_of_pos a (b := -b) (by omega)
    have lower := Int.lt_tmod_of_pos a (b := -b) (by omega)
    rw [Int.tmod_neg] at upper lower
    omega
  · have upper := Int.tmod_lt_of_pos a positive
    have lower := Int.lt_tmod_of_pos a positive
    omega

/-- `a % b` is small for every `a` and every small `b ≠ 0`: `0 ≤ a % b < |b| ≤ 2 ^ 31`. -/
theorem emod_small {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0) :
    IntSmall (a % b) := by
  have nonneg := Int.emod_nonneg a nonzero
  have lt := Int.emod_lt a nonzero
  unfold IntSmall at *
  omega

/-- The `int64_t` remainder `n % d` (CompCert `mods`, `FixedWidth.signedRem?`) of the words of a
small `a` and a small `b ≠ 0` is defined (`d` is not `0`, `n` is not `INT64_MIN`), and its signed
value is `Int.tmod a b`. -/
private theorem signedRem?_ofNat_emod {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (nonzero : b ≠ 0) :
    FixedWidth.signedRem? (UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec
        (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec =
      some ((UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec.srem
        (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec) ∧
    ((UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec.srem
      (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec).toInt = a.tmod b := by
  have first := toInt_ofNat_emod firstSmall
  have second := toInt_ofNat_emod secondSmall
  refine ⟨?_, by rw [BitVec.toInt_srem, first, second]⟩
  have notZero : (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec ≠ FixedWidth.zero 64 := by
    intro equal
    have zero : (FixedWidth.zero 64).toInt = 0 := by decide
    rw [equal, zero] at second
    exact nonzero second.symm
  have notMinimum : (UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec ≠
      FixedWidth.repr 64 (FixedWidth.minSigned 64) := by
    intro equal
    have minimum : (FixedWidth.repr 64 (FixedWidth.minSigned 64)).toInt = -2 ^ 63 := by
      decide
    rw [equal, minimum] at first
    unfold IntSmall at firstSmall
    omega
  unfold FixedWidth.signedRem?
  rw [ite_eq_right notZero, ite_eq_right (fun both => notMinimum both.1)]
  rfl

/-- The correction `r < 0 ? (0 < d ? r + d : r - d) : r` of the bits `r` of `Int.tmod a b` is
the bits of the word of `a % b`, for every `a` and every small `b ≠ 0`. -/
private theorem emodCorrection_ofNat_emod {a b : Int} (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) {r : BitVec 64} (remainder : r.toInt = a.tmod b) :
    (if r.toInt < 0 then
      (if 0 < b then r + (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec
       else r - (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec)
     else r) = (UInt64.ofNat ((a % b) % 2 ^ 64).toNat).toBitVec := by
  have second := toInt_ofNat_emod secondSmall
  have result := toInt_ofNat_emod (emod_small (a := a) secondSmall nonzero)
  have bounds := tmod_bounds (a := a) nonzero
  have correction := emod_eq_tmod_correction a b
  unfold IntSmall at secondSmall
  apply BitVec.toInt_inj.mp
  rw [result, correction, remainder]
  by_cases negative : a.tmod b < 0
  · rw [ite_eq_left negative, ite_eq_left negative]
    by_cases positive : 0 < b
    · rw [ite_eq_left positive, BitVec.toInt_add, remainder, second]
      simp only [Int.bmod]
      split <;> omega
    · rw [ite_eq_right positive, BitVec.toInt_sub, remainder, second]
      simp only [Int.bmod]
      split <;> omega
  · rw [ite_eq_right negative, ite_eq_right negative]
    exact remainder

/-- **The remainder of `lean_int_emod` on small `Int`s.** The C remainder `n % d` of two
`int64_t` (`Word64.rem?` at `.signed`, the `%` of `Cop.lean:856`) of the words of a small `a` and a
small `b ≠ 0` is defined, and the signed value of its word is `Int.tmod a b`. -/
theorem rem?_ofNat_emod {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    ∃ r, Word64.rem? .signed (UInt64.ofNat (a % 2 ^ 64).toNat)
        (UInt64.ofNat (b % 2 ^ 64).toNat) = some r ∧
      r.toBitVec.toInt = a.tmod b := by
  obtain ⟨defined, value⟩ := signedRem?_ofNat_emod firstSmall secondSmall nonzero
  refine ⟨_, ?_, value⟩
  unfold Word64.rem? FixedWidth.rem?
  rw [defined]
  rfl

/-- **The correction of `lean_int_emod` on small `Int`s**, at the words of the model
(`Word64.signedLess`, `Word64.add` and `Word64.sub`): on a word `r` whose signed value is
`Int.tmod a b`, `r < 0 ? (0 < d ? r + d : r - d) : r` is the word of `a % b`, for every `a` and
every small `b ≠ 0`. -/
theorem emodCorrection_word {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0)
    {r : UInt64} (remainder : r.toBitVec.toInt = a.tmod b) :
    (if Word64.signedLess r Word64.zero then
      (if Word64.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) then
        Word64.add r (UInt64.ofNat (b % 2 ^ 64).toNat)
       else Word64.sub r (UInt64.ofNat (b % 2 ^ 64).toNat))
     else r) = UInt64.ofNat ((a % b) % 2 ^ 64).toNat := by
  have second := toInt_ofNat_emod secondSmall
  have zero : (Word64.zero).toBitVec.toInt = 0 := by decide
  have rLess : Word64.signedLess r Word64.zero = decide (r.toBitVec.toInt < 0) := by
    unfold Word64.signedLess FixedWidth.signedLess
    rw [BitVec.slt_eq_decide, zero]
  have bLess : Word64.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) =
      decide (0 < b) := by
    unfold Word64.signedLess FixedWidth.signedLess
    rw [BitVec.slt_eq_decide, zero, second]
  apply UInt64.toBitVec_inj.mp
  rw [← emodCorrection_ofNat_emod secondSmall nonzero remainder, rLess, bLess]
  by_cases negative : r.toBitVec.toInt < 0
  · simp only [negative, decide_true, ite_true]
    by_cases positive : 0 < b
    · simp only [positive, decide_true, ite_true]
      rfl
    · simp only [positive, decide_false, Bool.false_eq_true, ite_false]
      rfl
  · simp only [negative, decide_false, Bool.false_eq_true, ite_false]

/-- **The fast path of `lean_int_emod` on small `Int`s**, at the words of the model: on the words
of a small `a` and a small `b ≠ 0`, the C remainder `n % d` is defined, and its correction
`r < 0 ? (0 < d ? r + d : r - d) : r` is the word of `a % b` (`rem?_ofNat_emod` and
`emodCorrection_word`). -/
theorem emodFastPath_word {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    ∃ r, Word64.rem? .signed (UInt64.ofNat (a % 2 ^ 64).toNat)
        (UInt64.ofNat (b % 2 ^ 64).toNat) = some r ∧
      (if Word64.signedLess r Word64.zero then
        (if Word64.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) then
          Word64.add r (UInt64.ofNat (b % 2 ^ 64).toNat)
         else Word64.sub r (UInt64.ofNat (b % 2 ^ 64).toNat))
       else r) = UInt64.ofNat ((a % b) % 2 ^ 64).toNat := by
  obtain ⟨r, defined, value⟩ := rem?_ofNat_emod firstSmall secondSmall nonzero
  exact ⟨r, defined, emodCorrection_word secondSmall nonzero value⟩

/-- The `int64_t` word of a small `b` is equal (`==`, CompCert `Ceq` at `long`) to the `int`
constant `0` converted to `int64_t` exactly when `b = 0`: the test `d == 0` of
`lean_int_emod`. -/
theorem equal_zero_ofNat_emod {b : Int} (small : IntSmall b) :
    Word64.equal (UInt64.ofNat (b % 2 ^ 64).toNat) (Word32.toLong .signed (UInt32.ofNat 0)) =
      decide (b = 0) := by
  by_cases h : b = 0
  · subst h
    first | decide | rfl
  · rw [decide_eq_false h]
    have zero : (Word32.toLong .signed (UInt32.ofNat 0)).toBitVec = 0#64 := by
      first | decide | rfl
    have different : (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec ≠
        (Word32.toLong .signed (UInt32.ofNat 0)).toBitVec := fun same => by
      have value := toInt_ofNat_emod small
      rw [same, zero] at value
      first | (rw [BitVec.toInt_zero] at value; omega) | (simp at value; omega)
    unfold Word64.equal FixedWidth.equal
    first
      | exact beq_false_of_ne different
      | exact decide_eq_false different
      | simpa using different

/-- The `int` constant `0` converted to `int64_t` (`Word32.toLong`, as CompCert converts the `0`
of `r < 0` and `d > 0` at `long`) is the word `Word64.zero` of `emodFastPath_word`. -/
theorem toLong_zero : Word32.toLong .signed (UInt32.ofNat 0) = Word64.zero := by
  first | decide | rfl

/-! ## The header row of `Int.emod` -/

section Row

open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.IntArithClight (Identifiers EmodIdentifiers clight1Int64ToIntFunction
  clight1IntEmodFunction)
open LeanCodegen.Source.Model (intPayload)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {headerIds : InlineHeaderClight.Identifiers}

/-- **`lean_int_emod` on two small `Int`s.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_scalar_to_int64` at
`ids.scalarToInt64` is `NatCompareClight.clight1ScalarToIntFunction` at `int64_t` over the inline
header's `lean_unbox`, whose `lean_int64_to_int` at `ids.int64ToInt` is
`IntArithClight.clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64, and whose
`lean_object *` is that of `headerIds` and of LP64 (`boxPointer`), at every runtime that includes
the adapted `lean_is_scalar`, the Clight1 `lean_int_emod` (`IntArithClight.clight1IntEmodFunction`,
lean.h:2045-2075) has an execution returning, on the scalar objects of every small `a` and every
small `b` (`IntSmall`), `b = 0` included, the scalar object of `a % b`, when the names of its
parameters `a1` and `a2` and of its six locals differ (`names_nodup`). `Computes` gives, for every
initial memory, a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory, and says nothing about the other executions. In that execution the test
`sizeof(void *) == 8` holds, so the 64-bit branch runs: it returns `a1` when `b = 0`
(`Int.emod_zero`), and otherwise the word of `a % b` (`emodFastPath_word`), boxed by
`lean_int64_to_int` (`emod_small`). Neither `lean_scalar_to_int`, `lean_int_to_int` nor the slow
path `lean_int_big_emod` is called, so the row has no premise on them. -/
theorem computes_intEmod_small {ids : Identifiers} {e : EmodIdentifiers}
    {scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (names_nodup :
      [ids.first, ids.second, e.longN, e.longD, e.longR, e.intN, e.intD, e.intR].Nodup)
    (isScalarTarget : ExternalTarget program
      (clight1IntEmodFunction (objectPointer headerIds) ids e) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntEmodFunction (objectPointer headerIds) ids e) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unboxTarget : CallTarget program
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (Clight1Header.unboxFunction headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntEmodFunction (objectPointer headerIds) ids e) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) :
    Computes program runtime (clight1IntEmodFunction (objectPointer headerIds) ids e)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (a % b)))) := by
  have first_ne_second : ids.first ≠ ids.second := fun same => by simp [same] at names_nodup
  have first_ne_n : ids.first ≠ e.longN := fun same => by simp [same] at names_nodup
  have first_ne_d : ids.first ≠ e.longD := fun same => by simp [same] at names_nodup
  have second_ne_n : ids.second ≠ e.longN := fun same => by simp [same] at names_nodup
  have n_ne_d : e.longN ≠ e.longD := fun same => by simp [same] at names_nodup
  have d_ne_r : e.longD ≠ e.longR := fun same => by simp [same] at names_nodup
  have longType : scalarTypeBEq ScalarClight.signedLongType ScalarClight.signedLongType = true :=
    rfl
  have firstRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      ids.first (objectPointer headerIds) = some (.long (taggedWord (intPayload a))) :=
    declaredParameterValue?_cons_self _ _
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  have secondRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      ids.second (objectPointer headerIds) = some (.long (taggedWord (intPayload b))) := by
    have reads : ∀ {V : Type} (u v : V), declaredParameterValue?
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] [u, v]
        ids.second (objectPointer headerIds) = some v := by
      intro V u v
      have different : decide (ids.first = ids.second) = false :=
        decide_eq_false first_ne_second
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        NatCompare.objectPointerType_declarationTypeBEq, Option.map_some]
    exact reads _ _
  obtain ⟨x, firstWord⟩ : ∃ x, UInt64.ofNat (a % 2 ^ 64).toNat = x := ⟨_, rfl⟩
  obtain ⟨y, secondWord⟩ : ∃ y, UInt64.ofNat (b % 2 ^ 64).toNat = y := ⟨_, rfl⟩
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))])
    (by first | exact names_nodup | simpa [clight1IntEmodFunction] using names_nodup)
    (fun _ member => by
      simp only [clight1IntEmodFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  -- `lean_is_scalar(a1) && lean_is_scalar(a2)` (`scalarsStatement`), as in
  -- `computes_intBinary_small`.
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_))))
  refine .setTemp (u := .int (UInt32.ofNat 1))
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]; rfl) (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
  -- `sizeof(void *) == 8`.
  refine .sequence (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true) (fun _ => rfl)
    (fun _ => rfl) ?_
  -- `n = lean_scalar_to_int64(a1)`.
  refine .sequence (.sequence (.sequence (.next (.call scalarToInt64Target (v := .long x)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (by
      rw [← firstWord, ← Contract.OfNat.scalarToInt64_taggedWord firstSmall]
      exact computes_scalarToInt64 unboxTarget _)
    (.next (.assign (u := .long x) (v := .long x) (by simp [clight1IntEmodFunction]) longType
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)))))))
  -- `d = lean_scalar_to_int64(a2)`.
  refine .sequence (.sequence (.sequence (.next (.call scalarToInt64Target (v := .long y)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      first
        | (simp only [evalArgs?, evalExpr?, setVariable, second_ne_n, ↓reduceIte, secondRead]
           <;> rfl)
        | (simp [evalArgs?, evalExpr?, setVariable, second_ne_n, secondRead]))
    (by
      rw [← secondWord, ← Contract.OfNat.scalarToInt64_taggedWord secondSmall]
      exact computes_scalarToInt64 unboxTarget _)
    (.next (.assign (u := .long y) (v := .long y) (by simp [clight1IntEmodFunction]) longType
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)))))))
  -- `if (d == 0)`.
  refine .sequence (.next ?_)
  by_cases zero : b = 0
  · have equalTrue : Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0)) = true := by
      rw [← secondWord, equal_zero_ofNat_emod secondSmall] <;> exact decide_eq_true zero
    have result : a % b = a := by rw [zero, Int.emod_zero]
    rw [result]
    refine .ifThenElse
      (u := Scalar.valueOfBool (Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0))))
      (decision := true)
      (fun _ => by
        first
          | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
          | (simp [evalExpr?, setVariable, longType] <;> rfl))
      (fun _ => by rw [equalTrue] <;> rfl) ?_
    -- `return a1`.
    refine .sequence (.next ?_)
    refine .tail fun memory => ?_
    first
      | (simp [execStmt?, evalExpr?, setVariable, first_ne_d, first_ne_n, firstRead] <;> rfl)
      | (simp only [execStmt?, evalExpr?, setVariable, first_ne_d, first_ne_n, ↓reduceIte,
          firstRead] <;> rfl)
  · have equalFalse : Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0)) = false := by
      rw [← secondWord, equal_zero_ofNat_emod secondSmall] <;> exact decide_eq_false zero
    obtain ⟨r0, defined, corrected⟩ := emodFastPath_word firstSmall secondSmall zero
    rw [firstWord, secondWord] at defined
    rw [secondWord, ← toLong_zero] at corrected
    have modulo : ∀ memory, (clightModel program runtime).binary .mod (.long x)
        ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
          some (.long r0) := by
      intro memory
      first
        | (show Option.map _ (Word64.rem? .signed x y) = _
           rw [defined] <;> rfl)
        | (have remainder : (clightModel program runtime).binary .mod (.long x)
              ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
                (Word64.rem? .signed x y).map (fun word => .long word) := rfl
           rw [remainder, defined] <;> rfl)
    -- `return lean_int64_to_int(r)`, at the word `w` of `a % b` in `r`.
    have tail : ∀ (var' : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
        (temps' : TempEnvironment (clightModel program runtime)) (w : UInt64),
        var' e.longR ScalarClight.signedLongType = some (.long w) →
        w = UInt64.ofNat ((a % b) % 2 ^ 64).toNat →
        CallsReturn program runtime (clight1IntEmodFunction (objectPointer headerIds) ids e) var'
          (IntArithClight.returnCall (objectPointer headerIds) ids.resultTemporary
            (.variable ids.int64ToInt (IntArithClight.int64ToIntType (objectPointer headerIds)))
            [.variable e.longR ScalarClight.signedLongType]) [] temps'
          (.long (taggedWord (intPayload (a % b)))) := by
      intro var' temps' w read value
      subst value
      refine .sequence (.sequence (.next (.call int64ToIntTarget
        (vs := [.long (UInt64.ofNat ((a % b) % 2 ^ 64).toNat)])
        (fun memory => by
          show evalArgs? _ _ _ _ [.variable e.longR ScalarClight.signedLongType]
            [ScalarClight.signedLongType] = _
          simp only [evalArgs?, evalExpr?, read] <;> rfl)
        (computes_int64ToInt_small boxIds boxTarget boxPointer
          (emod_small (a := a) secondSmall zero)) (.next ?_))))
      refine .tail fun memory => ?_
      simp [execStmt?, evalExpr?, TempEnvironment.set] <;> rfl
    refine .ifThenElse
      (u := Scalar.valueOfBool (Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0))))
      (decision := false)
      (fun _ => by
        first
          | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
          | (simp [evalExpr?, setVariable, longType] <;> rfl))
      (fun _ => by rw [equalFalse] <;> rfl) ?_
    -- `r = n % d`.
    refine .sequence (.sequence (.next (.assign (u := .long r0) (v := .long r0)
      (by simp [clight1IntEmodFunction]) longType
      (fun memory => by
        first
          | (simp only [evalExpr?, setVariable, n_ne_d, ↓reduceIte, longType,
              Clight.Expr.typeOf, modulo]; done)
          | (simp only [evalExpr?, setVariable, n_ne_d, ↓reduceIte, longType];
              exact modulo memory)
          | (simp [evalExpr?, setVariable, n_ne_d, longType, modulo]))
      (fun _ => rfl) (.next ?_))))
    -- `if (r < 0) r = (d > 0) ? r + d : r - d;`
    refine .sequence (.sequence (.next ?_))
    have rRead : ∀ (var' : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
        (w : UInt64), setVariable var' e.longR ScalarClight.signedLongType (.long w) e.longR
          ScalarClight.signedLongType = some (.long w) := fun var' w => by
      first | (simp only [setVariable, ↓reduceIte, longType]; done) | simp [setVariable, longType]
    cases negative : Word64.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0)) with
    | false =>
      have notNegative :
          ¬ (Word64.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0)) = true) := by
        rw [negative]; decide
      rw [ite_eq_right notNegative] at corrected
      refine .ifThenElse
        (u := Scalar.valueOfBool (Word64.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0))))
        (decision := false)
        (fun _ => by
          first
            | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
            | (simp [evalExpr?, setVariable, longType] <;> rfl))
        (fun _ => by rw [negative] <;> rfl) (.next ?_)
      exact tail _ _ r0 (rRead _ _) corrected
    | true =>
      rw [ite_eq_left negative] at corrected
      refine .ifThenElse
        (u := Scalar.valueOfBool (Word64.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0))))
        (decision := true)
        (fun _ => by
          first
            | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
            | (simp [evalExpr?, setVariable, longType] <;> rfl))
        (fun _ => by rw [negative] <;> rfl) ?_
      refine .sequence (.sequence (.next ?_))
      cases positive : Word64.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y with
      | false =>
        have notPositive :
            ¬ (Word64.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y = true) := by
          rw [positive]; decide
        rw [ite_eq_right notPositive] at corrected
        refine .ifThenElse
          (u := Scalar.valueOfBool (Word64.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y))
          (decision := false)
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, d_ne_r, ↓reduceIte, longType] <;> rfl)
              | (simp [evalExpr?, setVariable, d_ne_r, longType] <;> rfl))
          (fun _ => by rw [positive] <;> rfl) ?_
        refine .sequence (.next (.setTemp (u := .long (Word64.sub r0 y))
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, d_ne_r, ↓reduceIte, longType,
                  Clight.Expr.typeOf] <;> rfl)
              | (simp [evalExpr?, setVariable, d_ne_r, longType] <;> rfl))
          (.next (.assign (u := .long (Word64.sub r0 y)) (v := .long (Word64.sub r0 y))
            (by simp [clight1IntEmodFunction]) longType
            (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)))))
        exact tail _ _ (Word64.sub r0 y) (rRead _ _) corrected
      | true =>
        rw [ite_eq_left positive] at corrected
        refine .ifThenElse
          (u := Scalar.valueOfBool (Word64.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y))
          (decision := true)
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, d_ne_r, ↓reduceIte, longType] <;> rfl)
              | (simp [evalExpr?, setVariable, d_ne_r, longType] <;> rfl))
          (fun _ => by rw [positive] <;> rfl) ?_
        refine .sequence (.next (.setTemp (u := .long (Word64.add r0 y))
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, d_ne_r, ↓reduceIte, longType,
                  Clight.Expr.typeOf] <;> rfl)
              | (simp [evalExpr?, setVariable, d_ne_r, longType] <;> rfl))
          (.next (.assign (u := .long (Word64.add r0 y)) (v := .long (Word64.add r0 y))
            (by simp [clight1IntEmodFunction]) longType
            (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)))))
        exact tail _ _ (Word64.add r0 y) (rRead _ _) corrected

end Row

end LeanCodegen.Tactic.Header.IntArith
