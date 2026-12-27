/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Of.Nat
public import CertiLean.Contract.Rows.Nat.Compare

/-!
# The executions of `lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul`,
`lean_intN_to_int` and `lean_intN_of_nat` on small `Int`s

The header rows of the `Int` arithmetic of `lean.h` (Lean 4.37.0) on scalar objects, for the
Clight1 bodies of `Runtime.Header.Inline.IntArithDefinitions` (`IntArithClight`) and
`Runtime.Header.Inline.OfNatDefinitions` (`OfNatClight`), at every program
whose call targets are the functions the bodies call and at every runtime that includes the
adapted `lean_is_scalar` (`IsScalarRuntimeLayer.Includes`):

* `computes_scalarToInt64`: `lean_scalar_to_int64` (`NatCompareClight.clight1ScalarToIntFunction`
  at `int64_t`) on every word, and `computes_scalarToInt64_of_unboxCall` at either header's
  `lean_unbox`;
* `computes_int64ToInt_small`: `lean_int64_to_int` on the `int64_t` word of every `Int` between
  `-2 ^ 31` and `2 ^ 31` (`Source.Model.IntSmall`) returns its scalar object;
* `computes_intNeg_small`: `lean_int_neg` on the scalar object of `a` returns that of `-a` when
  `a` and `-a` are `IntSmall`, with the inline header's `lean_unbox`;
  `computes_intNeg_small_of_unboxCall` states the same with the `lean_unbox` of either header;
* `computes_intBinary_small`: `lean_int_add`, `lean_int_sub` and `lean_int_mul`
  (`IntArithClight.Operation`) on the scalar objects of `a` and `b` return that of
  `operation.apply a b` when `a`, `b` and the result are `IntSmall`, with the inline header's
  `lean_unbox`; `computes_intBinary_small_of_unboxCall` states the same with the `lean_unbox` of
  either header (`Unbox.UnboxCall`: the inline body or the external of the contract header);
* `computes_intToInt`: `lean_int8_to_int`, `lean_int16_to_int` and `lean_int32_to_int`
  (`IntArithClight.Signed`) on the unsigned word of every value `x` return the scalar object of
  the `Int` of `x`, with no premise on `x` (`toInt_small`);
* `computes_intOfNat_small`: `lean_int8_of_nat` to `lean_isize_of_nat` on the tagged scalar of
  every `n < 2 ^ 63` return `n` modulo the width (`Contract.OfNat.resultValue`).

The scalar object of an `Int` `i` is `taggedWord (intPayload i)`, the tagged scalar of its 32-bit
payload (`Source.Model.intPayload`), as for `Tactic.Header.NatCompare.computes_intDec_small`. The
`IntSmall` premises are the scope of the rows: they state that the fast path of each function is
taken and that `lean_int64_to_int` boxes its result, so no big-number function
(`lean_int_big_neg`, `lean_int_big_add`, `lean_int_big_sub`, `lean_int_big_mul`,
`lean_big_int64_to_int`) is called; on other arguments the rows say nothing. The rows hold for
every program and every runtime with these call targets and layer, not for one example. The call
route takes them at the dispatcher (`Tactic.Certify.Calls.intArithDispatcherNodes` and
`Tactic.Certify.Calls.intOfNatDispatcherNodes`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers Operation Signed clight1Int64ToIntFunction
  clight1IntNegFunction clight1IntBinaryFunction clight1IntToIntFunction)
open CertiLean.Source.Model (IntSmall intPayload)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-! ## The `int64_t` of a small `Int` -/

/-- The bits of the `int64_t` word `UInt64.ofNat (i % 2 ^ 64).toNat` of an `Int` `i` are
`BitVec.ofInt 64 i`. -/
theorem toBitVec_ofNat_emod (i : Int) :
    (UInt64.ofNat (i % 2 ^ 64).toNat).toBitVec = BitVec.ofInt 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- A modular word identity: the negation modulo `2 ^ 64` (`UInt64` negation) of the 64-bit word
of `i` is the word of `-i`. It is word arithmetic on every `Int`, not a statement about C; the C
negation of `lean_int_neg` meets it in `computes_intNeg_small`, at a small `i` and `-i`. -/
theorem neg_ofNat_emod (i : Int) :
    -UInt64.ofNat (i % 2 ^ 64).toNat = UInt64.ofNat ((-i) % 2 ^ 64).toNat := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_neg, toBitVec_ofNat_emod, toBitVec_ofNat_emod, BitVec.ofInt_neg]

/-- A modular word identity: `operation.word` (`+`, `-` or `*` modulo `2 ^ 64` on `UInt64`) of the
64-bit words of `a` and `b` is the word of `operation.apply a b`. It is word arithmetic on every
`Int`, not a statement about C; the `int64_t` operation `operation.binary` of `lean_int_add`,
`lean_int_sub` and `lean_int_mul` meets it in `computes_intBinary_small`, at small `a`, `b` and
result. -/
theorem word_ofNat_emod (operation : Operation) (a b : Int) :
    operation.word (UInt64.ofNat (a % 2 ^ 64).toNat) (UInt64.ofNat (b % 2 ^ 64).toNat) =
      UInt64.ofNat ((operation.apply a b) % 2 ^ 64).toNat := by
  apply UInt64.toBitVec_inj.mp
  cases operation
  · show (_ + _ : UInt64).toBitVec = BitVec.ofNat 64 ((a + b) % 2 ^ 64).toNat
    rw [UInt64.toBitVec_add, toBitVec_ofNat_emod, toBitVec_ofNat_emod, ← UInt64.toBitVec_ofNat',
      toBitVec_ofNat_emod, BitVec.ofInt_add]
  · show (_ - _ : UInt64).toBitVec = BitVec.ofNat 64 ((a - b) % 2 ^ 64).toNat
    rw [UInt64.toBitVec_sub, toBitVec_ofNat_emod, toBitVec_ofNat_emod, ← UInt64.toBitVec_ofNat',
      toBitVec_ofNat_emod, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
      BitVec.sub_eq_add_neg]
  · show (_ * _ : UInt64).toBitVec = BitVec.ofNat 64 ((a * b) % 2 ^ 64).toNat
    rw [UInt64.toBitVec_mul, toBitVec_ofNat_emod, toBitVec_ofNat_emod, ← UInt64.toBitVec_ofNat',
      toBitVec_ofNat_emod, BitVec.ofInt_mul]

/-- The signed value of the `int64_t` word of a small `i` (`IntSmall`) is `i`. -/
theorem toInt_ofNat_emod {i : Int} (small : IntSmall i) :
    (UInt64.ofNat (i % 2 ^ 64).toNat).toBitVec.toInt = i := by
  rw [toBitVec_ofNat_emod, BitVec.toInt_ofInt]
  unfold IntSmall at small
  simp only [Int.bmod]
  split <;> omega

/-- `LEAN_MIN_SMALL_INT <= n` of `lean_int64_to_int` (the `int` `-2 ^ 31`, converted to
`int64_t`) holds at the word of a small `i`. -/
theorem minimum_signedLessEqual {i : Int} (small : IntSmall i) :
    FixedWord.signedLessEqual (Word32.toLong .signed (UInt32.ofNat 2147483648))
      (UInt64.ofNat (i % 2 ^ 64).toNat) = true := by
  unfold FixedWord.signedLessEqual FixedWidth.signedLessEqual
  dsimp only [FixedWord.toBits]
  have minimum : (Word32.toLong .signed (UInt32.ofNat 2147483648)).toBitVec.toInt = -2 ^ 31 := by
    decide
  rw [BitVec.sle_eq_decide, toInt_ofNat_emod small, minimum]
  unfold IntSmall at small
  simp only [decide_eq_true_eq]
  omega

/-- `n <= LEAN_MAX_SMALL_INT` of `lean_int64_to_int` (the `int` `2 ^ 31 - 1`, converted to
`int64_t`) holds at the word of a small `i`. -/
theorem signedLessEqual_maximum {i : Int} (small : IntSmall i) :
    FixedWord.signedLessEqual (UInt64.ofNat (i % 2 ^ 64).toNat)
      (Word32.toLong .signed (UInt32.ofNat 2147483647)) = true := by
  unfold FixedWord.signedLessEqual FixedWidth.signedLessEqual
  dsimp only [FixedWord.toBits]
  have maximum : (Word32.toLong .signed (UInt32.ofNat 2147483647)).toBitVec.toInt = 2 ^ 31 - 1 := by
    decide
  rw [BitVec.sle_eq_decide, toInt_ofNat_emod small, maximum]
  unfold IntSmall at small
  simp only [decide_eq_true_eq]
  omega

/-- The `size_t` argument `(size_t)(unsigned)((int)n)` of the call of `lean_box` in
`lean_int64_to_int` at the word `n` of `i` is the payload `intPayload i` of `i`. -/
theorem toNat_boxArgument (i : Int) :
    (Word32.toLong .unsigned (Word64.lowWord (UInt64.ofNat (i % 2 ^ 64).toNat))).toNat =
      intPayload i := by
  unfold intPayload
  simp only [Word32.toLong, Word64.lowWord, UInt64.toNat, UInt64.toBitVec_ofBitVec,
    UInt64.toBitVec_ofNat', UInt32.toBitVec_ofBitVec, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {headerIds : InlineHeaderClight.Identifiers}

/-! ## `lean_scalar_to_int64` and `lean_int64_to_int` -/

/-- **`lean_scalar_to_int64` on a word, at either header.** In every program whose `lean_unbox`
at `unbox` is the inline header's body or the external of the contract header
(`Unbox.UnboxCall`), the Clight1 `lean_scalar_to_int64`
(`NatCompareClight.clight1ScalarToIntFunction` at the return type `int64_t`, lean.h:1961-1967)
over the `lean_object *` of `headerIds` returns, on every word `w`, the sign extension to 64 bits
of the low 32 bits of `w >>> 1` (`(int64_t)(int)(unsigned)lean_unbox(a)`):
`NatCompare.computes_scalarToIntAt_of_unboxCall` at `int64_t`. -/
theorem computes_scalarToInt64_of_unboxCall {unbox first temporary : Clight.Ident}
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) unbox first
        temporary ScalarClight.signedLongType) unbox (objectPointer headerIds))
    (w : UInt64) :
    Computes program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) unbox first
        temporary ScalarClight.signedLongType)
      [.long w] (.long (Word32.toLong .signed (Word64.lowWord (w >>> 1)))) :=
  NatCompare.computes_scalarToIntAt_of_unboxCall unboxCall w fun _ => rfl

/-- **`lean_scalar_to_int64` on a word.** In every program whose `lean_unbox` at `unbox` is the
inline header's body `Clight1Header.unboxFunction headerIds` (`CallTarget`), the Clight1
`lean_scalar_to_int64` (`NatCompareClight.clight1ScalarToIntFunction` at the return type
`int64_t`, lean.h:1961-1967) over the `lean_object *` of `headerIds` returns, on every word `w`,
the sign extension to 64 bits of the low 32 bits of `w >>> 1`
(`(int64_t)(int)(unsigned)lean_unbox(a)`): `computes_scalarToInt64_of_unboxCall` at
`Unbox.UnboxCall.internal`. -/
theorem computes_scalarToInt64 {unbox first temporary : Clight.Ident}
    (unboxTarget : CallTarget program
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) unbox first
        temporary ScalarClight.signedLongType) unbox (Clight1Header.unboxFunction headerIds))
    (w : UInt64) :
    Computes program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) unbox first
        temporary ScalarClight.signedLongType)
      [.long w] (.long (Word32.toLong .signed (Word64.lowWord (w >>> 1)))) :=
  computes_scalarToInt64_of_unboxCall (.internal rfl unboxTarget) w

/-- **`lean_int64_to_int` on the word of a small `Int`.** In every program whose `lean_box` at
`ids.box` is the Clight1 `lean_box` of LP64 (`Clight1.InitializationHeader.boxFunction`,
`CallTarget`), whose `lean_object *` is `pointer`, the Clight1 `lean_int64_to_int`
(`IntArithClight.clight1Int64ToIntFunction`, lean.h:1954-1959) returns, on the `int64_t` word
`UInt64.ofNat (j % 2 ^ 64).toNat` of every `j` between `-2 ^ 31` and `2 ^ 31` (`IntSmall`), the
scalar object `taggedWord (intPayload j)` of `j` (`lean_box((size_t)(unsigned)((int)n))`): both
tests `LEAN_MIN_SMALL_INT <= n` and `n <= LEAN_MAX_SMALL_INT` hold, so
`lean_big_int64_to_int` is not called. -/
theorem computes_int64ToInt_small {pointer : Clight.CType} {ids : Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (boxTarget : CallTarget program (clight1Int64ToIntFunction pointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      pointer)
    {j : Int} (small : IntSmall j) :
    Computes program runtime (clight1Int64ToIntFunction pointer ids)
      [.long (UInt64.ofNat (j % 2 ^ 64).toNat)] (.long (taggedWord (intPayload j))) := by
  subst boxPointer
  have minimum := minimum_signedLessEqual small
  have maximum := signedLessEqual_maximum small
  rw [← toNat_boxArgument j]
  generalize UInt64.ofNat (j % 2 ^ 64).toNat = w at minimum maximum ⊢
  have valueRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.value, ScalarClight.signedLongType)] [.long (w)]
      ids.value ScalarClight.signedLongType = some (.long (w)) :=
    declaredParameterValue?_cons_self [] [] rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.value, ScalarClight.signedLongType)]
      [.long (w)])
    (by simp [clight1Int64ToIntFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .long _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.sequence (.next ?_)))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true) (fun _ => rfl)
    (fun _ => rfl) ?_
  refine .sequence (.next (.setTemp (u := .int (UInt32.ofNat 2147483648)) (fun _ => rfl)
    (.next ?_)))
  refine .ifThenElse (u := Scalar.valueOfBool (FixedWord.signedLessEqual
      (Word32.toLong .signed (UInt32.ofNat 2147483648)) (w)))
    (decision := true)
    (fun _ => by simp only [evalExpr?, TempEnvironment.set, valueRead]; rfl)
    (fun _ => by rw [minimum]; rfl) ?_
  refine .sequence (.sequence (.next ?_))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true) (fun _ => rfl)
    (fun _ => rfl) ?_
  refine .sequence (.next (.setTemp (u := .int (UInt32.ofNat 2147483647)) (fun _ => rfl)
    (.next ?_)))
  refine .setTemp (u := .int (UInt32.ofNat 1)) (fun memory => by
    have compare : (clightModel program runtime).binary .lessEqual (.long w)
        ScalarClight.signedLongType (.int (UInt32.ofNat 2147483647)) ScalarClight.signedIntType
        memory = some (Scalar.valueOfBool (FixedWord.signedLessEqual w
          (Word32.toLong .signed (UInt32.ofNat 2147483647)))) := rfl
    rw [maximum] at compare
    simp only [evalExpr?, TempEnvironment.set, valueRead, ↓reduceIte, Clight.Expr.typeOf,
      compare]
    rfl) (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.call boxTarget
    (vs := [.long (Word32.toLong .unsigned (Word64.lowWord (w)))])
    (fun memory => by
      show evalArgs? _ _ _ _ [.cast (.cast (.variable ids.value ScalarClight.signedLongType)
        ScalarClight.signedIntType) ScalarClight.uint32Type] [ScalarClight.uint64Type] = _
      simp only [evalArgs?, evalExpr?, valueRead]; rfl)
    (Bool.computes_box boxIds _) (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-! ## `lean_int_neg`, `lean_int_add`, `lean_int_sub` and `lean_int_mul` -/

/-- **`lean_int_neg` on a small `Int`, at either header.** In every program whose `lean_is_scalar`
at `ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_scalar_to_int64` at
`ids.scalarToInt64` is `NatCompareClight.clight1ScalarToIntFunction` at `int64_t` over the
header's `lean_unbox` (the inline header's body or the external of the contract header,
`Unbox.UnboxCall`), whose `lean_int64_to_int` at
`ids.int64ToInt` is `IntArithClight.clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64
(`CallTarget`s), and whose `lean_object *` is that of `headerIds` and of LP64 (`boxPointer`), at
every runtime that includes the adapted `lean_is_scalar`, the Clight1 `lean_int_neg`
(`IntArithClight.clight1IntNegFunction`, lean.h:1989-1995) returns, on the scalar object
`taggedWord (intPayload a)` of every `a` with `a` and `-a` between `-2 ^ 31` and `2 ^ 31`
(`IntSmall`), the scalar object of `-a`. Its slow path `lean_int_big_neg` is not called. -/
theorem computes_intNeg_small_of_unboxCall {ids : Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (isScalarTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a : Int} (small : IntSmall a)
    (negSmall : IntSmall (-a)) :
    Computes program runtime (clight1IntNegFunction (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a))] (.long (taggedWord (intPayload (-a)))) := by
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, objectPointer headerIds)] [.long (taggedWord (intPayload a))]
      ids.argument (objectPointer headerIds) = some (.long (taggedWord (intPayload a))) :=
    declaredParameterValue?_cons_self [] []
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  obtain ⟨x, word⟩ : ∃ x, UInt64.ofNat (a % 2 ^ 64).toNat = x := ⟨_, rfl⟩
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, objectPointer headerIds)]
      [.long (taggedWord (intPayload a))])
    (by simp [clight1IntNegFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.sequence (.next (.call scalarToInt64Target
    (v := .long x)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.argument (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (by
      rw [← word, ← Contract.OfNat.scalarToInt64_taggedWord small]
      exact computes_scalarToInt64_of_unboxCall unbox _) (.next ?_)))))
  refine .call int64ToIntTarget (vs := [.long (-x)])
    (fun memory => by
      show evalArgs? _ _ _ _ [.unary .neg (.tempVariable ids.firstLongTemporary
        ScalarClight.signedLongType) ScalarClight.signedLongType] [ScalarClight.signedLongType] = _
      simp only [evalArgs?, evalExpr?, TempEnvironment.set, ↓reduceIte]
      rfl)
    (by
      rw [← word, neg_ofNat_emod]
      exact computes_int64ToInt_small boxIds boxTarget boxPointer negSmall) (.next ?_)
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-- **`lean_int_neg` on a small `Int`.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_scalar_to_int64` at
`ids.scalarToInt64` is `NatCompareClight.clight1ScalarToIntFunction` at `int64_t` over the inline
header's `lean_unbox` (`Clight1Header.unboxFunction headerIds`), whose `lean_int64_to_int` at
`ids.int64ToInt` is `IntArithClight.clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64
(`CallTarget`s), and whose `lean_object *` is that of `headerIds` and of LP64 (`boxPointer`), at
every runtime that includes the adapted `lean_is_scalar`, the Clight1 `lean_int_neg`
(`IntArithClight.clight1IntNegFunction`, lean.h:1989-1995) returns, on the scalar object
`taggedWord (intPayload a)` of every `a` with `a` and `-a` between `-2 ^ 31` and `2 ^ 31`
(`IntSmall`), the scalar object of `-a`. Its slow path `lean_int_big_neg` is not called:
`computes_intNeg_small_of_unboxCall` at `Unbox.UnboxCall.internal`. -/
theorem computes_intNeg_small {ids : Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (isScalarTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unboxTarget : CallTarget program
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (Clight1Header.unboxFunction headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a : Int} (small : IntSmall a)
    (negSmall : IntSmall (-a)) :
    Computes program runtime (clight1IntNegFunction (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a))] (.long (taggedWord (intPayload (-a)))) :=
  computes_intNeg_small_of_unboxCall boxIds isScalarTarget scalarToInt64Target
    (.internal rfl unboxTarget) int64ToIntTarget boxTarget boxPointer isScalar small negSmall

/-- **`lean_int_add`, `lean_int_sub` and `lean_int_mul` on two small `Int`s, at either header.** For
each `operation` (`+`, `-` or `*`), in every program whose `lean_is_scalar` at `ids.isScalar` is the
adapted external, whose `lean_scalar_to_int64` at `ids.scalarToInt64` is
`NatCompareClight.clight1ScalarToIntFunction` at `int64_t` over the header's `lean_unbox` (the
inline header's body or the external of the contract header, `Unbox.UnboxCall`), whose
`lean_int64_to_int` at `ids.int64ToInt` is `IntArithClight.clight1Int64ToIntFunction` over the
Clight1 `lean_box` of LP64, and whose `lean_object *` is that of `headerIds` and of LP64
(`boxPointer`), at every runtime that includes the adapted `lean_is_scalar`, the Clight1 function of
`operation` (`IntArithClight.clight1IntBinaryFunction`, lean.h:2004-2026) returns, on the scalar
objects of every `a` and `b` such that `a`, `b` and `operation.apply a b` are between `-2 ^ 31` and
`2 ^ 31` (`IntSmall`), the scalar object of `operation.apply a b`, when its parameters `a1` and `a2`
and its two `int64_t` temporaries differ. Its slow path (`lean_int_big_add`, `lean_int_big_sub` or
`lean_int_big_mul`) is not called. -/
theorem computes_intBinary_small_of_unboxCall (operation : Operation) {ids : Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (first_ne_second : ids.first ≠ ids.second)
    (firstLong_ne_secondLong : ids.firstLongTemporary ≠ ids.secondLongTemporary)
    (isScalarTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (resultSmall : IntSmall (operation.apply a b)) :
    Computes program runtime
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (operation.apply a b)))) := by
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
    (by simpa [clight1IntBinaryFunction] using first_ne_second)
    (fun _ member => by
      simp only [clight1IntBinaryFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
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
  refine .sequence (.sequence (.sequence (.sequence (.next (.call scalarToInt64Target
    (v := .long x)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (by
      rw [← firstWord, ← Contract.OfNat.scalarToInt64_taggedWord firstSmall]
      exact computes_scalarToInt64_of_unboxCall unbox _) (.next ?_))))))
  refine .call scalarToInt64Target (v := .long y)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (by
      rw [← secondWord, ← Contract.OfNat.scalarToInt64_taggedWord secondSmall]
      exact computes_scalarToInt64_of_unboxCall unbox _) (.next ?_)
  have operate : ∀ memory, (clightModel program runtime).binary operation.binary (.long x)
      ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
        some (.long (operation.word x y)) := by
    intro memory
    cases operation <;> rfl
  refine .call int64ToIntTarget (vs := [.long (operation.word x y)])
    (fun memory => by
      show evalArgs? _ _ _ _ [.binary operation.binary (.tempVariable ids.firstLongTemporary
        ScalarClight.signedLongType) (.tempVariable ids.secondLongTemporary
        ScalarClight.signedLongType) ScalarClight.signedLongType] [ScalarClight.signedLongType] = _
      simp only [evalArgs?, evalExpr?, TempEnvironment.set, ↓reduceIte, firstLong_ne_secondLong,
        Clight.Expr.typeOf, operate]
      rfl)
    (by
      rw [← firstWord, ← secondWord, word_ofNat_emod]
      exact computes_int64ToInt_small boxIds boxTarget boxPointer resultSmall) (.next ?_)
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-- **`lean_int_add`, `lean_int_sub` and `lean_int_mul` on two small `Int`s.** For each
`operation` (`+`, `-` or `*`), in every program whose `lean_is_scalar` at `ids.isScalar` is the
adapted external, whose `lean_scalar_to_int64` at `ids.scalarToInt64` is
`NatCompareClight.clight1ScalarToIntFunction` at `int64_t` over the inline header's `lean_unbox`,
whose `lean_int64_to_int` at `ids.int64ToInt` is `IntArithClight.clight1Int64ToIntFunction` over
the Clight1 `lean_box` of LP64, and whose `lean_object *` is that of `headerIds` and of LP64
(`boxPointer`), at every runtime that includes the adapted `lean_is_scalar`, the Clight1 function
of `operation` (`IntArithClight.clight1IntBinaryFunction`, lean.h:2004-2026) returns,
on the scalar objects of every `a` and `b` such that `a`, `b` and `operation.apply a b` are
between `-2 ^ 31` and `2 ^ 31` (`IntSmall`), the scalar object of `operation.apply a b`, when its
parameters `a1` and `a2` and its two `int64_t` temporaries differ. Its slow path (`lean_int_big_add`,
`lean_int_big_sub` or `lean_int_big_mul`) is not called:
`computes_intBinary_small_of_unboxCall` at `Unbox.UnboxCall.internal`. -/
theorem computes_intBinary_small (operation : Operation) {ids : Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (first_ne_second : ids.first ≠ ids.second)
    (firstLong_ne_secondLong : ids.firstLongTemporary ≠ ids.secondLongTemporary)
    (isScalarTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unboxTarget : CallTarget program
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (Clight1Header.unboxFunction headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (resultSmall : IntSmall (operation.apply a b)) :
    Computes program runtime
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (operation.apply a b)))) :=
  computes_intBinary_small_of_unboxCall operation boxIds first_ne_second firstLong_ne_secondLong
    isScalarTarget scalarToInt64Target (.internal rfl unboxTarget) int64ToIntTarget boxTarget
    boxPointer isScalar firstSmall secondSmall resultSmall

/-! ## The conversions `lean_intN_to_int` and `lean_intN_of_nat` -/

/-- The Lean type of a signed type: `Int8`, `Int16` or `Int32`. -/
def _root_.CertiLean.EmitC.IntArithClight.Signed.Carrier : Signed → Type
  | .int8 => Int8
  | .int16 => Int16
  | .int32 => Int32

/-- The unsigned width of a signed type, whose C type is the parameter type of its
`lean_intN_to_int` (`Signed.kind`). -/
def _root_.CertiLean.EmitC.IntArithClight.Signed.width : Signed → UIntWidth
  | .int8 => .uint8
  | .int16 => .uint16
  | .int32 => .uint32

/-- The unsigned word of a value of a signed type (`Int8.toUInt8`, `Int16.toUInt16` or
`Int32.toUInt32`): the argument of its `lean_intN_to_int`, whose parameter type is unsigned. -/
def _root_.CertiLean.EmitC.IntArithClight.Signed.unsigned :
    (signed : Signed) → signed.Carrier → signed.width.Carrier
  | .int8, x => Int8.toUInt8 x
  | .int16, x => Int16.toUInt16 x
  | .int32, x => Int32.toUInt32 x

/-- The `Int` of a value of a signed type (`Int8.toInt`, `Int16.toInt` or `Int32.toInt`). -/
def _root_.CertiLean.EmitC.IntArithClight.Signed.toInt : (signed : Signed) → signed.Carrier → Int
  | .int8, x => Int8.toInt x
  | .int16, x => Int16.toInt x
  | .int32, x => Int32.toInt x

/-- The `Int` of every value of a signed type is small (`IntSmall`: between `-2 ^ 31` and
`2 ^ 31`), so `lean_int64_to_int` boxes it. -/
theorem toInt_small (signed : Signed) (x : signed.Carrier) : IntSmall (signed.toInt x) := by
  cases signed <;> simp only [Signed.toInt, IntSmall] <;>
    first
    | (have := Int8.le_toInt x; have := Int8.toInt_lt x; constructor <;> omega)
    | (have := Int16.le_toInt x; have := Int16.toInt_lt x; constructor <;> omega)
    | (have := Int32.le_toInt x; have := Int32.toInt_lt x; constructor <;> omega)

/-- The casts of `lean_intN_to_int` on the unsigned word of every value `x` of a signed type, in
every memory: `(intN_t)a` gives one value `u`, and `(int64_t)u` the `int64_t` word of the `Int` of
`x` modulo `2 ^ 64`, the argument of `computes_int64ToInt_small`. The bits are those of the sign
extension of `x` at each of the three widths. -/
theorem cast_long (signed : Signed) (x : signed.Carrier) :
    ∃ u, (∀ memory, (clightModel program runtime).cast (signed.width.value (signed.unsigned x))
        signed.kind.width.type signed.kind.signedType memory = some u) ∧
      ∀ memory, (clightModel program runtime).cast u signed.kind.signedType
        ScalarClight.signedLongType memory =
          some (.long (UInt64.ofNat (signed.toInt x % 2 ^ 64).toNat)) := by
  have int8 : ∀ x : Int8, Word32.toLong .signed (Word32.cast .i8 .signed x.toUInt8.toUInt32) =
      UInt64.ofNat (x.toInt % 2 ^ 64).toNat := by
    intro x
    apply UInt64.toNat_inj.mp
    have hx : x.toInt = if 2 * x.toUInt8.toNat < 2 ^ 8 then (x.toUInt8.toNat : Int)
        else (x.toUInt8.toNat : Int) - 2 ^ 8 := by
      rw [Int8.toInt, BitVec.toInt_eq_toNat_cond]; rfl
    have lt := x.toUInt8.toNat_lt
    rw [hx]
    simp only [Word32.toLong, Word32.cast, Word32.ofBits, FixedWidth.signExtend,
      BitVec.truncate_eq_setWidth, UInt8.toNat_toUInt32,
      UInt64.toNat_ofBitVec, BitVec.toNat_setWidth,
      BitVec.toNat_signExtend, UInt32.toNat_toBitVec, UInt64.toNat_ofNat',
      BitVec.msb_eq_decide, decide_eq_true_eq]
    generalize x.toUInt8.toNat = u at *
    by_cases h : 2 * u < 2 ^ 8
    · simp only [h, ite_true]
      split <;> (try split) <;> omega
    · simp only [h, ite_false]
      split <;> (try split) <;> omega
  have int16 : ∀ x : Int16, Word32.toLong .signed (Word32.cast .i16 .signed x.toUInt16.toUInt32) =
      UInt64.ofNat (x.toInt % 2 ^ 64).toNat := by
    intro x
    apply UInt64.toNat_inj.mp
    have hx : x.toInt = if 2 * x.toUInt16.toNat < 2 ^ 16 then (x.toUInt16.toNat : Int)
        else (x.toUInt16.toNat : Int) - 2 ^ 16 := by
      rw [Int16.toInt, BitVec.toInt_eq_toNat_cond]; rfl
    have lt := x.toUInt16.toNat_lt
    rw [hx]
    simp only [Word32.toLong, Word32.cast, Word32.ofBits, FixedWidth.signExtend,
      BitVec.truncate_eq_setWidth, UInt16.toNat_toUInt32,
      UInt64.toNat_ofBitVec, BitVec.toNat_setWidth,
      BitVec.toNat_signExtend, UInt32.toNat_toBitVec, UInt64.toNat_ofNat',
      BitVec.msb_eq_decide, decide_eq_true_eq]
    generalize x.toUInt16.toNat = u at *
    by_cases h : 2 * u < 2 ^ 16
    · simp only [h, ite_true]
      split <;> (try split) <;> omega
    · simp only [h, ite_false]
      split <;> (try split) <;> omega
  have int32 : ∀ x : Int32, Word32.toLong .signed (x.toUInt32) =
      UInt64.ofNat (x.toInt % 2 ^ 64).toNat := by
    intro x
    apply UInt64.toNat_inj.mp
    have hx : x.toInt = if 2 * x.toUInt32.toNat < 2 ^ 32 then (x.toUInt32.toNat : Int)
        else (x.toUInt32.toNat : Int) - 2 ^ 32 := by
      rw [Int32.toInt, BitVec.toInt_eq_toNat_cond]; rfl
    have lt := x.toUInt32.toNat_lt
    rw [hx]
    simp only [Word32.toLong,
      UInt64.toNat_ofBitVec, BitVec.toNat_setWidth,
      BitVec.toNat_signExtend, UInt32.toNat_toBitVec, UInt64.toNat_ofNat',
      BitVec.msb_eq_decide, decide_eq_true_eq]
    generalize x.toUInt32.toNat = u at *
    by_cases h : 2 * u < 2 ^ 32
    · simp only [h, ite_true]
      split <;> (try split) <;> omega
    · simp only [h, ite_false]
      split <;> (try split) <;> omega
  cases signed
  · exact ⟨_, fun _ => rfl, fun _ => congrArg (fun w => some (Value.long w)) (int8 x)⟩
  · exact ⟨_, fun _ => rfl, fun _ => congrArg (fun w => some (Value.long w)) (int16 x)⟩
  · exact ⟨_, fun _ => rfl, fun _ => congrArg (fun w => some (Value.long w)) (int32 x)⟩

/-- **`lean_intN_to_int` on every value.** The Clight1 `lean_int8_to_int`, `lean_int16_to_int` or
`lean_int32_to_int` of `signed` (`IntArithClight.clight1IntToIntFunction`, lean.h:2524-2527,
2665-2668, 2805-2808) at `ids` and a local `arg` that is not the parameter, whose
`lean_int64_to_int` at `ids.int64ToInt` is `clight1Int64ToIntFunction` over the Clight1 `lean_box`
of LP64 (`boxIds`, `boxPointer`), returns on the unsigned word of every value `x` the scalar
object of the `Int` of `x`, at every program with these call targets and every runtime. There is
no premise on `x`: the `Int` of a value of at most 32 bits is small (`toInt_small`). -/
theorem computes_intToInt {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (signed : Signed) {arg : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (argument_ne_arg : ids.argument ≠ arg)
    (int64ToIntTarget : CallTarget program
      (clight1IntToIntFunction signed (objectPointer headerIds) ids arg) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (x : signed.Carrier) :
    Computes program runtime (clight1IntToIntFunction signed (objectPointer headerIds) ids arg)
      [signed.width.value (signed.unsigned x)]
      (.long (taggedWord (intPayload (signed.toInt x)))) := by
  obtain ⟨u, narrow, widen⟩ := cast_long (program := program) (runtime := runtime) signed x
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, signed.kind.width.type)] [signed.width.value (signed.unsigned x)]
      ids.argument signed.kind.width.type = some (signed.width.value (signed.unsigned x)) :=
    declaredParameterValue?_cons_self [] [] (by cases signed <;> rfl)
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, signed.kind.width.type)]
      [signed.width.value (signed.unsigned x)])
    (by simpa [clight1IntToIntFunction] using argument_ne_arg)
    (fun _ member => by cases List.mem_singleton.mp member; cases signed <;> exact .int _ _ _) rfl
    ⟨by cases signed <;> exact UIntWidth.castedValue _ _, trivial⟩
    member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.next (.assign (u := u) (v := u)
    (by simp [clight1IntToIntFunction]) (by cases signed <;> rfl)
    (fun memory => by simp only [evalExpr?, argumentRead]; exact narrow memory)
    (fun memory => Scalar.cast_idempotent _ (narrow memory)) (.next ?_))))
  refine .sequence (.sequence (.next (.call int64ToIntTarget
    (vs := [.long (UInt64.ofNat (signed.toInt x % 2 ^ 64).toNat)])
    (fun memory => by
      show evalArgs? _ _ _ _
        [.cast (.variable arg signed.kind.signedType) ScalarClight.signedLongType]
        [ScalarClight.signedLongType] = _
      have signedType : scalarTypeBEq signed.kind.signedType signed.kind.signedType = true := by
        cases signed <;> rfl
      simp only [evalArgs?, evalExpr?, setVariable, signedType, Clight.Expr.typeOf,
        ↓reduceIte, Option.bind, widen memory]
      rfl)
    (computes_int64ToInt_small boxIds boxTarget boxPointer (toInt_small signed x)) (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

open CertiLean.EmitC.OfNatClight (clight1IntOfNatFunction) in
/-- **`lean_intN_of_nat` on a small `Nat`.** The Clight1 `lean_int8_of_nat` to `lean_isize_of_nat`
of `kind` (`OfNatClight.clight1IntOfNatFunction`, lean.h:2512, 2653, 2793, 2933, 3075) at `ids`,
whose `lean_is_scalar` at `ids.isScalar` is the adapted external and whose `lean_unbox` at
`ids.unbox` is the Clight1 `lean_unbox` of the inline header, returns on the tagged scalar of every
`n < 2 ^ 63` the word `Contract.OfNat.resultValue kind n` (`n` modulo the width), at every program
with these call targets and every runtime that includes the adapted `lean_is_scalar`: the
`Computes` form of `Contract.OfNat.intOfNat_callReturn`, for the call route at the dispatcher. -/
theorem computes_intOfNat_small {ids : OfNatClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} (kind : Source.ScalarKind)
    (argument_ne_intResult : ids.argument ≠ ids.intResult)
    (isScalarTarget : ExternalTarget program
      (clight1IntOfNatFunction (Contract.OfNat.clightKind kind) (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxTarget : CallTarget program
      (clight1IntOfNatFunction (Contract.OfNat.clightKind kind) (objectPointer headerIds) ids)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {n : Nat} (small : n < 2 ^ 63) :
    Computes program runtime
      (clight1IntOfNatFunction (Contract.OfNat.clightKind kind) (objectPointer headerIds) ids)
      [.long (taggedWord n)] (Contract.OfNat.resultValue kind n) := by
  have unboxed : taggedWord n >>> 1 = UInt64.ofNat n := Contract.OfNat.taggedWord_shiftRight small
  obtain ⟨narrowed, narrowCast⟩ : ∃ narrowed, ∀ memory,
      (clightModel program runtime).cast (.long (UInt64.ofNat n)) ScalarClight.uint64Type
        (Contract.OfNat.clightKind kind).signedType memory = some narrowed := by
    cases kind <;> exact ⟨_, fun _ => rfl⟩
  have unsignedCast : ∀ memory, (clightModel program runtime).cast narrowed
      (Contract.OfNat.clightKind kind).signedType (Contract.OfNat.clightKind kind).width.type
        memory = some (Contract.OfNat.resultValue kind n) := fun memory => by
    obtain ⟨v, hv, later⟩ := Contract.OfNat.intOfNat_casts program runtime memory kind n
    obtain rfl : v = narrowed := Option.some.inj (hv.symm.trans (narrowCast memory))
    exact later memory
  have idempotent : ∀ memory, (clightModel program runtime).cast narrowed
      (Contract.OfNat.clightKind kind).signedType (Contract.OfNat.clightKind kind).signedType
        memory = some narrowed := fun memory =>
    Scalar.cast_idempotent (value := .long (UInt64.ofNat n)) (source := ScalarClight.uint64Type) _
      (narrowCast memory)
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, objectPointer headerIds)] [.long (taggedWord n)]
      ids.argument (objectPointer headerIds) = some (.long (taggedWord n)) :=
    declaredParameterValue?_cons_self [] []
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  have signedType : scalarTypeBEq (Contract.OfNat.clightKind kind).signedType
      (Contract.OfNat.clightKind kind).signedType = true := by
    cases kind <;> rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, objectPointer headerIds)]
      [.long (taggedWord n)])
    (by simpa [clight1IntOfNatFunction] using argument_ne_intResult)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n))⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.argument (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (Unbox.computes_unbox headerIds (taggedWord n)) (.next ?_))))
  refine .assign (u := narrowed) (v := narrowed) (by simp [clight1IntOfNatFunction]) signedType
    (fun memory => by
      simp only [OfNatClight.Inner.value, OfNatClight.unboxInner, Bool.cond_true, evalExpr?,
        TempEnvironment.set, ↓reduceIte, Option.bind, unboxed, Clight.Expr.typeOf]
      exact narrowCast memory)
    (fun memory => idempotent memory) (.next ?_)
  refine .tail fun memory => ?_
  simp only [execStmt?, evalExpr?, setVariable, signedType, Clight.Expr.typeOf, ↓reduceIte,
    Option.bind, unsignedCast memory]
  show Option.map _ ((clightModel program runtime).cast _
    (Contract.OfNat.clightKind kind).width.type (Contract.OfNat.clightKind kind).width.type
    memory) = _
  have returned : (clightModel program runtime).cast (Contract.OfNat.resultValue kind n)
      (Contract.OfNat.clightKind kind).width.type (Contract.OfNat.clightKind kind).width.type
        memory = some (Contract.OfNat.resultValue kind n) :=
    Scalar.cast_idempotent (value := narrowed)
      (source := (Contract.OfNat.clightKind kind).signedType) _ (unsignedCast memory)
  rw [returned]
  rfl

end CertiLean.Tactic.Header.IntArith
