/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ScalarHeap

/-!
# The generated `sset` and `uset` calls on the concrete model

The emitter lowers `sset x[n, k] := y` to
`lean_ctor_set_<type>(x, sizeof(void *) * n + k, y)` and `uset x[i] := y` to
`lean_ctor_set_usize(x, i, y)`. This module proves, on the concrete LP64
CompCert 3.18 model:

* `evalScalarSetOffset`: the generated offset expression
  (`ScalarSet.clightOffsetExpression`) evaluates, and its conversion to the
  `uint32_t` parameter is `constructorNaturalValue (8 * n + k)` whenever
  `8 * n + k` fits in 32 bits;
* `CapturedLocalRead.scalarFieldType_typeOf` and
  `CapturedLocalRead.usizeType_typeOf`: a captured local of a scalar field
  type (resp. `usize`) has the setter's value type (resp. `size_t`) on LP64
  (`SourceStateTyped.localType_of_scalar` in
  `Simulation.Concrete.Lexical` gives the LCNF type of a local holding a
  source scalar);
* `scalarSetArguments_evaluate` and `usizeSetArguments_evaluate`: the
  lowered arguments of the call on a captured object local and a captured
  value local evaluate, converted to the setter's parameters, to the object's
  value, the offset or index `constructorNaturalValue`, and the value local's
  value, when the value local has the setter's value type and its value is
  canonical for it (`ValueRelation.canonical_clightValueType` gives this for
  the target value of a source scalar of the setter's type);
* `ScalarSetRuntimeLayer.scalarExternal_eq` and `.usizeExternal_eq`: the
  external payloads the reconstructed runtime header retains for the setters
  (`ScalarSet.external`, `USizeSet.external`) are those the scalar-setter
  runtime layer gives rules for;
* `GeneratedFunctionStateRelation.exists_scalarSetCall` and
  `.exists_usizeSetCall`: under a runtime that includes the scalar-setter
  layer, a source `sset` or `uset` on a heap object whose stored location is
  writable has a matching call of the setter on the object's pointer. After
  the call the generated-function state relation holds of the updated source
  state and the memory effect is one store in the object's block, which is
  not a block of the caller's locals.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Correspondence
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/-- The low 32 bits of the 64-bit word `8 * n + k` are `8 * n + k` modulo `2 ^ 32`. -/
private theorem toInt_eight_mul_add (wordIndex offset : Nat) :
    Word64.toInt .i32 .unsigned
        (Word64.add (Word64.mul (UInt64.ofNat 8) (UInt64.ofNat wordIndex))
          (UInt64.ofNat offset)) =
      UInt32.ofNat (8 * wordIndex + offset) := by
  have dvd : 2 ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  have eight64 : 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by decide : 8 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide))
  apply UInt32.toNat_inj.mp
  show (BitVec.setWidth 32 ((UInt64.ofNat 8).toBitVec * (UInt64.ofNat wordIndex).toBitVec +
      (UInt64.ofNat offset).toBitVec)).toNat = (UInt32.ofNat (8 * wordIndex + offset)).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, UInt64.toNat_toBitVec,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    UInt64.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_mod_of_dvd _ dvd, Nat.mod_eq_of_lt eight64,
    Nat.add_mod (8 * (wordIndex % 2 ^ 64) % 2 ^ 64) (offset % 2 ^ 64) (2 ^ 32),
    Nat.mod_mod_of_dvd _ dvd, Nat.mod_mod_of_dvd offset dvd,
    Nat.mul_mod 8 (wordIndex % 2 ^ 64) (2 ^ 32), Nat.mod_mod_of_dvd wordIndex dvd,
    ← Nat.mul_mod 8 wordIndex (2 ^ 32), ← Nat.add_mod (8 * wordIndex) offset (2 ^ 32)]

/-- The low 32 bits of the 64-bit word `8 * n` are `8 * n` modulo `2 ^ 32`. -/
private theorem toInt_eight_mul (wordIndex : Nat) :
    Word64.toInt .i32 .unsigned
        (Word64.mul (UInt64.ofNat 8) (UInt64.ofNat wordIndex)) =
      UInt32.ofNat (8 * wordIndex) := by
  have dvd : 2 ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  have eight64 : 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by decide : 8 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide))
  apply UInt32.toNat_inj.mp
  show (BitVec.setWidth 32 ((UInt64.ofNat 8).toBitVec * (UInt64.ofNat wordIndex).toBitVec)).toNat =
    (UInt32.ofNat (8 * wordIndex)).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_eq_of_lt eight64, Nat.mul_mod 8 (wordIndex % 2 ^ 64) (2 ^ 32),
    Nat.mod_mod_of_dvd wordIndex dvd, ← Nat.mul_mod 8 wordIndex (2 ^ 32)]

/-- `sizeof(void *)` evaluates to the `size_t` 8 on the concrete LP64 model. -/
theorem evalVoidPointerSizeOf (program : CheckedProgram) (runtime : Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) :
    ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
      (.sizeOf ScalarSet.voidPointerType
        (InitializationHeaderClight.sizeType LP64ClightContext.context))
      (.long (UInt64.ofNat 8)) :=
  evalSizeOf_of_sizeValue program runtime locals temps memory rfl

/--
The generated offset `sizeof(void *) * wordIndex + offset` of
`lean_ctor_set_<type>` evaluates on the concrete LP64 model, and its
conversion to the `uint32_t` parameter is
`constructorNaturalValue (8 * wordIndex + offset)` when `8 * wordIndex + offset`
fits in 32 bits.
-/
theorem evalScalarSetOffset
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State)
    {wordIndex offset : Nat}
    (fit : 8 * wordIndex + offset < UInt32.size) :
    ∃ value,
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps
          memory
          (ScalarSet.clightOffsetExpression LP64ClightContext.context
            wordIndex offset)
          value ∧
        (clightModel program runtime).cast value
            (ScalarSet.clightOffsetExpression LP64ClightContext.context
              wordIndex offset).typeOf
            RuntimeHeaderClight.uint32Type memory =
          some (constructorNaturalValue (8 * wordIndex + offset)) := by
  have fit32 : 8 * wordIndex + offset < 2 ^ 32 :=
    UInt32.toNat_ofNat_of_lt' fit ▸ (UInt32.ofNat (8 * wordIndex + offset)).toBitVec.isLt
  have fit63 : 8 * wordIndex + offset < 2 ^ 63 :=
    Nat.lt_of_lt_of_le fit32 (Nat.pow_le_pow_right (by decide) (by decide))
  have wordFit : wordIndex < 2 ^ 63 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_left wordIndex (by decide : 0 < 8))
        (Nat.le_add_right _ _))
      fit63
  have offsetFit : offset < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit63
  by_cases wordPositive : wordIndex > 0
  · let words :=
      Word64.mul (UInt64.ofNat 8) (emittedConstructorSizeWord wordIndex)
    have wordsEvaluation :
        ClightSemantics.EvalExpr (clightModel program runtime) locals temps
          memory
          (.binary .mul
            (.sizeOf ScalarSet.voidPointerType
              (InitializationHeaderClight.sizeType LP64ClightContext.context))
            (emittedNatLiteralClightExpr LP64ClightContext.context wordIndex)
            (InitializationHeaderClight.sizeType LP64ClightContext.context))
          (.long words) :=
      .binary (evalVoidPointerSizeOf program runtime locals temps memory)
        (evalEmittedNatLiteral (clightModel program runtime)
          LP64ClightContext.context locals temps memory wordIndex)
        (by
          simpa [Clight.Expr.typeOf, words] using
            emittedConstructorSizeMultiplication program runtime memory
              wordIndex)
    by_cases offsetPositive : offset > 0
    · let total := Word64.add words (emittedConstructorSizeWord offset)
      refine ⟨.long total, ?_, ?_⟩
      · simp only [ScalarSet.clightOffsetExpression, wordPositive,
          offsetPositive, ite_true]
        exact
          .binary wordsEvaluation
            (evalEmittedNatLiteral (clightModel program runtime)
              LP64ClightContext.context locals temps memory offset)
            (by
              simpa [Clight.Expr.typeOf, total] using
                emittedConstructorSizeAddition program runtime memory words
                  offset)
      · simp only [ScalarSet.clightOffsetExpression, wordPositive,
          offsetPositive, ite_true, Clight.Expr.typeOf]
        change
          (clightModel program runtime).cast (.long total)
              (InitializationHeaderClight.sizeType LP64ClightContext.context)
              InitializationHeaderClight.uint32Type memory =
            _
        rw [constructorSizeWordCast program runtime memory total]
        simp only [total, words, emittedConstructorSizeWord, wordFit,
          offsetFit, ite_true, toInt_eight_mul_add, constructorNaturalValue]
        rfl
    · have offset_eq : offset = 0 := Nat.eq_zero_of_not_pos offsetPositive
      subst offset_eq
      refine ⟨.long words, ?_, ?_⟩
      · simpa only [ScalarSet.clightOffsetExpression, wordPositive,
          offsetPositive, ite_true, ite_false] using wordsEvaluation
      · simp only [ScalarSet.clightOffsetExpression, wordPositive,
          offsetPositive, ite_true, ite_false, Clight.Expr.typeOf]
        change
          (clightModel program runtime).cast (.long words)
              (InitializationHeaderClight.sizeType LP64ClightContext.context)
              InitializationHeaderClight.uint32Type memory =
            _
        rw [constructorSizeWordCast program runtime memory words]
        simp only [words, emittedConstructorSizeWord, wordFit, ite_true,
          toInt_eight_mul, constructorNaturalValue, Nat.add_zero]
        rfl
  · have wordIndex_eq : wordIndex = 0 := Nat.eq_zero_of_not_pos wordPositive
    subst wordIndex_eq
    refine
      ⟨emittedNatLiteralValue (clightModel program runtime)
          LP64ClightContext.context offset, ?_, ?_⟩
    · simpa only [ScalarSet.clightOffsetExpression, wordPositive,
        ite_false] using
        evalEmittedNatLiteral (clightModel program runtime)
          LP64ClightContext.context locals temps memory offset
    · simp only [ScalarSet.clightOffsetExpression, wordPositive, ite_false]
      change
        (clightModel program runtime).cast _ _
            InitializationHeaderClight.uint32Type memory =
          _
      rw [emittedConstructorNaturalCast program runtime offset memory,
        emittedConstructorNaturalValue_of_lt offsetFit, Nat.mul_zero,
        Nat.zero_add]

/--
A captured local whose LCNF type is the scalar field type `type` has the
setter's value type `ScalarSetHeaderClight.clightValueType type`.
-/
theorem _root_.LeanCodegen.EmitC.RuntimeRefinement.CapturedLocalRead.scalarFieldType_typeOf
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement : JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    {type : ScalarFieldType}
    (read :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory argumentId sourceValue)
    (localType :
      directContext.localType argumentId = some type.supported.expr) :
    (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf =
      ScalarSetHeaderClight.clightValueType type := by
  obtain ⟨leanType, lookup, emission⟩ :=
    Direct.Context.local_source_type read.argumentEmission
  rw [localType] at lookup
  cases lookup
  rw [SupportedType.ofImpureType_eq_ok] at emission
  have surface := (Except.ok.inj emission).symm
  have translation := read.sourceTypeTranslation
  rw [surface] at translation
  cases type <;>
    simp [ScalarFieldType.supported, SupportedType.surface, ToClight.ofType,
      ToClight.intType, ToClight.ofSignedness, Pure.pure, Except.pure]
      at translation <;>
    simp [ToClight.localExpr, read.sourceKind, ← translation,
      ToClight.decayArray, Clight.Expr.typeOf,
      ScalarSetHeaderClight.clightValueType, RuntimeHeaderClight.float64Type,
      RuntimeHeaderClight.float32Type, RuntimeHeaderClight.uint8Type,
      RuntimeHeaderClight.uint16Type, RuntimeHeaderClight.uint32Type,
      RuntimeHeaderClight.uint64Type, InitializationHeaderClight.uint32Type]

/--
A captured local whose LCNF type is `usize` has the LP64 `size_t` type.
-/
theorem _root_.LeanCodegen.EmitC.RuntimeRefinement.CapturedLocalRead.usizeType_typeOf
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {refinement :
      JumpRuntimeRefinement rt model LP64ClightContext.context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory argumentId sourceValue)
    (localType :
      directContext.localType argumentId = some SupportedType.usize.expr) :
    (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf =
      InitializationHeaderClight.sizeType LP64ClightContext.context := by
  obtain ⟨leanType, lookup, emission⟩ :=
    Direct.Context.local_source_type read.argumentEmission
  rw [localType] at lookup
  cases lookup
  rw [SupportedType.ofImpureType_eq_ok] at emission
  have surface := (Except.ok.inj emission).symm
  have translation := read.sourceTypeTranslation
  rw [surface] at translation
  simp [SupportedType.surface, ToClight.ofType, ToClight.sizeType,
    LP64ClightContext.context, Surface.TargetModel.lp64, Pure.pure,
    Except.pure] at translation
  simp [ToClight.localExpr, read.sourceKind, ← translation,
    ToClight.decayArray, Clight.Expr.typeOf,
    InitializationHeaderClight.sizeType, LP64ClightContext.context,
    Surface.TargetModel.lp64]

open Lean.Compiler.LCNF in
/--
The target value of a source scalar whose type is the setter type `type` is
canonical for the setter's value parameter type.
-/
theorem ValueRelation.canonical_clightValueType
    {blocks : SourceAddress → Block}
    {scalar : SourceScalar}
    {target : Value}
    {type : ScalarFieldType}
    (relation : ValueRelation blocks (.scalar scalar) target)
    (typed : scalar.impureType = type.supported.expr) :
    Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) target := by
  cases relation <;> cases type <;>
    simp [LeanCodegen.Runtime.Scalar.impureType, ScalarFieldType.supported,
      SupportedType.expr, ImpureType.float, ImpureType.float32, ImpureType.uint8,
      ImpureType.uint16, ImpureType.uint32, ImpureType.uint64, ImpureType.usize]
      at typed <;>
    simp [Scalar.CanonicalFor, ScalarSetHeaderClight.clightValueType,
      RuntimeHeaderClight.float64Type, RuntimeHeaderClight.float32Type,
      RuntimeHeaderClight.uint8Type, RuntimeHeaderClight.uint16Type,
      RuntimeHeaderClight.uint32Type, RuntimeHeaderClight.uint64Type,
      InitializationHeaderClight.uint32Type] <;>
    apply UInt32.toNat_inj.mp <;>
    simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend] <;>
    omega

/--
The lowered arguments of a generated `lean_ctor_set_<type>` call on the
captured object local `objectRead` and the captured value local `valueRead`
evaluate on the concrete LP64 model, converted to the setter's parameters, to
the object's value, `constructorNaturalValue (8 * wordIndex + offset)` and the
value local's value, when `8 * wordIndex + offset` fits in 32 bits, the object
local has the `lean_object *` surface type, the value local has the setter's
value type, and its value is canonical for that type.
-/
theorem scalarSetArguments_evaluate
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {rt : RuntimeModel}
    {refinement :
      JumpRuntimeRefinement rt (clightModel program runtime)
        LP64ClightContext.context}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context}
    {type : ScalarFieldType}
    {identifier : Clight.Ident}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {objectId valueId : Lean.FVarId}
    {sourceObject sourceValue : rt.Value}
    {objectRead :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory objectId sourceObject}
    {valueRead :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory valueId sourceValue}
    {wordIndex offset : Nat}
    (lowering :
      ScalarSet.LoweringCertificate compatibility type identifier objectRead
        valueRead wordIndex offset)
    (objectType : objectRead.sourceSurfaceType = .leanObjectPointer)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (valueType :
      (ToClight.decayArray (ToClight.localExpr valueRead.sourceBinding)).typeOf =
        ScalarSetHeaderClight.clightValueType type)
    (canonical :
      Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type)
        valueRead.targetValue) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory lowering.clightArguments
      (ScalarSet.clightParameters LP64ClightContext.context type)
      [objectRead.targetValue,
        constructorNaturalValue (8 * wordIndex + offset),
        valueRead.targetValue] := by
  obtain ⟨offsetValue, offsetEvaluation, offsetCast⟩ :=
    evalScalarSetOffset program runtime targetLocals targetTemps memory fit
  have valueCast :
      (clightModel program runtime).cast valueRead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr valueRead.sourceBinding)).typeOf
          (ScalarSetHeaderClight.clightValueType type) memory =
        some valueRead.targetValue := by
    rw [valueType]
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      canonical
  rw [lowering.clightArguments_eq]
  exact
    .cons objectRead.evaluation (objectRead.objectPointerCast objectType) <|
      .cons offsetEvaluation offsetCast <|
      .cons valueRead.evaluation valueCast <|
      .nil

/--
The lowered arguments of a generated `lean_ctor_set_usize` call on the
captured object local `objectRead` and the captured value local `valueRead`
evaluate on the concrete LP64 model, converted to the setter's parameters, to
the object's value, `constructorNaturalValue index` and the value local's
value, when `index` is below `2 ^ 63`, the object local has the
`lean_object *` surface type, and the value local has type `size_t` and a
64-bit integer value.
-/
theorem usizeSetArguments_evaluate
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {rt : RuntimeModel}
    {refinement :
      JumpRuntimeRefinement rt (clightModel program runtime)
        LP64ClightContext.context}
    {directContext : Direct.Context}
    {compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context}
    {identifier : Clight.Ident}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {objectId valueId : Lean.FVarId}
    {sourceObject sourceValue : rt.Value}
    {objectRead :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory objectId sourceObject}
    {valueRead :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory valueId sourceValue}
    {index : Nat}
    {word : UInt64}
    (lowering :
      USizeSet.LoweringCertificate compatibility identifier objectRead
        valueRead index)
    (objectType : objectRead.sourceSurfaceType = .leanObjectPointer)
    (fit : index < 2 ^ 63)
    (valueType :
      (ToClight.decayArray (ToClight.localExpr valueRead.sourceBinding)).typeOf =
        InitializationHeaderClight.sizeType LP64ClightContext.context)
    (valueWord : valueRead.targetValue = .long word) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory lowering.clightArguments
      (USizeSet.clightParameters LP64ClightContext.context)
      [objectRead.targetValue, constructorNaturalValue index,
        valueRead.targetValue] := by
  have indexCast :
      (clightModel program runtime).cast
          (emittedNatLiteralValue (clightModel program runtime)
            LP64ClightContext.context index)
          (emittedNatLiteralClightExpr LP64ClightContext.context index).typeOf
          RuntimeHeaderClight.uint32Type memory =
        some (constructorNaturalValue index) := by
    rw [← emittedConstructorNaturalValue_of_lt fit]
    exact emittedConstructorNaturalCast program runtime index memory
  have valueCast :
      (clightModel program runtime).cast valueRead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr valueRead.sourceBinding)).typeOf
          (InitializationHeaderClight.sizeType LP64ClightContext.context)
          memory =
        some valueRead.targetValue := by
    rw [valueType, valueWord]
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      (target := InitializationHeaderClight.sizeType LP64ClightContext.context)
      (value := .long word) (memory := memory)
      (by
        simp [Scalar.CanonicalFor, InitializationHeaderClight.sizeType,
          LP64ClightContext.context, Surface.TargetModel.lp64])
  rw [lowering.clightArguments_eq]
  exact
    .cons objectRead.evaluation (objectRead.objectPointerCast objectType) <|
      .cons
        (evalEmittedNatLiteral (clightModel program runtime)
          LP64ClightContext.context targetLocals targetTemps memory index)
        indexCast <|
      .cons valueRead.evaluation valueCast <|
      .nil

namespace ScalarSetRuntimeLayer

/--
The external payload the reconstructed runtime header retains for
`lean_ctor_set_<type>` is the one the scalar-setter layer gives a rule for.
-/
theorem scalarExternal_eq (type : ScalarFieldType) :
    ScalarSet.external LP64ClightContext.context type =
      scalarExternal LP64ClightContext.context type := by
  cases type <;> rfl

/--
The external payload the reconstructed runtime header retains for
`lean_ctor_set_usize` is the one the scalar-setter layer gives a rule for.
-/
theorem usizeExternal_eq :
    USizeSet.external LP64ClightContext.context =
      usizeExternal LP64ClightContext.context :=
  rfl

end ScalarSetRuntimeLayer

namespace GeneratedFunctionStateRelation

/--
A little-endian source `sset` of `.scalar scalar` at byte `start` past word
`wordIndex` of the heap object at `address` is, for every setter type
`fieldType` and target value `target`, one store of `target` in the object's
block giving a memory `assigned`, when the stored location is writable; the
store is the assignment of `lean_ctor_set_<fieldType>` (the premise of
`scalarSetCall_steps` for the internal setter body) when
`8 * wordIndex + start` fits in 32 bits, the object's block is not a block of
the caller's locals, and at `assigned` the generated-function state relation
holds of the updated source state. No runtime layer is involved.
-/
theorem exists_scalarSetStore
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {wordIndex start : Nat}
    {scalar : SourceScalar}
    {type : Lean.Expr}
    {fieldType : ScalarFieldType}
    {target : Value}
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation
        source memory)
    (sourceSet :
      LeanCodegen.Runtime.ScalarSet .little (.heap address) wordIndex start
        (.scalar scalar) type source source')
    (offsetFit : 8 * wordIndex + start < UInt32.size)
    (writable :
      memory.validAccess (ScalarSetRuntimeLayer.valueChunk fieldType)
          (allocation.embedding address)
          (Int.ofNat (8 + (8 * wordIndex + start))) .writable =
        true) :
    ∃ assigned,
      Memory.assign program.composites
          (ScalarSetHeaderClight.clightValueType fieldType) memory
          (allocation.embedding address)
          (ScalarSetRuntimeLayer.scalarOffset (8 * wordIndex + start)) .full
          target assigned ∧
        GeneratedFunctionStateRelation ids program.composites locals
          allocation source' assigned ∧
        ¬ LocalBlock locals (allocation.embedding address) ∧
        memory.store (ScalarSetRuntimeLayer.valueChunk fieldType)
            (allocation.embedding address)
            (Int.ofNat (8 + (8 * wordIndex + start))) target =
          some assigned := by
  obtain ⟨assigned, stored⟩ :=
    Memory.State.store_exists_of_validAccess memory _ _ _ target writable
  have assignment :=
    ScalarSetRuntimeLayer.scalarAssignment_of_store
      (composites := program.composites) (type := fieldType) offsetFit stored
  have notLocal : ¬ LocalBlock locals (allocation.embedding address) := by
    cases sourceSet with
    | constructor lookup =>
        exact relation.runtime.heapBlock_not_reserved lookup
  exact
    ⟨assigned, assignment,
      relation.scalarSet sourceSet offsetFit assignment, notLocal, stored⟩

/--
A source `uset` of `word` at `size_t` field `index` of the heap object at
`address` is one store of `.long word` in the object's block giving a memory
`assigned`, when the 64-bit location at byte `8 + 8 * index` is writable; the
store is the assignment of `lean_ctor_set_usize` (the premise of
`usizeSetCall_steps` for the internal setter body) when `index` fits in 32
bits, the object's block is not a block of the caller's locals, and at
`assigned` the generated-function state relation holds of the updated source
state. No runtime layer is involved.
-/
theorem exists_usizeSetStore
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {word : UInt64}
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation
        source memory)
    (sourceSet :
      LeanCodegen.Runtime.USizeSet (.heap address) index (.scalar (.usize word))
        source source')
    (indexFit : index < UInt32.size)
    (writable :
      memory.validAccess .int64 (allocation.embedding address)
          (Int.ofNat (8 + 8 * index)) .writable =
        true) :
    ∃ assigned,
      Memory.assign program.composites
          (InitializationHeaderClight.sizeType LP64ClightContext.context)
          memory (allocation.embedding address)
          (Layout.constructorObjectFieldOffset index) .full (.long word)
          assigned ∧
        GeneratedFunctionStateRelation ids program.composites locals
          allocation source' assigned ∧
        ¬ LocalBlock locals (allocation.embedding address) ∧
        memory.store .int64 (allocation.embedding address)
            (Int.ofNat (8 + 8 * index)) (.long word) =
          some assigned := by
  obtain ⟨assigned, stored⟩ :=
    Memory.State.store_exists_of_validAccess memory _ _ _ (.long word)
      writable
  have assignment :=
    ScalarSetRuntimeLayer.usizeAssignment_of_store
      (composites := program.composites) indexFit stored
  have notLocal : ¬ LocalBlock locals (allocation.embedding address) := by
    cases sourceSet with
    | constructor lookup =>
        exact relation.runtime.heapBlock_not_reserved lookup
  exact
    ⟨assigned, assignment,
      relation.usizeSet sourceSet indexFit assignment, notLocal, stored⟩

/--
Under a runtime that includes the scalar-setter layer, a little-endian source
`sset` of `.scalar scalar` at byte `start` past word `wordIndex` of the heap
object at `address` has, for every setter type `fieldType` and target value
`target`, a call of `lean_ctor_set_<fieldType>`
on the object's pointer, `constructorNaturalValue (8 * wordIndex + start)`
and `target`, when `8 * wordIndex + start` fits in 32 bits and the stored
location of the object's block is writable. The call runs from `memory` to a
memory `assigned` that is one store of `target` in the object's block, which is
not a block of the caller's locals; at `assigned` the generated-function state
relation holds of the updated source state.
(`EmbeddedConstructorScalarHeapRelation.ofScalarSet` carries the `size_t` and
scalar area relation across the same store.)
-/
theorem exists_scalarSetCall
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {wordIndex start : Nat}
    {scalar : SourceScalar}
    {type : Lean.Expr}
    {fieldType : ScalarFieldType}
    {target : Value}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation
        source memory)
    (sourceSet :
      LeanCodegen.Runtime.ScalarSet .little (.heap address) wordIndex start
        (.scalar scalar) type source source')
    (offsetFit : 8 * wordIndex + start < UInt32.size)
    (writable :
      memory.validAccess (ScalarSetRuntimeLayer.valueChunk fieldType)
          (allocation.embedding address)
          (Int.ofNat (8 + (8 * wordIndex + start))) .writable =
        true) :
    ∃ assigned,
      runtime.externalCall
          (ScalarSetRuntimeLayer.scalarExternal LP64ClightContext.context
            fieldType)
          [.pointer (allocation.embedding address) Offset.zero,
            constructorNaturalValue (8 * wordIndex + start), target]
          memory runtime.emptyTrace .undefined assigned ∧
        GeneratedFunctionStateRelation ids program.composites locals
          allocation source' assigned ∧
        ¬ LocalBlock locals (allocation.embedding address) ∧
        memory.store (ScalarSetRuntimeLayer.valueChunk fieldType)
            (allocation.embedding address)
            (Int.ofNat (8 + (8 * wordIndex + start))) target =
          some assigned := by
  obtain ⟨assigned, assignment, laterRelation, notLocal, stored⟩ :=
    exists_scalarSetStore (fieldType := fieldType) (target := target)
      relation sourceSet offsetFit writable
  exact
    ⟨assigned,
      includes.call
        (.scalar fieldType offsetFit rfl rfl rfl rfl assignment),
      laterRelation, notLocal, stored⟩

/--
Under a runtime that includes the scalar-setter layer, a source `uset` of
`word` at `size_t` field `index` of the heap object at `address` has a call of
`lean_ctor_set_usize` on the object's pointer, `constructorNaturalValue index`
and `.long word`, when `index` fits in 32 bits and the 64-bit location at byte
`8 + 8 * index` of the object's block is writable. The call runs from `memory`
to a memory `assigned` that is one store of `.long word` in the object's
block, which is not a block of the caller's locals; at `assigned` the
generated-function state relation holds of the updated source state.
(`EmbeddedConstructorScalarHeapRelation.ofUSizeSet` carries the `size_t` and
scalar area relation across the same store.)
-/
theorem exists_usizeSetCall
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {word : UInt64}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation
        source memory)
    (sourceSet :
      LeanCodegen.Runtime.USizeSet (.heap address) index (.scalar (.usize word))
        source source')
    (indexFit : index < UInt32.size)
    (writable :
      memory.validAccess .int64 (allocation.embedding address)
          (Int.ofNat (8 + 8 * index)) .writable =
        true) :
    ∃ assigned,
      runtime.externalCall
          (ScalarSetRuntimeLayer.usizeExternal LP64ClightContext.context)
          [.pointer (allocation.embedding address) Offset.zero,
            constructorNaturalValue index, .long word]
          memory runtime.emptyTrace .undefined assigned ∧
        GeneratedFunctionStateRelation ids program.composites locals
          allocation source' assigned ∧
        ¬ LocalBlock locals (allocation.embedding address) ∧
        memory.store .int64 (allocation.embedding address)
            (Int.ofNat (8 + 8 * index)) (.long word) =
          some assigned := by
  obtain ⟨assigned, assignment, laterRelation, notLocal, stored⟩ :=
    exists_usizeSetStore relation sourceSet indexFit writable
  exact
    ⟨assigned,
      includes.call (.usize indexFit rfl rfl rfl rfl assignment),
      laterRelation, notLocal, stored⟩


end GeneratedFunctionStateRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
