/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.InitMem.Preserved
import LeanCodegen.Simulation.Concrete.Laws
import LeanCodegen.Simulation.Contract.Field

/-!
# ABI values on the concrete model

How the arguments generated code passes to runtime functions look on LP64:
constructor arguments and scalar sizes, string sizes, the memory behind literal
string arguments, and the external-call laws of reference constructors.
-/

/-!
## Concrete external-call laws for reference constructors

The concrete Clight model leaves named runtime calls behind
`Runtime.Interface.externalCall`. This module states the exact portion of that
interface needed by generated reference constructors.

The allocator law fixes its returned pointer and fresh-block memory image. The
setter law fixes the one pointer-sized assignment performed for an object
field. Traces and the setter's void result remain observationally irrelevant.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement

/-- Concrete value used for a generated unsigned natural argument. -/
def constructorNaturalValue (value : Nat) : Value :=
  .int (UInt32.ofNat value)

/--
Total value produced when an LP64 generated natural literal is converted to
the constructor ABI's `uint32_t` parameter.

Successful emission only reaches the first branch. The second
branch records the defensive signed-zero expression used by the total
emission helper outside its supported decimal-literal domain.
-/
def emittedConstructorNaturalValue (value : Nat) : Value :=
  if value < 2 ^ 63 then
    constructorNaturalValue value
  else
    constructorNaturalValue 0

/-- Total relation for generated natural constructor arguments. -/
def ConstructorNaturalRelation (source : Nat) (target : Value) : Prop :=
  target = emittedConstructorNaturalValue source

/--
For every natural `value < 2 ^ 63`, `emittedConstructorNaturalValue value` is
`constructorNaturalValue value`.
-/
@[simp]
theorem emittedConstructorNaturalValue_of_lt
    {value : Nat}
    (fit : value < 2 ^ 63) :
    emittedConstructorNaturalValue value = constructorNaturalValue value := by
  simp [emittedConstructorNaturalValue, fit]

/-- Concrete `uint32_t` scalar-byte argument to `lean_alloc_ctor`. -/
def constructorScalarSizeValue
    (usizeFields scalarBytes : Nat) : Value :=
  constructorNaturalValue
    (constructorScalarBytes usizeFields scalarBytes)

/--
The unsigned 64-bit word contributed by one total emitted natural expression
to generated `size_t` arithmetic.
-/
def emittedConstructorSizeWord (value : Nat) : UInt64 :=
  if value < 2 ^ 63 then
    UInt64.ofNat value
  else
    0

/--
The exact unsigned 64-bit word computed by the generated scalar-size
expression when at least one object field is present.
-/
def emittedConstructorScalarSizeWord
    (usizeFields scalarBytes : Nat) : UInt64 :=
  let objectBytes :=
    Word64.mul (UInt64.ofNat 8)
      (emittedConstructorSizeWord usizeFields)
  if scalarBytes = 0 then
    objectBytes
  else
    Word64.add objectBytes
      (emittedConstructorSizeWord scalarBytes)

/--
Total concrete `uint32_t` result of evaluating and converting the generated
scalar-byte expression.

When there are no object fields the generated expression is the scalar
literal itself. Otherwise it is unsigned `size_t` arithmetic followed by the
runtime parameter conversion.
-/
def emittedConstructorScalarSizeValue
    (usizeFields scalarBytes : Nat) : Value :=
  if usizeFields = 0 then
    emittedConstructorNaturalValue scalarBytes
  else
    .int
      (Word64.toInt .i32 .unsigned
        (emittedConstructorScalarSizeWord usizeFields scalarBytes))

/-- Total representation of the allocator's generated scalar-byte argument. -/
def ConstructorScalarSizeRelation
    (usizeFields scalarBytes : Nat) (target : Value) : Prop :=
  target = emittedConstructorScalarSizeValue usizeFields scalarBytes

/--
The named runtime calls used by one reference-constructor sequence have their
exact pinned LP64 memory behavior.
-/
structure ConstructorExternalCallLaws
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) : Prop where
  allocation :
    ∀ {external : Clight.ExternalFunction}
      {tag objectFields usizeFields scalarBytes : Nat}
      {memory finalMemory : Memory.State}
      {trace : runtime.Trace}
      {result : Value},
      tag < UInt32.size →
      objectFields < UInt32.size →
      constructorScalarBytes usizeFields scalarBytes < UInt32.size →
      NamedExternal LP64ClightContext.context "lean_alloc_ctor" external →
      runtime.externalCall external
          [constructorNaturalValue tag,
            constructorNaturalValue objectFields,
            constructorScalarSizeValue usizeFields scalarBytes]
          memory trace result finalMemory →
      result = .pointer memory.nextBlock Offset.zero ∧
        ConstructorAllocationMemory memory finalMemory tag objectFields
          usizeFields scalarBytes
  setter :
    ∀ {external : Clight.ExternalFunction}
      {block : Block}
      {index : Nat}
      {argument result : Value}
      {memory finalMemory : Memory.State}
      {trace : runtime.Trace},
      index < UInt32.size →
      NamedExternal LP64ClightContext.context "lean_ctor_set" external →
      runtime.externalCall external
          [.pointer block Offset.zero,
            constructorNaturalValue index,
            argument]
          memory trace result finalMemory →
      Memory.assign program.composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index)
        .full argument finalMemory

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete constructor argument representation

This module connects exact evaluation and conversion of generated constructor
arguments to the total concrete natural-number relation used by the runtime
refinement. Scalar-size arithmetic is kept in its own module.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement

/--
The concrete LP64 cast of any total emitted natural expression has the exact
value recorded by `emittedConstructorNaturalValue`.
-/
theorem emittedConstructorNaturalCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Nat)
    (memory : Memory.State) :
    (clightModel program runtime).cast
        (emittedNatLiteralValue
          (clightModel program runtime) LP64ClightContext.context value)
        (emittedNatLiteralClightExpr
          LP64ClightContext.context value).typeOf
        InitializationHeaderClight.uint32Type memory =
      some (emittedConstructorNaturalValue value) := by
  by_cases fit : value < 2 ^ 63
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    by_cases intFit : value < 2 ^ 31
    · rw [valueShape, expressionShape]
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.cast,
        classifyCast, InitializationHeaderClight.uint32Type,
        ToClight.intType, ToClight.ofSignedness,
        emittedConstructorNaturalValue, fit, constructorNaturalValue]
    · rw [valueShape, expressionShape]
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.cast,
        classifyCast, InitializationHeaderClight.uint32Type, Word64.toInt,
        Word64.lowWord, emittedConstructorNaturalValue, fit,
        constructorNaturalValue]
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64_overflow
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64_overflow
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    rw [valueShape, expressionShape]
    simp [Clight.Expr.typeOf, clightModel, Scalar.cast, classifyCast,
      InitializationHeaderClight.uint32Type, ToClight.intType,
      ToClight.ofSignedness, emittedConstructorNaturalValue, fit,
      constructorNaturalValue]

/--
Conversion of any total LP64 emitted natural expression to `uint32_t`
produces its exact constructor ABI value.
-/
theorem constructorNaturalRelation_of_cast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {value : Nat}
    {memory : Memory.State}
    {converted : Value}
    (cast :
      (clightModel program runtime).cast
          (emittedNatLiteralValue
            (clightModel program runtime) LP64ClightContext.context value)
          (emittedNatLiteralClightExpr
            LP64ClightContext.context value).typeOf
          InitializationHeaderClight.uint32Type memory =
        some converted) :
    ConstructorNaturalRelation value converted := by
  rw [emittedConstructorNaturalCast program runtime value memory] at cast
  injection cast with converted_eq
  exact converted_eq.symm

section ArgumentRelations

variable (program : CheckedProgram) (runtime : Runtime.Interface)
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
  {memory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
  (arguments :
    ConstructorAllocationExecution.ArgumentExecution
      (clightModel program runtime) LP64ClightContext.context targetLocals
      targetTemps memory info)

/-- The allocator's converted tag satisfies the total natural relation. -/
theorem ConstructorAllocationExecution.ArgumentExecution.tagRelated :
    ConstructorNaturalRelation info.cidx arguments.tagValue :=
  constructorNaturalRelation_of_cast program runtime arguments.tagCast

/-- The allocator's converted object-field count satisfies the same relation. -/
theorem ConstructorAllocationExecution.ArgumentExecution.sizeRelated :
    ConstructorNaturalRelation info.size arguments.sizeValue :=
  constructorNaturalRelation_of_cast program runtime arguments.sizeCast

end ArgumentRelations

/--
Either generated setter form exposes the exact three-value ABI list and a
converted index satisfying the total natural relation.
-/
theorem ObjectSetRuntime.SetterArguments.constructorRepresentation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {objectValue argumentValue : Value}
    {index : Nat}
    {memory : Memory.State}
    {argumentValues : List Value}
    (arguments :
      ObjectSetRuntime.SetterArguments
        (clightModel program runtime) LP64ClightContext.context objectValue
        argumentValue index memory argumentValues) :
    ∃ indexValue,
      argumentValues = [objectValue, indexValue, argumentValue] ∧
        ConstructorNaturalRelation index indexValue := by
  cases arguments with
  | fvar arguments =>
      exact
        ObjectSetExecution.FVarCallArguments.rec
          (motive := fun values _ =>
            ∃ indexValue,
              values = [objectValue, indexValue, argumentValue] ∧
                ConstructorNaturalRelation index indexValue)
          (fun convertedIndex _objectType _objectCast indexCast _valueType
              _valueCast =>
            ⟨convertedIndex, rfl,
              constructorNaturalRelation_of_cast program runtime indexCast⟩)
          arguments
  | erased arguments =>
      exact
        ObjectSetExecution.ErasedCallArguments.rec
          (motive := fun values _ =>
            ∃ indexValue,
              values = [objectValue, indexValue, argumentValue] ∧
                ConstructorNaturalRelation index indexValue)
          (fun convertedIndex _objectType _objectCast indexCast
              _boxResultCast =>
            ⟨convertedIndex, rfl,
              constructorNaturalRelation_of_cast program runtime indexCast⟩)
          arguments

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete constructor scalar-size representation

This module executes the exact Clight expression generated for the scalar-byte
argument of `lean_alloc_ctor`.

The proof is total over natural inputs. Unsupported decimal literals therefore
follow the emitter's signed-zero fallback, while `size_t` multiplication and
addition retain their unsigned 64-bit modular semantics. Separate bounded
lemmas later connect reachable constructor metadata to the ordinary
`8 * usize + scalarBytes` ABI value.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement

/--
For every natural `value < 2 ^ 63`, `emittedConstructorSizeWord value` is `UInt64.ofNat value`.
-/
@[simp]
theorem emittedConstructorSizeWord_of_lt
    {value : Nat}
    (fit : value < 2 ^ 63) :
    emittedConstructorSizeWord value = UInt64.ofNat value := by
  simp [emittedConstructorSizeWord, fit]

/--
Within the generated literal domain, the total C scalar-size value is exactly
the constructor ABI value obtained from `8 * usizeFields + scalarBytes`.
-/
theorem emittedConstructorScalarSizeValue_eq_constructorScalarSizeValue
    {usizeFields scalarBytes : Nat}
    (usizeFit : usizeFields < 2 ^ 63)
    (scalarFit : scalarBytes < 2 ^ 63) :
    emittedConstructorScalarSizeValue usizeFields scalarBytes =
      constructorScalarSizeValue usizeFields scalarBytes := by
  by_cases usizeZero : usizeFields = 0
  · subst usizeFields
    simp [emittedConstructorScalarSizeValue,
      emittedConstructorNaturalValue, constructorScalarSizeValue,
      constructorNaturalValue, constructorScalarBytes, scalarFit]
  · have usizeWord :
        emittedConstructorSizeWord usizeFields =
          UInt64.ofNat usizeFields :=
      emittedConstructorSizeWord_of_lt usizeFit
    have scalarWord :
        emittedConstructorSizeWord scalarBytes =
          UInt64.ofNat scalarBytes :=
      emittedConstructorSizeWord_of_lt scalarFit
    have totalWord :
        emittedConstructorScalarSizeWord usizeFields scalarBytes =
          UInt64.ofNat (8 * usizeFields + scalarBytes) := by
      unfold emittedConstructorScalarSizeWord
      rw [usizeWord]
      by_cases scalarZero : scalarBytes = 0
      · subst scalarBytes
        rw [ite_eq_left rfl]
        rw [Word64.mul_ofNat]
        rfl
      · rw [ite_eq_right scalarZero, scalarWord]
        rw [Word64.mul_ofNat, Word64.add_ofNat]
    unfold emittedConstructorScalarSizeValue
    rw [ite_eq_right usizeZero, totalWord]
    unfold constructorScalarSizeValue constructorNaturalValue
      constructorScalarBytes
    rw [Word64.toInt_i32_unsigned_ofNat]

/--
Multiplying `sizeof(size_t)` by a total emitted natural expression computes
the exact unsigned 64-bit word used by the generated allocation expression.
-/
theorem emittedConstructorSizeMultiplication
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : Nat) :
    (clightModel program runtime).binary .mul
        (.long (UInt64.ofNat 8))
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        (emittedNatLiteralValue
          (clightModel program runtime) LP64ClightContext.context value)
        (emittedNatLiteralClightExpr
          LP64ClightContext.context value).typeOf
        memory =
      some
        (.long
          (Word64.mul (UInt64.ofNat 8)
            (emittedConstructorSizeWord value))) := by
  by_cases fit : value < 2 ^ 63
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    by_cases intFit : value < 2 ^ 31
    · rw [valueShape, expressionShape]
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.binary,
        Scalar.binaryArithmetic, Scalar.evaluateWord64, Scalar.cast,
        classifyBinaryArithmetic, binaryArithmeticType, classifyCast,
        InitializationHeaderClight.sizeType, LP64ClightContext.context,
        Surface.TargetModel.lp64, ToClight.intType, ToClight.ofSignedness,
        emittedConstructorSizeWord, fit]
      rw [Word32.toLong_signed_ofNat intFit]
    · rw [valueShape, expressionShape]
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.binary,
        Scalar.binaryArithmetic, Scalar.evaluateWord64, Scalar.cast,
        classifyBinaryArithmetic, binaryArithmeticType, classifyCast,
        InitializationHeaderClight.sizeType, LP64ClightContext.context,
        Surface.TargetModel.lp64, emittedConstructorSizeWord, fit]
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64_overflow
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64_overflow
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    rw [valueShape, expressionShape]
    simp [Clight.Expr.typeOf, clightModel, Scalar.binary,
      Scalar.binaryArithmetic, Scalar.evaluateWord64, Scalar.cast,
      classifyBinaryArithmetic, binaryArithmeticType, classifyCast,
      InitializationHeaderClight.sizeType, LP64ClightContext.context,
      Surface.TargetModel.lp64, ToClight.intType, ToClight.ofSignedness,
      emittedConstructorSizeWord, fit]
    change
      Word64.mul 8
          (Word32.toLong .signed (UInt32.ofNat 0)) =
        Word64.mul 8 (UInt64.ofNat 0)
    rw [Word32.toLong_signed_ofNat (value := 0) (Nat.two_pow_pos 31)]

/--
Adding a total emitted natural expression to an unsigned `size_t` word
computes the exact modular word used by the generated allocation expression.
-/
theorem emittedConstructorSizeAddition
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (left : UInt64)
    (value : Nat) :
    (clightModel program runtime).binary .add
        (.long left)
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        (emittedNatLiteralValue
          (clightModel program runtime) LP64ClightContext.context value)
        (emittedNatLiteralClightExpr
          LP64ClightContext.context value).typeOf
        memory =
      some
        (.long
          (Word64.add left (emittedConstructorSizeWord value))) := by
  by_cases fit : value < 2 ^ 63
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    by_cases intFit : value < 2 ^ 31
    · rw [valueShape, expressionShape]
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.binary,
        Scalar.add, Scalar.binaryArithmetic, Scalar.evaluateWord64,
        Scalar.cast, classifyAdd, classifyBinaryArithmetic,
        binaryArithmeticType, classifyCast, typeConversion,
        removeAttributes, changeAttributes,
        InitializationHeaderClight.sizeType, LP64ClightContext.context,
        Surface.TargetModel.lp64, ToClight.intType, ToClight.ofSignedness,
        emittedConstructorSizeWord, fit]
      rw [Word32.toLong_signed_ofNat intFit]
    · rw [valueShape, expressionShape]
      simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.binary,
        Scalar.add, Scalar.binaryArithmetic, Scalar.evaluateWord64,
        Scalar.cast, classifyAdd, classifyBinaryArithmetic,
        binaryArithmeticType, classifyCast, typeConversion,
        removeAttributes, changeAttributes,
        InitializationHeaderClight.sizeType, LP64ClightContext.context,
        Surface.TargetModel.lp64, emittedConstructorSizeWord, fit]
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64_overflow
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64_overflow
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    rw [valueShape, expressionShape]
    simp [Clight.Expr.typeOf, clightModel, Scalar.binary, Scalar.add,
      Scalar.binaryArithmetic, Scalar.evaluateWord64, Scalar.cast,
      classifyAdd, classifyBinaryArithmetic, binaryArithmeticType,
      classifyCast, typeConversion, removeAttributes, changeAttributes,
      InitializationHeaderClight.sizeType, LP64ClightContext.context,
      Surface.TargetModel.lp64, ToClight.intType, ToClight.ofSignedness,
      emittedConstructorSizeWord, fit]
    change
      Word64.add left
          (Word32.toLong .signed (UInt32.ofNat 0)) =
        Word64.add left (UInt64.ofNat 0)
    rw [Word32.toLong_signed_ofNat (value := 0) (Nat.two_pow_pos 31)]

/-- `sizeof(t)` evaluates to `n` in the concrete model whenever the model's size
value of `t` is the offset `n`; the `sizeof` facts below are its instances. -/
theorem evalSizeOf_of_sizeValue (program : CheckedProgram) (runtime : Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) {measured type : Clight.CType} {size : Nat}
    (sized : (clightModel program runtime).sizeValue ((clightModel program runtime).sizeOf measured) =
      .long (Offset.ofInt (Int.ofNat size))) :
    ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
      (.sizeOf measured type) (.long (UInt64.ofNat size)) := by
  have evaluation := ClightSemantics.EvalExpr.sizeOf (model := clightModel program runtime)
    (locals := locals) (temps := temps) (memory := memory) (measured := measured) (type := type)
  rwa [sized, Offset.ofInt_natCast] at evaluation

/-- Evaluation of `sizeof(size_t)` in the pinned LP64 model. -/
theorem evalConstructorSizeOf (program : CheckedProgram) (runtime : Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) :
    ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
      (.sizeOf
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        (InitializationHeaderClight.sizeType LP64ClightContext.context))
      (.long (UInt64.ofNat 8)) :=
  evalSizeOf_of_sizeValue program runtime locals temps memory rfl

/-- Conversion of an unsigned `size_t` word to the allocator parameter. -/
theorem constructorSizeWordCast
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (word : UInt64) :
    (clightModel program runtime).cast
        (.long word)
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        InitializationHeaderClight.uint32Type memory =
      some (.int (Word64.toInt .i32 .unsigned word)) := by
  simp [clightModel, Scalar.cast, classifyCast,
    InitializationHeaderClight.sizeType,
    InitializationHeaderClight.uint32Type, LP64ClightContext.context,
    Surface.TargetModel.lp64]

/--
The concrete model provides the exact scalar-size argument execution for all
natural inputs.
-/
theorem constructorScalarSizeArgumentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    (usizeFields scalarBytes : Nat) :
    Nonempty
      (ConstructorAllocationExecution.ScalarSizeArgumentExecution
        (clightModel program runtime) LP64ClightContext.context targetLocals
        targetTemps memory usizeFields scalarBytes) := by
  by_cases usizeZero : usizeFields = 0
  · refine ⟨{
      rawValue :=
        emittedNatLiteralValue
          (clightModel program runtime) LP64ClightContext.context scalarBytes
      convertedValue := emittedConstructorNaturalValue scalarBytes
      evaluates := ?_
      cast := ?_
    }⟩
    · simpa [ConstructorAllocation.clightScalarSizeExpression, usizeZero] using
        (evalEmittedNatLiteral
          (clightModel program runtime) LP64ClightContext.context targetLocals
          targetTemps memory scalarBytes)
    · simp only [ConstructorAllocation.clightScalarSizeExpression, usizeZero,
        ite_eq_left]
      exact
        emittedConstructorNaturalCast program runtime scalarBytes memory
  · let objectBytes :=
      Word64.mul (UInt64.ofNat 8)
        (emittedConstructorSizeWord usizeFields)
    have objectBytesEvaluation :
        ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
          targetTemps memory
          (.binary .mul
            (.sizeOf
              (InitializationHeaderClight.sizeType
                LP64ClightContext.context)
              (InitializationHeaderClight.sizeType
                LP64ClightContext.context))
            (emittedNatLiteralClightExpr
              LP64ClightContext.context usizeFields)
            (InitializationHeaderClight.sizeType LP64ClightContext.context))
          (.long objectBytes) := by
      exact
        .binary
          (evalConstructorSizeOf program runtime targetLocals targetTemps
            memory)
          (evalEmittedNatLiteral
            (clightModel program runtime) LP64ClightContext.context
            targetLocals targetTemps memory usizeFields)
          (by
            simpa [Clight.Expr.typeOf, objectBytes] using
              emittedConstructorSizeMultiplication
                program runtime memory usizeFields)
    by_cases scalarZero : scalarBytes = 0
    · refine ⟨{
        rawValue := .long objectBytes
        convertedValue :=
          .int (Word64.toInt .i32 .unsigned objectBytes)
        evaluates := ?_
        cast := ?_
      }⟩
      · simpa [ConstructorAllocation.clightScalarSizeExpression, usizeZero,
          scalarZero] using objectBytesEvaluation
      · simp only [ConstructorAllocation.clightScalarSizeExpression,
          usizeZero, scalarZero, ite_false, ite_eq_left]
        change
          (clightModel program runtime).cast
              (.long objectBytes)
              (InitializationHeaderClight.sizeType LP64ClightContext.context)
              InitializationHeaderClight.uint32Type memory =
            some (.int (Word64.toInt .i32 .unsigned objectBytes))
        exact constructorSizeWordCast program runtime memory objectBytes
    · let totalBytes :=
        Word64.add objectBytes
          (emittedConstructorSizeWord scalarBytes)
      have totalBytesEvaluation :
          ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
            targetTemps memory
            (.binary .add
              (.binary .mul
                (.sizeOf
                  (InitializationHeaderClight.sizeType
                    LP64ClightContext.context)
                  (InitializationHeaderClight.sizeType
                    LP64ClightContext.context))
                (emittedNatLiteralClightExpr
                  LP64ClightContext.context usizeFields)
                (InitializationHeaderClight.sizeType
                  LP64ClightContext.context))
              (emittedNatLiteralClightExpr
                LP64ClightContext.context scalarBytes)
              (InitializationHeaderClight.sizeType LP64ClightContext.context))
            (.long totalBytes) := by
        exact
          .binary objectBytesEvaluation
            (evalEmittedNatLiteral
              (clightModel program runtime) LP64ClightContext.context
              targetLocals targetTemps memory scalarBytes)
            (by
              simpa [Clight.Expr.typeOf, totalBytes] using
                emittedConstructorSizeAddition
                  program runtime memory objectBytes scalarBytes)
      refine ⟨{
        rawValue := .long totalBytes
        convertedValue :=
          .int (Word64.toInt .i32 .unsigned totalBytes)
        evaluates := ?_
        cast := ?_
      }⟩
      · simpa [ConstructorAllocation.clightScalarSizeExpression, usizeZero,
          scalarZero] using totalBytesEvaluation
      · simp only [ConstructorAllocation.clightScalarSizeExpression,
          usizeZero, scalarZero, ite_false]
        change
          (clightModel program runtime).cast
              (.long totalBytes)
              (InitializationHeaderClight.sizeType LP64ClightContext.context)
              InitializationHeaderClight.uint32Type memory =
            some (.int (Word64.toInt .i32 .unsigned totalBytes))
        exact constructorSizeWordCast program runtime memory totalBytes

/-- Evaluation of a generated LP64 natural expression has its canonical value. -/
theorem evalEmittedConstructorNatural_unique
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {value : Nat}
    {result : Value}
    (evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps memory
        (emittedNatLiteralClightExpr LP64ClightContext.context value)
        result) :
    result =
      emittedNatLiteralValue
        (clightModel program runtime) LP64ClightContext.context value := by
  by_cases fit : value < 2 ^ 63
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    by_cases intFit : value < 2 ^ 31
    · rw [expressionShape] at evaluation
      simp only [ite_eq_left intFit] at evaluation
      rw [evaluation.constInt_value]
      simp [valueShape, intFit]
      rfl
    · rw [expressionShape] at evaluation
      simp only [ite_eq_right intFit] at evaluation
      rw [evaluation.constLong_value]
      simp [valueShape, intFit]
      rfl
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64_overflow
        LP64ClightContext.context value rfl fit
    have valueShape :=
      emittedNatLiteralValue_lp64_overflow
        (clightModel program runtime) LP64ClightContext.context value rfl fit
    rw [expressionShape] at evaluation
    rw [evaluation.constInt_value]
    exact valueShape.symm

/-- Evaluation of the pinned `sizeof(size_t)` expression has value eight. -/
theorem evalConstructorSizeOf_unique
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {result : Value}
    (evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps memory
        (.sizeOf
          (InitializationHeaderClight.sizeType LP64ClightContext.context)
          (InitializationHeaderClight.sizeType LP64ClightContext.context))
        result) :
    result = .long (UInt64.ofNat 8) := by
  rw [evaluation.sizeOf_value]
  change
    Value.long (Offset.ofInt (Int.ofNat 8)) =
      Value.long (UInt64.ofNat 8)
  rw [Offset.ofInt_natCast]

/-- The multiplication subexpression has its canonical modular result. -/
theorem evalConstructorObjectBytes_unique
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {usizeFields : Nat}
    {result : Value}
    (evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps memory
        (.binary .mul
          (.sizeOf
            (InitializationHeaderClight.sizeType LP64ClightContext.context)
            (InitializationHeaderClight.sizeType LP64ClightContext.context))
          (emittedNatLiteralClightExpr
            LP64ClightContext.context usizeFields)
          (InitializationHeaderClight.sizeType LP64ClightContext.context))
        result) :
    result =
      .long
        (Word64.mul (UInt64.ofNat 8)
          (emittedConstructorSizeWord usizeFields)) := by
  obtain
      ⟨leftValue, rightValue, leftEvaluation, rightEvaluation,
        operation⟩ :=
    evaluation.binary_components
  have left_eq :=
    evalConstructorSizeOf_unique program runtime leftEvaluation
  have right_eq :=
    evalEmittedConstructorNatural_unique program runtime rightEvaluation
  subst leftValue
  subst rightValue
  have expected :=
    emittedConstructorSizeMultiplication
      program runtime memory usizeFields
  change
    @Eq (clightModel program runtime).Value result
      (.long
        (Word64.mul (UInt64.ofNat 8)
          (emittedConstructorSizeWord usizeFields)))
  exact Option.some.inj (operation.symm.trans expected)

/-- The complete nonzero-`usize` expression has its canonical modular result. -/
theorem evalConstructorTotalBytes_unique
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {usizeFields scalarBytes : Nat}
    {result : Value}
    (evaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps memory
        (.binary .add
          (.binary .mul
            (.sizeOf
              (InitializationHeaderClight.sizeType LP64ClightContext.context)
              (InitializationHeaderClight.sizeType LP64ClightContext.context))
            (emittedNatLiteralClightExpr
              LP64ClightContext.context usizeFields)
            (InitializationHeaderClight.sizeType LP64ClightContext.context))
          (emittedNatLiteralClightExpr
            LP64ClightContext.context scalarBytes)
          (InitializationHeaderClight.sizeType LP64ClightContext.context))
        result) :
    result =
      .long
        (Word64.add
          (Word64.mul (UInt64.ofNat 8)
            (emittedConstructorSizeWord usizeFields))
          (emittedConstructorSizeWord scalarBytes)) := by
  obtain
      ⟨leftValue, rightValue, leftEvaluation, rightEvaluation,
        operation⟩ :=
    evaluation.binary_components
  have left_eq :=
    evalConstructorObjectBytes_unique program runtime leftEvaluation
  have right_eq :=
    evalEmittedConstructorNatural_unique program runtime rightEvaluation
  subst leftValue
  subst rightValue
  have expected :=
    emittedConstructorSizeAddition program runtime memory
      (Word64.mul (UInt64.ofNat 8)
        (emittedConstructorSizeWord usizeFields))
      scalarBytes
  change
    @Eq (clightModel program runtime).Value result
      (.long
        (Word64.add
          (Word64.mul (UInt64.ofNat 8)
            (emittedConstructorSizeWord usizeFields))
          (emittedConstructorSizeWord scalarBytes)))
  exact Option.some.inj (operation.symm.trans expected)

/--
Every scalar-size execution certificate exposes the total concrete relation
used by constructor runtime refinement.
-/
theorem ConstructorAllocationExecution.ScalarSizeArgumentExecution.related
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {usizeFields scalarBytes : Nat}
    (arguments :
      ConstructorAllocationExecution.ScalarSizeArgumentExecution
        (clightModel program runtime) LP64ClightContext.context targetLocals
        targetTemps memory usizeFields scalarBytes) :
    ConstructorScalarSizeRelation
      usizeFields scalarBytes arguments.convertedValue := by
  unfold ConstructorScalarSizeRelation
  by_cases usizeZero : usizeFields = 0
  · have raw_eq :=
      evalEmittedConstructorNatural_unique program runtime
        (by
          simpa [ConstructorAllocation.clightScalarSizeExpression,
            usizeZero] using arguments.evaluates)
    have expectedCast :=
      emittedConstructorNaturalCast program runtime scalarBytes memory
    have cast_eq := arguments.cast
    rw [raw_eq] at cast_eq
    simp only [ConstructorAllocation.clightScalarSizeExpression,
      usizeZero, ite_eq_left] at cast_eq
    rw [expectedCast] at cast_eq
    injection cast_eq with converted_eq
    simpa [emittedConstructorScalarSizeValue, usizeZero] using
      converted_eq.symm
  · let objectBytes :=
      Word64.mul (UInt64.ofNat 8)
        (emittedConstructorSizeWord usizeFields)
    by_cases scalarZero : scalarBytes = 0
    · have raw_eq :
          arguments.rawValue = .long objectBytes := by
        exact
          evalConstructorObjectBytes_unique program runtime
            (by
              simpa [ConstructorAllocation.clightScalarSizeExpression,
                usizeZero, scalarZero, objectBytes] using
                arguments.evaluates)
      have expectedCast :=
        constructorSizeWordCast program runtime memory objectBytes
      have cast_eq := arguments.cast
      rw [raw_eq] at cast_eq
      simp [ConstructorAllocation.clightScalarSizeExpression,
        usizeZero, scalarZero, Clight.Expr.typeOf] at cast_eq
      rw [expectedCast] at cast_eq
      injection cast_eq with converted_eq
      simpa [emittedConstructorScalarSizeValue,
        emittedConstructorScalarSizeWord, usizeZero, scalarZero,
        objectBytes] using converted_eq.symm
    · let totalBytes :=
        Word64.add objectBytes
          (emittedConstructorSizeWord scalarBytes)
      have raw_eq :
          arguments.rawValue = .long totalBytes := by
        exact
          evalConstructorTotalBytes_unique program runtime
            (by
              simpa [ConstructorAllocation.clightScalarSizeExpression,
                usizeZero, scalarZero, objectBytes, totalBytes] using
                arguments.evaluates)
      have expectedCast :=
        constructorSizeWordCast program runtime memory totalBytes
      have cast_eq := arguments.cast
      rw [raw_eq] at cast_eq
      simp [ConstructorAllocation.clightScalarSizeExpression,
        usizeZero, scalarZero, Clight.Expr.typeOf] at cast_eq
      rw [expectedCast] at cast_eq
      injection cast_eq with converted_eq
      simpa [emittedConstructorScalarSizeValue,
        emittedConstructorScalarSizeWord, usizeZero, scalarZero,
        objectBytes, totalBytes] using converted_eq.symm

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete memory behind literal string arguments

Generated natural and string runtime calls both pass the address of an
immutable complete-program string global. This module identifies the exact
concrete block denoted by that evaluated address and transports the global's
NUL-terminated UTF-8 readback to the current memory.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
A concrete literal-call pointer denotes a valid block whose bytes are the
exact generated C string for the source value.
-/
def LiteralStringArgumentMemory
    (memory : Memory.State)
    (pointerValue : Value)
    (value : String) : Prop :=
  ∃ block : Block,
    pointerValue = .pointer block Offset.zero ∧
    memory.validBlock block ∧
    Global.GeneratedStringReadback memory block value

/--
A pointer that a generated string-literal address expression evaluates to
denotes a valid block holding the generated C string for the value, when
the string global is a member of the program and no local shadows it.
-/
theorem literalStringArgumentMemory_of_address
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (context : ToClight.Context)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {value : String}
    {identifier : Clight.Ident}
    {pointerValue : Value}
    (baseline :
      Global.ProgramMemoryBaseline program.input memory)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal context identifier value ∈
        program.input.definitions)
    (localAbsent :
      locals identifier = none)
    (pointer :
      ClightSemantics.EvalExpr
        (clightModel program runtime) locals temps memory
        (LiteralStringLowering.clightExpr context value identifier)
        pointerValue) :
    LiteralStringArgumentMemory memory pointerValue value := by
  rcases
      baseline.generatedStringReadback
        context identifier value namesNodup member with
    ⟨block, symbol, valid, readback⟩
  have modelSymbol :
      (clightModel program runtime).findSymbol identifier =
        some block := by
    simpa [clightModel] using symbol
  have pointerValue_eq :
      pointerValue =
        (clightModel program runtime).pointerValue
          block (clightModel program runtime).zeroOffset :=
    ClightSemantics.EvalExpr.addressOf_variable_value_of_global
      (by
        simpa [LiteralStringLowering.clightExpr] using pointer)
      localAbsent modelSymbol
  exact
    ⟨block, by simpa [clightModel] using pointerValue_eq,
      valid, readback⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Concrete representation of generated string-size arguments

On the pinned LP64 target, both `size_t` arguments to
`lean_mk_string_unchecked` are unsigned 64-bit values. This module proves that
a successfully emitted nonnegative decimal literal casts to the exact
`UInt64.ofNat` word, across both the signed-`int` and signed-`long` source
literal shapes.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement

/-- Concrete `size_t` cast of a representable generated natural literal. -/
theorem emittedNatLiteralSizeCast_of_lt
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (value : Nat)
    (fit : value < 2 ^ 63) :
    (clightModel program runtime).cast
        (emittedNatLiteralValue
          (clightModel program runtime) LP64ClightContext.context value)
        (emittedNatLiteralClightExpr
          LP64ClightContext.context value).typeOf
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory =
      some (.long (UInt64.ofNat value)) := by
  have expressionShape :=
    emittedNatLiteralClightExpr_lp64
      LP64ClightContext.context value rfl fit
  have valueShape :=
    emittedNatLiteralValue_lp64
      (clightModel program runtime) LP64ClightContext.context value rfl fit
  by_cases intFit : value < 2 ^ 31
  · rw [valueShape, expressionShape]
    simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.cast,
      classifyCast, InitializationHeaderClight.sizeType,
      LP64ClightContext.context, Surface.TargetModel.lp64,
      ToClight.intType, ToClight.ofSignedness]
    exact Word32.toLong_signed_ofNat intFit
  · rw [valueShape, expressionShape]
    simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.cast,
      classifyCast, InitializationHeaderClight.sizeType,
      LP64ClightContext.context, Surface.TargetModel.lp64]

/-- Exact values passed as the two generated `size_t` string arguments. -/
structure StringArgumentValues
    (text : String)
    (byteValue lengthValue : Value) : Prop where
  byteValue_eq :
    byteValue = .long (UInt64.ofNat text.utf8ByteSize)
  lengthValue_eq :
    lengthValue = .long (UInt64.ofNat text.length)

namespace LiteralCallExecution.StringArgumentExecution

/--
Recover the exact concrete size words from the two checked casts recorded by
the generated argument execution.
-/
theorem values
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {text : String}
    {identifier : Clight.Ident}
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps memory text identifier)
    (byteFit : text.utf8ByteSize < 2 ^ 63)
    (lengthFit : text.length < 2 ^ 63) :
    StringArgumentValues text argument.byteValue argument.lengthValue := by
  have byte :=
    emittedNatLiteralSizeCast_of_lt program runtime memory
      text.utf8ByteSize byteFit
  have lengthEq :=
    emittedNatLiteralSizeCast_of_lt program runtime memory
      text.length lengthFit
  exact {
    byteValue_eq :=
      Option.some.inj (argument.byteCast.symm.trans byte)
    lengthValue_eq :=
      Option.some.inj (argument.lengthCast.symm.trans lengthEq)
  }

end LiteralCallExecution.StringArgumentExecution

end LeanCodegen.CompCert.V318.Concrete.Runtime
