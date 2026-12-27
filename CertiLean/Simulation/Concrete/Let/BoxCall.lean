/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Inline
public import CertiLean.Simulation.Concrete.Layers
public import CertiLean.Simulation.Let.BoxLowering

/-!
# Concrete scalar-boxing calls

The generated argument, the helper outcome and the assignment of a scalar-boxing
call on the concrete model.
-/

@[expose] public section

/-!
## World-indexed generated arguments for scalar boxing

An explicit scalar-boxing let passes one captured generated local to the
selected runtime helper. This module discharges that call-site boundary for
the concrete LP64 model:

* the checked compiler-local lookup determines the exact emitted scalar type;
* the current `BlockAllocation` relation determines the concrete local value;
* CompCert's argument conversion produces the exact helper argument;
* the singleton generated argument list evaluates with that converted value.

The theorem is indexed by the source `BoxEvaluation`. Consequently its seven
branches are exhaustive over the scalar-boxing table.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ScalarBoxing

namespace ScalarBoxingArgumentExecution

open CertiLean.EmitC.Correspondence (ScalarBoxingType)

/-- The seven scalar-boxing rows have pairwise distinct source types. -/
theorem scalarBoxingType_expr_injective :
    Function.Injective Correspondence.ScalarBoxingType.expr := by
  intro left right equality
  have surfaceEquality : left.surface = right.surface := by
    have emittedEquality :=
      congrArg Direct.ofImpureType equality
    simpa [Correspondence.ScalarBoxingType.expr,
      Correspondence.ScalarBoxingType.surface] using emittedEquality
  cases left <;> cases right <;>
    simp_all [
      Correspondence.ScalarBoxingType.supported,
      Correspondence.ScalarBoxingType.surface,
      Correspondence.SupportedType.surface]

/-- Exact value passed to the selected LP64 scalar-boxing helper. -/
def argumentValue : Runtime.Scalar → Value
  | .uint8 value =>
      .long (UInt64.ofNat value.toNat)
  | .uint16 value =>
      .long (UInt64.ofNat value.toNat)
  | .uint32 value =>
      .int value
  | .uint64 value =>
      .long value
  | .usize value =>
      .long value
  | .floatBits bits =>
      .float bits
  | .float32Bits bits =>
      .single bits

/-- Execution of the generated singleton boxing argument. -/
structure Execution
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (type : ScalarBoxingType) : Type where
  value : Value
  cast :
    (clightModel program runtime).cast read.targetValue
        (ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)).typeOf
        (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context type)
        memory =
      some value
  evaluates :
    ClightSemantics.EvalExprList (clightModel program runtime)
      targetLocals targetTemps memory
      [ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)]
      (boxClightParameters LP64ClightContext.context type)
      [value]

/--
An exact argument execution remembers the source scalar that selected the
finite boxing row and the canonical concrete value passed to that helper.
-/
structure CanonicalExecution
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (type : ScalarBoxingType) : Type where
  scalar : Runtime.Scalar
  sourceValue_eq :
    sourceValue = .scalar scalar
  scalarType_eq :
    scalar.impureType = type.expr
  execution : Execution read type
  value_eq :
    execution.value = argumentValue scalar

namespace Execution

/-- Package one checked cast with the captured-local evaluation. -/
def ofCast
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (type : ScalarBoxingType)
    (value : Value)
    (cast :
      (clightModel program runtime).cast read.targetValue
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)).typeOf
          (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context type)
          memory =
        some value) :
    Execution read type where
  value := value
  cast := cast
  evaluates := by
    rw [boxClightParameters_eq]
    exact .cons read.evaluation cast .nil

end Execution

/--
The compiler-local lookup fixes the Surface-C type carried by the captured
generated local.
-/
theorem sourceSurfaceType_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (type : ScalarBoxingType)
    (typeLookup :
      directContext.localType valueId = some type.expr) :
    read.sourceSurfaceType = type.surface := by
  have emitted :=
    Direct.Context.local_type read.argumentEmission typeLookup
  have canonical :
      Direct.ofImpureType type.expr = .ok type.surface :=
    Correspondence.SupportedType.ofImpureType_eq_ok type.supported
  rw [canonical] at emitted
  exact (Except.ok.inj emitted).symm

/-- Clight type of a captured scalar before helper-argument conversion. -/
def sourceClightType : ScalarBoxingType → Clight.CType
  | .uint8 =>
      RuntimeHeaderClight.uint8Type
  | .uint16 =>
      RuntimeHeaderClight.uint16Type
  | .uint32 =>
      RuntimeHeaderClight.uint32Type
  | .uint64 =>
      RuntimeHeaderClight.uint64Type
  | .usize =>
      InitializationHeaderClight.sizeType LP64ClightContext.context
  | .float =>
      RuntimeHeaderClight.float64Type
  | .float32 =>
      RuntimeHeaderClight.float32Type

/--
The generated-local binding stores the exact Clight translation of its
checked scalar source type.
-/
theorem sourceBindingType_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (type : ScalarBoxingType)
    (typeLookup :
      directContext.localType valueId = some type.expr) :
    read.sourceBinding.type = sourceClightType type := by
  have surface_eq := sourceSurfaceType_eq read type typeLookup
  have translated := read.sourceTypeTranslation
  rw [surface_eq] at translated
  have canonical :
      ToClight.ofType LP64ClightContext.context type.surface =
        .ok (sourceClightType type) := by
    cases type <;>
      simp [Correspondence.ScalarBoxingType.surface,
        Correspondence.ScalarBoxingType.supported,
        Correspondence.SupportedType.surface, sourceClightType,
        ToClight.ofType, RuntimeHeaderClight.uint8Type,
        RuntimeHeaderClight.uint16Type, RuntimeHeaderClight.uint32Type,
        RuntimeHeaderClight.uint64Type, RuntimeHeaderClight.float64Type,
        RuntimeHeaderClight.float32Type,
        ToClight.intType, ToClight.sizeType,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.sizeType, LP64ClightContext.context,
        Surface.TargetModel.lp64, Pure.pure, Except.pure]
  rw [canonical] at translated
  exact (Except.ok.inj translated).symm

/--
Every concrete source scalar-boxing step evaluates the exact generated
singleton argument expected by its selected helper.
-/
theorem ofBoxEvaluation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {sourceState evaluatedState : Runtime.State}
    (type : ScalarBoxingType)
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory valueId sourceValue)
    (typeLookup :
      directContext.localType valueId = some type.expr)
    (box :
      Runtime.BoxEvaluation .little type.expr sourceValue sourceState
        evaluatedState sourceResult) :
    Nonempty (CanonicalExecution read type) := by
  generalize typeEquality : type.expr = boxType at box
  cases box with
  | uint8 =>
      rename_i value
      have type_eq : type = .uint8 :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type = RuntimeHeaderClight.uint8Type := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .uint8 typeLookup
      have target_eq :
          read.targetValue = .int value.toUInt32 :=
        read.valueRelated.representation.target_unique
          (ValueRelation.uint8 value)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .uint8)
              memory =
            some (argumentValue (.uint8 value)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          RuntimeHeaderClight.uint8Type, ScalarBoxingHeaderClight.unboxResult,
          InitializationHeaderClight.sizeType,
          LP64ClightContext.context, Surface.TargetModel.lp64,
          clightModel, Scalar.cast, classifyCast, Word32.toLong]
      let execution := Execution.ofCast read .uint8 _ cast
      exact ⟨{
        scalar := .uint8 value
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩
  | uint16 =>
      rename_i value
      have type_eq : type = .uint16 :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type = RuntimeHeaderClight.uint16Type := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .uint16 typeLookup
      have target_eq :
          read.targetValue = .int value.toUInt32 :=
        read.valueRelated.representation.target_unique
          (ValueRelation.uint16 value)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .uint16)
              memory =
            some (argumentValue (.uint16 value)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          RuntimeHeaderClight.uint16Type, ScalarBoxingHeaderClight.unboxResult,
          InitializationHeaderClight.sizeType,
          LP64ClightContext.context, Surface.TargetModel.lp64,
          clightModel, Scalar.cast, classifyCast, Word32.toLong]
      let execution := Execution.ofCast read .uint16 _ cast
      exact ⟨{
        scalar := .uint16 value
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩
  | uint32 =>
      rename_i value
      have type_eq : type = .uint32 :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type = RuntimeHeaderClight.uint32Type := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .uint32 typeLookup
      have target_eq :
          read.targetValue = .int value :=
        read.valueRelated.representation.target_unique
          (ValueRelation.uint32 value)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .uint32)
              memory =
            some (argumentValue (.uint32 value)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          RuntimeHeaderClight.uint32Type,
          InitializationHeaderClight.uint32Type, ScalarBoxingHeaderClight.unboxResult,
          clightModel, Scalar.cast, classifyCast]
      let execution := Execution.ofCast read .uint32 _ cast
      exact ⟨{
        scalar := .uint32 value
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩
  | uint64 =>
      rename_i value
      have type_eq : type = .uint64 :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type = RuntimeHeaderClight.uint64Type := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .uint64 typeLookup
      have target_eq :
          read.targetValue = .long value :=
        read.valueRelated.representation.target_unique
          (ValueRelation.uint64 value)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .uint64)
              memory =
            some (argumentValue (.uint64 value)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          RuntimeHeaderClight.uint64Type, ScalarBoxingHeaderClight.unboxResult,
          clightModel, Scalar.cast, classifyCast]
      let execution := Execution.ofCast read .uint64 _ cast
      exact ⟨{
        scalar := .uint64 value
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩
  | usize =>
      rename_i value
      have type_eq : type = .usize :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type =
            InitializationHeaderClight.sizeType
              LP64ClightContext.context := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .usize typeLookup
      have target_eq :
          read.targetValue = .long value :=
        read.valueRelated.representation.target_unique
          (ValueRelation.usize value)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .usize)
              memory =
            some (argumentValue (.usize value)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          ScalarBoxingHeaderClight.unboxResult, InitializationHeaderClight.sizeType,
          LP64ClightContext.context, Surface.TargetModel.lp64,
          clightModel, Scalar.cast, classifyCast]
      let execution := Execution.ofCast read .usize _ cast
      exact ⟨{
        scalar := .usize value
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩
  | float =>
      rename_i bits
      have type_eq : type = .float :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type = RuntimeHeaderClight.float64Type := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .float typeLookup
      have target_eq :
          read.targetValue = .float bits :=
        read.valueRelated.representation.target_unique
          (ValueRelation.floatBits bits)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .float)
              memory =
            some (argumentValue (.floatBits bits)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          RuntimeHeaderClight.float64Type, ScalarBoxingHeaderClight.unboxResult,
          clightModel, Scalar.cast, classifyCast]
      let execution := Execution.ofCast read .float _ cast
      exact ⟨{
        scalar := .floatBits bits
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩
  | float32 =>
      rename_i bits
      have type_eq : type = .float32 :=
        scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      have bindingType_eq :
          read.sourceBinding.type = RuntimeHeaderClight.float32Type := by
        simpa [sourceClightType] using
          sourceBindingType_eq read .float32 typeLookup
      have target_eq :
          read.targetValue = .single bits :=
        read.valueRelated.representation.target_unique
          (ValueRelation.float32Bits bits)
      have cast :
          (clightModel program runtime).cast read.targetValue
              (ToClight.decayArray
                (ToClight.localExpr read.sourceBinding)).typeOf
              (ScalarBoxingHeaderClight.unboxResult LP64ClightContext.context .float32)
              memory =
            some (argumentValue (.float32Bits bits)) := by
        rw [target_eq]
        simp [argumentValue, ToClight.decayArray, ToClight.localExpr,
          read.sourceKind, bindingType_eq, Clight.Expr.typeOf,
          RuntimeHeaderClight.float32Type, ScalarBoxingHeaderClight.unboxResult,
          clightModel, Scalar.cast, classifyCast]
      let execution := Execution.ofCast read .float32 _ cast
      exact ⟨{
        scalar := .float32Bits bits
        sourceValue_eq := rfl
        scalarType_eq := rfl
        execution
        value_eq := rfl
      }⟩

end ScalarBoxingArgumentExecution

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed outcomes of scalar boxing helpers

This module composes one source `BoxEvaluation` with the exact generated
singleton argument and the concrete helper selected by the compiler table:

* `UInt8` and `UInt16` execute the transparent internal `lean_box` body;
* `UInt32` executes the exact nonallocating specialized external;
* `UInt64`, `USize`, `Float`, and `Float32` allocate one paired source object
  and target block through their exact specialized external.

The result is one common world-indexed outcome containing the final memory,
the later world, the source/target state relation, and the related returned
value. The finite helper relation retains the exact internal body or external
call used by each row.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ScalarBoxing

namespace ScalarBoxingOutcome

open CertiLean.EmitC.Correspondence (ScalarBoxingType)

/-- Operational execution selected by one scalar-boxing table row. -/
inductive HelperExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary} :
    (type : ScalarBoxingType) →
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type →
      Value → Memory.State → Value → Memory.State → Type
  | uint8
      (header :
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader .uint8)
      (value : UInt8)
      {initialMemory finalMemory : Memory.State}
      (body :
        Clight1.BoxExecution.BodyExecution
          LP64ClightContext.context
          (clightModel program (ScalarBoxingRuntimeLayer.extend base))
          (Clight1FunctionEntry program
            (ScalarBoxingRuntimeLayer.extend base))
          header.ids
          (.long (UInt64.ofNat value.toNat))
          (.long (taggedWord value.toNat))
          initialMemory finalMemory) :
      HelperExecution base program .uint8 header
        (.long (UInt64.ofNat value.toNat))
        initialMemory
        (.long (taggedWord value.toNat))
        finalMemory
  | uint16
      (header :
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader .uint16)
      (value : UInt16)
      {initialMemory finalMemory : Memory.State}
      (body :
        Clight1.BoxExecution.BodyExecution
          LP64ClightContext.context
          (clightModel program (ScalarBoxingRuntimeLayer.extend base))
          (Clight1FunctionEntry program
            (ScalarBoxingRuntimeLayer.extend base))
          header.ids
          (.long (UInt64.ofNat value.toNat))
          (.long (taggedWord value.toNat))
          initialMemory finalMemory) :
      HelperExecution base program .uint16 header
        (.long (UInt64.ofNat value.toNat))
        initialMemory
        (.long (taggedWord value.toNat))
        finalMemory
  | uint32
      (header :
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader .uint32)
      (value : UInt32)
      {memory : Memory.State}
      (externalCall :
        (ScalarBoxingRuntimeLayer.extend base).externalCall
          (boxExternal LP64ClightContext.context .uint32)
          [.int value] memory base.emptyTrace
          (.long (taggedWord value.toNat)) memory) :
      HelperExecution base program .uint32 header
        (.int value)
        memory
        (.long (taggedWord value.toNat))
        memory
  | allocating
      (scalar : AllocatingBoxedScalar)
      (header :
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader scalar.boxingType)
      {initialMemory finalMemory : Memory.State}
      (transition :
        BoxedScalarAllocationMemory initialMemory finalMemory scalar)
      (externalCall :
        (ScalarBoxingRuntimeLayer.extend base).externalCall
          (boxExternal LP64ClightContext.context scalar.boxingType)
          [scalar.targetValue] initialMemory base.emptyTrace
          (.pointer initialMemory.nextBlock Offset.zero) finalMemory) :
      HelperExecution base program scalar.boxingType header
        scalar.targetValue
        initialMemory
        (.pointer initialMemory.nextBlock Offset.zero)
        finalMemory

/-- Source/target outcome of one generated scalar-boxing helper. -/
structure Outcome
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    (valueId : Lean.FVarId)
    (sourceValue sourceResult : Runtime.Value)
    (type : ScalarBoxingType)
    (header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type)
    (read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue) : Type where
  arguments :
    ScalarBoxingArgumentExecution.CanonicalExecution read type
  laterAllocation : BlockAllocation
  finalMemory : Memory.State
  resultValue : Value
  helperExecution :
    HelperExecution base program type header
      arguments.execution.value initialMemory resultValue finalMemory
  allocationExtension :
    allocation.Extends laterAllocation
  preservation :
    initialMemory.PreservesExistingBlocks finalMemory
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals laterAllocation evaluatedState finalMemory
  valueRelated :
    laterAllocation.ValueRelation sourceResult resultValue

/-- The boxed word of the natural number of a `UInt32` is its tagged word; the boxed words of
the natural numbers of a `UInt8` and a `UInt16` are the instances at `UInt8.toUInt32` and
`UInt16.toUInt32`. -/
private theorem boxTaggedWord_uint32
    (value : UInt32) :
    boxTaggedWord (UInt64.ofNat value.toNat) =
      taggedWord value.toNat := by
  calc
    boxTaggedWord (UInt64.ofNat value.toNat) =
        boxTaggedWord
          (Clight1Literal.widenedUInt32 value) := by
      rw [Clight1Literal.widenedUInt32_eq_ofNat]
    _ = taggedWord value.toNat :=
      Clight1Literal.boxTaggedWord_widenedUInt32 value

/-- The natural number of a `UInt32` is a small natural number on LP64; so are those of a `UInt8`
and a `UInt16`, the instances at `UInt8.toUInt32` and `UInt16.toUInt32`. -/
private theorem uint32_small
    (value : UInt32) :
    value.toNat <
      Runtime.smallNatBound RuntimeLimits.lean64 := by
  rw [Runtime.smallNatBound_lean64]
  exact Nat.lt_of_lt_of_le value.toBitVec.isLt
    (Nat.pow_le_pow_right (by decide) (by decide))

private theorem scalar_eq
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {valueId : Lean.FVarId}
    {scalar : Runtime.Scalar}
    {type : ScalarBoxingType}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation memory
        valueId (.scalar scalar)}
    (arguments :
      ScalarBoxingArgumentExecution.CanonicalExecution read type) :
    arguments.scalar = scalar := by
  injection arguments.sourceValue_eq with scalar_eq
  exact scalar_eq.symm

/--
Execute the helper selected by any concrete source scalar-boxing step.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    (type : ScalarBoxingType)
    (header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    (read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState targetLocals targetTemps allocation
        initialMemory valueId sourceValue)
    (typeLookup :
      directContext.localType valueId = some type.expr)
    (box :
      Runtime.BoxEvaluation .little type.expr sourceValue sourceState
        evaluatedState sourceResult) :
    Nonempty
      (Outcome base program projectionIds directContext loweringState
        targetLocals targetTemps allocation sourceState evaluatedState
        initialMemory valueId sourceValue sourceResult type header read) := by
  generalize typeEquality : type.expr = boxType at box
  cases box with
  | uint8 =>
      rename_i value
      have type_eq : type = .uint8 :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .uint8 read typeLookup
            (Runtime.BoxEvaluation.uint8 (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .uint8 value :=
        scalar_eq arguments
      obtain ⟨finalMemory, body, preservation⟩ :=
        clight1BoxExecution_nonempty program
          (ScalarBoxingRuntimeLayer.extend base) header.ids
          (UInt64.ofNat value.toNat) initialMemory
      rw [show boxTaggedWord (UInt64.ofNat value.toNat) = taggedWord value.toNat from
        boxTaggedWord_uint32 value.toUInt32] at body
      obtain ⟨body⟩ := body
      obtain
          ⟨laterAllocation, allocationExtension, _sourceFrontier, finalRelation⟩ :=
        relation.preserveTarget preservation
      exact ⟨{
        arguments
        laterAllocation
        finalMemory
        resultValue := .long (taggedWord value.toNat)
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact .uint8 header value body
        allocationExtension
        preservation
        finalRelation
        valueRelated := {
          representation := .tagged value.toNat (uint32_small value.toUInt32)
          allocated := trivial
        }
      }⟩
  | uint16 =>
      rename_i value
      have type_eq : type = .uint16 :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .uint16 read typeLookup
            (Runtime.BoxEvaluation.uint16 (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .uint16 value :=
        scalar_eq arguments
      obtain ⟨finalMemory, body, preservation⟩ :=
        clight1BoxExecution_nonempty program
          (ScalarBoxingRuntimeLayer.extend base) header.ids
          (UInt64.ofNat value.toNat) initialMemory
      rw [show boxTaggedWord (UInt64.ofNat value.toNat) = taggedWord value.toNat from
        boxTaggedWord_uint32 value.toUInt32] at body
      obtain ⟨body⟩ := body
      obtain
          ⟨laterAllocation, allocationExtension, _sourceFrontier, finalRelation⟩ :=
        relation.preserveTarget preservation
      exact ⟨{
        arguments
        laterAllocation
        finalMemory
        resultValue := .long (taggedWord value.toNat)
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact .uint16 header value body
        allocationExtension
        preservation
        finalRelation
        valueRelated := {
          representation := .tagged value.toNat (uint32_small value.toUInt32)
          allocated := trivial
        }
      }⟩
  | uint32 =>
      rename_i value
      have type_eq : type = .uint32 :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .uint32 read typeLookup
            (Runtime.BoxEvaluation.uint32 (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .uint32 value :=
        scalar_eq arguments
      exact ⟨{
        arguments
        laterAllocation := allocation
        finalMemory := initialMemory
        resultValue := .long (taggedWord value.toNat)
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact
            .uint32 header value
              (ScalarBoxingRuntimeLayer.uint32_external value)
        allocationExtension := BlockAllocation.Extends.refl allocation
        preservation :=
          Memory.State.PreservesExistingBlocks.refl initialMemory
        finalRelation := relation
        valueRelated := {
          representation := .tagged value.toNat (uint32_small value)
          allocated := trivial
        }
      }⟩
  | uint64 =>
      rename_i value
      have type_eq : type = .uint64 :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .uint64 read typeLookup
            (Runtime.BoxEvaluation.uint64 (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .uint64 value :=
        scalar_eq arguments
      let scalar : AllocatingBoxedScalar := .uint64 value
      obtain ⟨finalMemory, transition⟩ :=
        BoxedScalarAllocationMemory.exists_transition initialMemory scalar
      have paired :=
        relation.allocateBoxedScalar scalar transition
      exact ⟨{
        arguments
        laterAllocation := allocation.extend
        finalMemory
        resultValue := .pointer initialMemory.nextBlock Offset.zero
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact
            .allocating scalar header transition
              (ScalarBoxingRuntimeLayer.allocating_external
                scalar transition)
        allocationExtension := allocation.extend_extends
        preservation := transition.preservesExistingBlocks
        finalRelation := paired.1
        valueRelated := paired.2.1
      }⟩
  | usize =>
      rename_i value
      have type_eq : type = .usize :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .usize read typeLookup
            (Runtime.BoxEvaluation.usize (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .usize value :=
        scalar_eq arguments
      let scalar : AllocatingBoxedScalar := .usize value
      obtain ⟨finalMemory, transition⟩ :=
        BoxedScalarAllocationMemory.exists_transition initialMemory scalar
      have paired :=
        relation.allocateBoxedScalar scalar transition
      exact ⟨{
        arguments
        laterAllocation := allocation.extend
        finalMemory
        resultValue := .pointer initialMemory.nextBlock Offset.zero
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact
            .allocating scalar header transition
              (ScalarBoxingRuntimeLayer.allocating_external
                scalar transition)
        allocationExtension := allocation.extend_extends
        preservation := transition.preservesExistingBlocks
        finalRelation := paired.1
        valueRelated := paired.2.1
      }⟩
  | float =>
      rename_i bits
      have type_eq : type = .float :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .float read typeLookup
            (Runtime.BoxEvaluation.float (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .floatBits bits :=
        scalar_eq arguments
      let scalar : AllocatingBoxedScalar := .float bits
      obtain ⟨finalMemory, transition⟩ :=
        BoxedScalarAllocationMemory.exists_transition initialMemory scalar
      have paired :=
        relation.allocateBoxedScalar scalar transition
      exact ⟨{
        arguments
        laterAllocation := allocation.extend
        finalMemory
        resultValue := .pointer initialMemory.nextBlock Offset.zero
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact
            .allocating scalar header transition
              (ScalarBoxingRuntimeLayer.allocating_external
                scalar transition)
        allocationExtension := allocation.extend_extends
        preservation := transition.preservesExistingBlocks
        finalRelation := paired.1
        valueRelated := paired.2.1
      }⟩
  | float32 =>
      rename_i bits
      have type_eq : type = .float32 :=
        ScalarBoxingArgumentExecution.scalarBoxingType_expr_injective <| by
          simpa [Correspondence.ScalarBoxingType.expr,
            Correspondence.ScalarBoxingType.supported,
            Correspondence.SupportedType.expr] using typeEquality
      subst type
      obtain ⟨arguments⟩ :=
        ScalarBoxingArgumentExecution.ofBoxEvaluation
          .float32 read typeLookup
            (Runtime.BoxEvaluation.float32 (state := sourceState))
      have argumentScalar_eq :
          arguments.scalar = .float32Bits bits :=
        scalar_eq arguments
      let scalar : AllocatingBoxedScalar := .float32 bits
      obtain ⟨finalMemory, transition⟩ :=
        BoxedScalarAllocationMemory.exists_transition initialMemory scalar
      have paired :=
        relation.allocateBoxedScalar scalar transition
      exact ⟨{
        arguments
        laterAllocation := allocation.extend
        finalMemory
        resultValue := .pointer initialMemory.nextBlock Offset.zero
        helperExecution := by
          rw [arguments.value_eq, argumentScalar_eq]
          exact
            .allocating scalar header transition
              (ScalarBoxingRuntimeLayer.allocating_external
                scalar transition)
        allocationExtension := allocation.extend_extends
        preservation := transition.preservesExistingBlocks
        finalRelation := paired.1
        valueRelated := paired.2.1
      }⟩

end ScalarBoxingOutcome

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed scalar-boxing assignment

This module composes the exact helper outcome for an explicit scalar box with
the generated caller statement. It resolves the finite internal/external
callee split, returns the helper result into the fresh Clight temporary, casts
that object pointer to the emitted destination type, and stores it in the
generated let local.

The resulting certificate retains the later allocation world and the updated
source/target state relation. `ScalarBoxingAssignmentExecution.finalFrame`
carries a complete-program frame through the call and the assignment, and
`ScalarBoxingAssignmentExecution.targetStepsAt` runs the same call and
assignment under any statement continuation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.ScalarBoxing (boxClightParameters boxClightResult boxFunctionType)
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.Simulation

private theorem boxEvaluation_result_isObject
    {byteOrder : Runtime.ByteOrder}
    {type : Lean.Expr}
    {input result : Runtime.Value}
    {state state' : Runtime.State}
    (box :
      Runtime.BoxEvaluation byteOrder type input state state' result) :
    result.IsObject := by
  cases box <;> trivial

namespace ScalarBoxingCallExecution

open CertiLean.EmitC.Correspondence (ScalarBoxingType)

/--
One selected scalar-boxing helper has returned to its generated caller. The
trace list records whether the selected row used the internal helper or a
specialized external.
-/
structure Execution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (argumentValue : Value)
    (initialMemory : Memory.State)
    (resultValue : Value)
    (finalMemory : Memory.State)
    (result : Clight.Ident)
    (target :
      ResolvedBoxTarget
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context type header)
    (helperExecution :
      ScalarBoxingOutcome.HelperExecution base program type header
        argumentValue initialMemory resultValue finalMemory) : Type where
  traces :
    List
      (clightModel program
        (ScalarBoxingRuntimeLayer.extend base)).Trace
  steps :
    ClightSemantics.Steps
      (clightModel program (ScalarBoxingRuntimeLayer.extend base))
      (Clight1FunctionEntry program (ScalarBoxingRuntimeLayer.extend base))
      (.calling target.target.calledFunction
        [argumentValue]
        (.call (some result) caller locals temps continuation)
        initialMemory)
      traces
      (.executing caller .skip continuation locals
        (temps.set result resultValue) finalMemory)

/-- Eliminate the finite internal/external helper split at caller return. -/
def ofHelper
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {type : ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {argumentValue : Value}
    {initialMemory : Memory.State}
    {resultValue : Value}
    {finalMemory : Memory.State}
    {result : Clight.Ident}
    {target :
      ResolvedBoxTarget
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context type header}
    (helperExecution :
      ScalarBoxingOutcome.HelperExecution base program type header
        argumentValue initialMemory resultValue finalMemory) :
    Execution base program type header caller continuation locals temps
      argumentValue initialMemory resultValue finalMemory result target
      helperExecution := by
  cases helperExecution with
  | uint8 selectedHeader value body | uint16 selectedHeader value body =>
      exact {
        traces :=
          [(clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
            (clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
            (clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace]
        steps := by
          rw [target.calledFunction_eq]
          simpa [boxFundef, Clight1.BoxHeader.boxFunction] using
            body.steps caller result locals temps continuation
      }
  | uint32 selectedHeader value externalCall =>
      exact {
        traces :=
          [base.emptyTrace,
            (clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace]
        steps := by
          rw [target.calledFunction_eq,
            boxFundef_eq_external .uint32 selectedHeader
              (by decide) (by decide)]
          clight_steps [externalCall]
      }
  | allocating scalar selectedHeader transition externalCall =>
      cases scalar <;>
        exact {
          traces :=
            [base.emptyTrace,
              (clightModel program
                (ScalarBoxingRuntimeLayer.extend base)).emptyTrace]
          steps := by
            rw [target.calledFunction_eq,
              boxFundef_eq_external _ selectedHeader
                (by simp [AllocatingBoxedScalar.boxingType])
                (by simp [AllocatingBoxedScalar.boxingType])]
            clight_steps [externalCall]
        }

end ScalarBoxingCallExecution

/--
Concrete execution of one generated explicit scalar-boxing call and
its destination assignment.
-/
structure ScalarBoxingAssignmentExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    {runtimeHeader : Program.HeaderBoundary}
    (type : Correspondence.ScalarBoxingType)
    (header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base)))
    (allocation : BlockAllocation)
    (sourceState evaluatedState : Runtime.State)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type))
    (valueId : Lean.FVarId)
    (sourceValue sourceResult : Runtime.Value)
    (read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState locals temps allocation initialMemory valueId
        sourceValue) : Type where
  block : Block
  finalMemory : Memory.State
  target :
    ResolvedBoxTarget
      (clightModel program (ScalarBoxingRuntimeLayer.extend base))
      locals temps initialMemory LP64ClightContext.context type header
  runtimeOutcome :
    ScalarBoxingOutcome.Outcome base program projectionIds
      directContext loweringState locals temps allocation sourceState
      evaluatedState initialMemory valueId sourceValue sourceResult type
      header read
  callExecution :
    ScalarBoxingCallExecution.Execution base program type header caller
      (.sequence
        (.assign
          (ToClight.localExpr destination.generatedLocal.binding)
          (.tempVariable fresh.identifier
            (boxClightResult LP64ClightContext.context type)))
        continuation)
      locals temps runtimeOutcome.arguments.execution.value initialMemory
      runtimeOutcome.resultValue runtimeOutcome.finalMemory fresh.identifier
      target runtimeOutcome.helperExecution
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  assignment :
    Memory.assign program.composites
      destination.generatedLocal.binding.type runtimeOutcome.finalMemory block
      (clightModel program
        (ScalarBoxingRuntimeLayer.extend base)).zeroOffset
      (clightModel program
        (ScalarBoxingRuntimeLayer.extend base)).fullBitfield
      runtimeOutcome.resultValue finalMemory
  targetSteps :
    ClightSemantics.Steps
      (clightModel program (ScalarBoxingRuntimeLayer.extend base))
      (Clight1FunctionEntry program (ScalarBoxingRuntimeLayer.extend base))
      (.executing caller
        (scalarBoxingClightStatement destination
          (boxFunctionExpression type header)
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding))
          (boxClightResult LP64ClightContext.context type)
          fresh)
        continuation locals temps initialMemory)
      ((clightModel program
          (ScalarBoxingRuntimeLayer.extend base)).emptyTrace ::
        ([(clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).emptyTrace] ++
          callExecution.traces) ++
        [(clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).emptyTrace])
      (.executing caller .skip continuation locals
        (temps.set fresh.identifier runtimeOutcome.resultValue) finalMemory)
  allocationExtension :
    allocation.Extends runtimeOutcome.laterAllocation
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals runtimeOutcome.laterAllocation
      (evaluatedState.write declaration.fvarId sourceResult) finalMemory
  valueRelated :
    runtimeOutcome.laterAllocation.ValueRelation sourceResult
      runtimeOutcome.resultValue

namespace ScalarBoxingAssignmentExecution

/--
Execute the selected concrete helper and the exact generated destination
assignment.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState locals temps allocation initialMemory valueId
        sourceValue}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation sourceState initialMemory)
    (target :
      ResolvedBoxTarget
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        locals temps initialMemory LP64ClightContext.context type header)
    (typeLookup :
      directContext.localType valueId = some type.expr)
    (box :
      Runtime.BoxEvaluation .little type.expr sourceValue sourceState
        evaluatedState sourceResult)
    (destinationKind :
      destination.generatedLocal.binding.kind = .variable)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some
          (destinationBlock,
            destination.generatedLocal.binding.type)) :
    Nonempty
      (ScalarBoxingAssignmentExecution base program type header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState initialMemory destination fresh valueId sourceValue
        sourceResult read) := by
  obtain ⟨runtimeOutcome⟩ :=
    ScalarBoxingOutcome.execute type header relation read typeLookup box
  have destinationByValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    runtimeOutcome.finalRelation.callerLocals.toStoresAvailable.scalar
      (value := runtimeOutcome.resultValue)
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type runtimeOutcome.finalMemory
        destinationBlock
        (clightModel program
          (ScalarBoxingRuntimeLayer.extend base)).zeroOffset
        (clightModel program
          (ScalarBoxingRuntimeLayer.extend base)).fullBitfield
        runtimeOutcome.resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have sourceResultObject : Runtime.Value.IsObject sourceResult :=
    boxEvaluation_result_isObject box
  have canonical :
      Scalar.CanonicalFor
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        runtimeOutcome.resultValue :=
    runtimeOutcome.valueRelated.canonicalFor_objectPointer
      sourceResultObject _ _
  have castResult :
      (clightModel program
        (ScalarBoxingRuntimeLayer.extend base)).cast
          runtimeOutcome.resultValue
          (boxClightResult LP64ClightContext.context type)
          destination.generatedLocal.binding.type
          runtimeOutcome.finalMemory =
        some runtimeOutcome.resultValue := by
    rw [destinationType]
    simpa [boxClightResult,
      CertiLean.EmitC.ScalarBoxing.boxClightResult,
      ScalarBoxingHeaderClight.boxResult,
      clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destinationKind]
    rfl
  let callExecution :=
    ScalarBoxingCallExecution.ofHelper
      (target := target) (result := fresh.identifier)
      (caller := caller)
      (continuation :=
        .sequence
          (.assign
            (ToClight.localExpr destination.generatedLocal.binding)
            (.tempVariable fresh.identifier
              (boxClightResult LP64ClightContext.context type)))
          continuation)
      runtimeOutcome.helperExecution
  have targetSteps :
      ClightSemantics.Steps
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        (Clight1FunctionEntry program (ScalarBoxingRuntimeLayer.extend base))
        (.executing caller
          (scalarBoxingClightStatement destination
            (boxFunctionExpression type header)
            (ToClight.decayArray
              (ToClight.localExpr read.sourceBinding))
            (boxClightResult LP64ClightContext.context type)
            fresh)
          continuation locals temps initialMemory)
        ((clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).emptyTrace ::
          ([(clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
            (clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
            (clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace] ++
            callExecution.traces) ++
          [(clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace,
            (clightModel program
              (ScalarBoxingRuntimeLayer.extend base)).emptyTrace])
        (.executing caller .skip continuation locals
          (temps.set fresh.identifier runtimeOutcome.resultValue)
          finalMemory) := by
    simpa [scalarBoxingClightStatement] using
      ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
        (function := caller)
        (result := fresh.identifier)
        (functionExpression := boxFunctionExpression type header)
        (arguments :=
          [ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)])
        (argumentTypes := boxClightParameters LP64ClightContext.context type)
        (resultType := boxClightResult LP64ClightContext.context type)
        (convention := Clight.defaultCallingConvention)
        (calledFunction := target.target.calledFunction)
        (left := ToClight.localExpr destination.generatedLocal.binding)
        (continuation := continuation)
        (locals := locals)
        (temps := temps)
        (memory := initialMemory)
        (memory' := runtimeOutcome.finalMemory)
        (memory'' := finalMemory)
        (resultValue := runtimeOutcome.resultValue)
        (converted := runtimeOutcome.resultValue)
        (argumentValues := [runtimeOutcome.arguments.execution.value])
        (calleeTraces := callExecution.traces)
        (block := destinationBlock)
        (offset :=
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).zeroOffset)
        (bitfield :=
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).fullBitfield)
        ⟨target.target.functionValue,
         (by
           simpa only [boxFunctionExpression, boxFunctionType,
             CertiLean.EmitC.ScalarBoxing.boxFunctionType,
             ScalarBoxingHeaderClight.boxFunctionType,
             boxClightParameters,
             CertiLean.EmitC.ScalarBoxing.boxClightParameters,
             boxClightResult,
             CertiLean.EmitC.ScalarBoxing.boxClightResult,
             Clight.Expr.typeOf] using target.target.classify),
         (by
           simpa only [boxFunctionExpression, boxFunctionType,
             CertiLean.EmitC.ScalarBoxing.boxFunctionType,
             ScalarBoxingHeaderClight.boxFunctionType,
             boxClightParameters,
             CertiLean.EmitC.ScalarBoxing.boxClightParameters,
             boxClightResult,
             CertiLean.EmitC.ScalarBoxing.boxClightResult] using
             target.target.evaluateFunction),
         runtimeOutcome.arguments.execution.evaluates, target.target.findFunction,
         target.target.functionType⟩
        callExecution.steps
        (by
          simpa [ToClight.localExpr, destinationKind] using
            (ClightSemantics.EvalLValue.local
              (temps :=
                temps.set fresh.identifier runtimeOutcome.resultValue)
              (memory := runtimeOutcome.finalMemory)
              destinationLookup))
        (by
          rw [destinationExprType]
          exact castResult)
        (by
          simpa [ToClight.localExpr, destinationKind,
            Clight.Expr.typeOf, clightModel] using assignResult)
  have finalRelation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals runtimeOutcome.laterAllocation
        (evaluatedState.write declaration.fvarId sourceResult)
        finalMemory :=
    runtimeOutcome.finalRelation.writeAssignLocal destinationLookup
      declaration.fvarId sourceResult concreteAssignment
  exact ⟨{
    block := destinationBlock
    finalMemory
    target
    runtimeOutcome
    callExecution
    destinationLookup
    assignment := concreteAssignment
    targetSteps
    allocationExtension := runtimeOutcome.allocationExtension
    finalRelation
    valueRelated := runtimeOutcome.valueRelated
  }⟩

/--
A complete-program frame of the caller's locals before the helper call is a
frame after the call and the destination assignment.
-/
def finalFrame
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState locals temps allocation initialMemory valueId
        sourceValue}
    (execution :
      ScalarBoxingAssignmentExecution base program type header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState initialMemory destination fresh valueId sourceValue
        sourceResult read)
    (frame :
      Global.ProgramLocalFrameBaseline program
        (ScalarBoxingRuntimeLayer.extend base) locals initialMemory) :
    Global.ProgramLocalFrameBaseline program
      (ScalarBoxingRuntimeLayer.extend base) locals execution.finalMemory :=
  (frame.preserve execution.runtimeOutcome.preservation).assignLocal
    execution.destinationLookup execution.assignment

/--
The helper call and the destination assignment of one execution run, with the
same result temporary and final memory, under every statement continuation.
-/
theorem targetStepsAt
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState (boxClightResult LP64ClightContext.context type)}
    {valueId : Lean.FVarId}
    {sourceValue sourceResult : Runtime.Value}
    {read :
      AllocationCapturedLocalRead program
        (ScalarBoxingRuntimeLayer.extend base)
        directContext loweringState locals temps allocation initialMemory valueId
        sourceValue}
    (execution :
      ScalarBoxingAssignmentExecution base program type header
        projectionIds caller continuation locals temps allocation sourceState
        evaluatedState initialMemory destination fresh valueId sourceValue
        sourceResult read)
    (box :
      Runtime.BoxEvaluation .little type.expr sourceValue sourceState
        evaluatedState sourceResult)
    (destinationKind :
      destination.generatedLocal.binding.kind = .variable)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (statementContinuation :
      ClightSemantics.Continuation
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))) :
    ∃ traces,
      ClightSemantics.Steps
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))
        (Clight1FunctionEntry program (ScalarBoxingRuntimeLayer.extend base))
        (.executing caller
          (scalarBoxingClightStatement destination
            (boxFunctionExpression type header)
            (ToClight.decayArray
              (ToClight.localExpr read.sourceBinding))
            (boxClightResult LP64ClightContext.context type)
            fresh)
          statementContinuation locals temps initialMemory)
        traces
        (.executing caller .skip statementContinuation locals
          (temps.set fresh.identifier execution.runtimeOutcome.resultValue)
          execution.finalMemory) := by
  have sourceResultObject : Runtime.Value.IsObject sourceResult :=
    boxEvaluation_result_isObject box
  have canonical :
      Scalar.CanonicalFor
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        execution.runtimeOutcome.resultValue :=
    execution.runtimeOutcome.valueRelated.canonicalFor_objectPointer
      sourceResultObject _ _
  have castResult :
      (clightModel program
        (ScalarBoxingRuntimeLayer.extend base)).cast
          execution.runtimeOutcome.resultValue
          (boxClightResult LP64ClightContext.context type)
          destination.generatedLocal.binding.type
          execution.runtimeOutcome.finalMemory =
        some execution.runtimeOutcome.resultValue := by
    rw [destinationType]
    simpa [boxClightResult,
      CertiLean.EmitC.ScalarBoxing.boxClightResult,
      ScalarBoxingHeaderClight.boxResult,
      clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destinationKind]
    rfl
  let callExecution :=
    ScalarBoxingCallExecution.ofHelper
      (target := execution.target) (result := fresh.identifier)
      (caller := caller)
      (continuation :=
        .sequence
          (.assign
            (ToClight.localExpr destination.generatedLocal.binding)
            (.tempVariable fresh.identifier
              (boxClightResult LP64ClightContext.context type)))
          statementContinuation)
      execution.runtimeOutcome.helperExecution
  exact ⟨_, by
    simpa [scalarBoxingClightStatement] using
      ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
        (function := caller)
        (result := fresh.identifier)
        (functionExpression := boxFunctionExpression type header)
        (arguments :=
          [ToClight.decayArray
            (ToClight.localExpr read.sourceBinding)])
        (argumentTypes := boxClightParameters LP64ClightContext.context type)
        (resultType := boxClightResult LP64ClightContext.context type)
        (convention := Clight.defaultCallingConvention)
        (calledFunction := execution.target.target.calledFunction)
        (left := ToClight.localExpr destination.generatedLocal.binding)
        (continuation := statementContinuation)
        (locals := locals)
        (temps := temps)
        (memory := initialMemory)
        (memory' := execution.runtimeOutcome.finalMemory)
        (memory'' := execution.finalMemory)
        (resultValue := execution.runtimeOutcome.resultValue)
        (converted := execution.runtimeOutcome.resultValue)
        (argumentValues := [execution.runtimeOutcome.arguments.execution.value])
        (calleeTraces := callExecution.traces)
        (block := execution.block)
        (offset :=
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).zeroOffset)
        (bitfield :=
          (clightModel program
            (ScalarBoxingRuntimeLayer.extend base)).fullBitfield)
        ⟨execution.target.target.functionValue,
         (by
           simpa only [boxFunctionExpression, boxFunctionType,
             CertiLean.EmitC.ScalarBoxing.boxFunctionType,
             ScalarBoxingHeaderClight.boxFunctionType,
             boxClightParameters,
             CertiLean.EmitC.ScalarBoxing.boxClightParameters,
             boxClightResult,
             CertiLean.EmitC.ScalarBoxing.boxClightResult,
             Clight.Expr.typeOf] using execution.target.target.classify),
         (by
           simpa only [boxFunctionExpression, boxFunctionType,
             CertiLean.EmitC.ScalarBoxing.boxFunctionType,
             ScalarBoxingHeaderClight.boxFunctionType,
             boxClightParameters,
             CertiLean.EmitC.ScalarBoxing.boxClightParameters,
             boxClightResult,
             CertiLean.EmitC.ScalarBoxing.boxClightResult] using
             execution.target.target.evaluateFunction),
         execution.runtimeOutcome.arguments.execution.evaluates,
         execution.target.target.findFunction, execution.target.target.functionType⟩
        callExecution.steps
        (by
          simpa [ToClight.localExpr, destinationKind] using
            (ClightSemantics.EvalLValue.local
              (temps :=
                temps.set fresh.identifier
                  execution.runtimeOutcome.resultValue)
              (memory := execution.runtimeOutcome.finalMemory)
              execution.destinationLookup))
        (by
          rw [destinationExprType]
          exact castResult)
        (by
          simpa [ToClight.localExpr, destinationKind,
            Clight.Expr.typeOf, clightModel] using execution.assignment)⟩

end ScalarBoxingAssignmentExecution

end CertiLean.CompCert.V318.Concrete.Runtime
