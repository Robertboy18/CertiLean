/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Let.Literal

/-!
# Scalar-literal lets

The exact execution of an unboxed scalar literal.
-/

@[expose] public section

/-!
## Execution of scalar literals

This module separates the finite CompCert integer-conversion facts from the
structural execution proof for a generated scalar-literal assignment. The
emitter and checked lowerer already determine the exact right-hand expression;
the laws below state only how the target model casts those five expressions.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- The source runtime value denoted by one unboxed scalar literal. -/
def scalarLiteralSourceValue : LitValue → Runtime.Value
  | .uint8 value => .scalar (.uint8 value)
  | .uint16 value => .scalar (.uint16 value)
  | .uint32 value => .scalar (.uint32 value)
  | .uint64 value => .scalar (.uint64 value)
  | .usize value => .scalar (.usize value)
  | .nat _ | .str _ => .erased

/--
The five concrete CompCert cast computations used by generated scalar
literals.

The `usize` field is the cast inside the emitted `(size_t) ...` expression.
The subsequent assignment cast is derived from `ByValueAssignmentLaws`.
-/
structure ScalarLiteralCastLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop where
  uint8 :
    ∀ (value : UInt8) (memory : model.Memory),
      model.cast
          (LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .none)
          (LiteralLowering.emittedIntegerLiteralClightExpr clightContext
            value.toNat .none).typeOf
          (.int .i8 .unsigned Clight.noAttr) memory =
        some (model.intValue value.toUInt32)
  uint16 :
    ∀ (value : UInt16) (memory : model.Memory),
      model.cast
          (LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .none)
          (LiteralLowering.emittedIntegerLiteralClightExpr clightContext
            value.toNat .none).typeOf
          (.int .i16 .unsigned Clight.noAttr) memory =
        some (model.intValue value.toUInt32)
  uint32 :
    ∀ (value : UInt32) (memory : model.Memory),
      model.cast
          (LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .none)
          (LiteralLowering.emittedIntegerLiteralClightExpr clightContext
            value.toNat .none).typeOf
          (ToClight.intType .unsigned) memory =
        some (model.intValue value)
  uint64 :
    ∀ (value : UInt64) (memory : model.Memory),
      model.cast
          (LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .unsignedLongLong)
          (LiteralLowering.emittedIntegerLiteralClightExpr clightContext
            value.toNat .unsignedLongLong).typeOf
          (.long .unsigned Clight.noAttr) memory =
        some (model.longValue value)
  usize :
    ∀ (value : UInt64) (memory : model.Memory),
      model.cast
          (LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .unsignedLongLong)
          (LiteralLowering.emittedIntegerLiteralClightExpr clightContext
            value.toNat .unsignedLongLong).typeOf
          (ScalarClight.sizeType clightContext) memory =
        some (model.longValue value)

/--
The runtime is the official 64-bit Lean runtime, so semantic
correspondence for `USize` requires a matching C pointer width.
-/
structure ScalarLiteralTarget
    (clightContext : ToClight.Context) : Prop where
  pointerBits :
    clightContext.target.pointerBits = 64

/--
Target execution data for one scalar literal and its generated
destination type.
-/
structure ScalarLiteralExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (literal : LitValue)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (destinationType : Clight.CType) : Type where
  rightValue : model.Value
  converted : model.Value
  evaluateRight :
    ClightSemantics.EvalExpr model locals temps memory
      (LiteralLowering.scalarLiteralClightExpr clightContext literal)
      rightValue
  cast :
    model.cast rightValue
        (LiteralLowering.scalarLiteralClightExpr
          clightContext literal).typeOf
        destinationType memory =
      some converted
  convertedCasted :
    ClightSemantics.CastedValue model destinationType converted
  concrete :
    ConcreteScalarCaseValueRelation model clightContext
      (scalarLiteralSourceValue literal) converted destinationType

namespace LetLocal

private theorem targetType_of_surfaceType
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    {surfaceType : Surface.CType}
    {targetType : Clight.CType}
    (surfaceTypeEq :
      destination.destinationSurfaceType = surfaceType)
    (targetTranslation :
      ToClight.ofType clightContext surfaceType = .ok targetType) :
    destination.generatedLocal.binding.type = targetType := by
  have actualTranslation :
      ToClight.ofType clightContext surfaceType =
        .ok destination.generatedLocal.binding.type := by
    rw [← surfaceTypeEq]
    exact destination.generatedLocal.typeTranslation
  exact Except.ok.inj (actualTranslation.symm.trans targetTranslation)

private theorem scalarTargetType
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (target : ScalarLiteralTarget clightContext)
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    {literal : LitValue}
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (ready : LiteralTypeReady declaration.type literal) :
    destination.generatedLocal.binding.type =
      match literal with
      | .uint8 _ => .int .i8 .unsigned Clight.noAttr
      | .uint16 _ => .int .i16 .unsigned Clight.noAttr
      | .uint32 _ => ToClight.intType .unsigned
      | .uint64 _ => .long .unsigned Clight.noAttr
      | .usize _ => ScalarClight.sizeType clightContext
      | .nat _ | .str _ => ToClight.intType .signed := by
  cases scalar with
  | uint8 value =>
      change destination.generatedLocal.binding.type =
        .int .i8 .unsigned Clight.noAttr
      simp only [LiteralTypeReady] at ready
      have typeEmission := destination.typeEmission
      rw [ready] at typeEmission
      have surfaceType :
          destination.destinationSurfaceType = .uint8 := by
        change Except.ok (.uint8 : Surface.CType) =
          .ok destination.destinationSurfaceType at typeEmission
        exact (Except.ok.inj typeEmission).symm
      apply destination.targetType_of_surfaceType surfaceType
      simp [ToClight.ofType, Pure.pure, Except.pure]
  | uint16 value =>
      change destination.generatedLocal.binding.type =
        .int .i16 .unsigned Clight.noAttr
      simp only [LiteralTypeReady] at ready
      have typeEmission := destination.typeEmission
      rw [ready] at typeEmission
      have surfaceType :
          destination.destinationSurfaceType = .uint16 := by
        change Except.ok (.uint16 : Surface.CType) =
          .ok destination.destinationSurfaceType at typeEmission
        exact (Except.ok.inj typeEmission).symm
      apply destination.targetType_of_surfaceType surfaceType
      simp [ToClight.ofType, Pure.pure, Except.pure]
  | uint32 value =>
      change destination.generatedLocal.binding.type =
        ToClight.intType .unsigned
      simp only [LiteralTypeReady] at ready
      have typeEmission := destination.typeEmission
      rw [ready] at typeEmission
      have surfaceType :
          destination.destinationSurfaceType = .uint32 := by
        change Except.ok (.uint32 : Surface.CType) =
          .ok destination.destinationSurfaceType at typeEmission
        exact (Except.ok.inj typeEmission).symm
      apply destination.targetType_of_surfaceType surfaceType
      simp [ToClight.ofType, Pure.pure, Except.pure]
  | uint64 value =>
      change destination.generatedLocal.binding.type =
        .long .unsigned Clight.noAttr
      simp only [LiteralTypeReady] at ready
      have typeEmission := destination.typeEmission
      rw [ready] at typeEmission
      have surfaceType :
          destination.destinationSurfaceType = .uint64 := by
        change Except.ok (.uint64 : Surface.CType) =
          .ok destination.destinationSurfaceType at typeEmission
        exact (Except.ok.inj typeEmission).symm
      apply destination.targetType_of_surfaceType surfaceType
      simp [ToClight.ofType, Pure.pure, Except.pure]
  | usize value =>
      change destination.generatedLocal.binding.type =
        ScalarClight.sizeType clightContext
      simp only [LiteralTypeReady] at ready
      have typeEmission := destination.typeEmission
      rw [ready] at typeEmission
      have surfaceType :
          destination.destinationSurfaceType = .size := by
        change Except.ok (.size : Surface.CType) =
          .ok destination.destinationSurfaceType at typeEmission
        exact (Except.ok.inj typeEmission).symm
      apply destination.targetType_of_surfaceType surfaceType
      simp [ToClight.ofType, ToClight.sizeType,
        ScalarClight.sizeType, target.pointerBits,
        Pure.pure, Except.pure]

end LetLocal

/--
Execute the exact checked right-hand expression and its assignment conversion.
-/
theorem ScalarLiteralExecution.ofDestination
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (target : ScalarLiteralTarget clightContext)
    (casts : ScalarLiteralCastLaws model clightContext)
    (memoryLaws : ClightSemantics.ByValueAssignmentLaws model)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    {literal : LitValue}
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (ready : LiteralTypeReady declaration.type literal)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    Nonempty
      (ScalarLiteralExecution model clightContext literal
        locals temps memory destination.generatedLocal.binding.type) := by
  have targetType := destination.scalarTargetType target scalar ready
  cases scalar with
  | uint8 value =>
      let cast := casts.uint8 value memory
      exact ⟨{
        rightValue :=
          LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .none
        converted := model.intValue value.toUInt32
        evaluateRight :=
          LiteralLowering.evalEmittedIntegerLiteral model clightContext
            locals temps memory value.toNat .none
        cast := by
          simpa [LiteralLowering.scalarLiteralClightExpr, targetType] using
            cast
        convertedCasted := by
          simpa [targetType] using memoryLaws.castedAfterCast cast
        concrete := by
          simpa [scalarLiteralSourceValue, targetType] using
            (ConcreteScalarCaseValueRelation.uint8
              (model := model) (clightContext := clightContext) value)
      }⟩
  | uint16 value =>
      let cast := casts.uint16 value memory
      exact ⟨{
        rightValue :=
          LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .none
        converted := model.intValue value.toUInt32
        evaluateRight :=
          LiteralLowering.evalEmittedIntegerLiteral model clightContext
            locals temps memory value.toNat .none
        cast := by
          simpa [LiteralLowering.scalarLiteralClightExpr, targetType] using
            cast
        convertedCasted := by
          simpa [targetType] using memoryLaws.castedAfterCast cast
        concrete := by
          simpa [scalarLiteralSourceValue, targetType] using
            (ConcreteScalarCaseValueRelation.uint16
              (model := model) (clightContext := clightContext) value)
      }⟩
  | uint32 value =>
      let cast := casts.uint32 value memory
      exact ⟨{
        rightValue :=
          LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .none
        converted := model.intValue value
        evaluateRight :=
          LiteralLowering.evalEmittedIntegerLiteral model clightContext
            locals temps memory value.toNat .none
        cast := by
          simpa [LiteralLowering.scalarLiteralClightExpr, targetType] using
            cast
        convertedCasted := by
          simpa [targetType] using memoryLaws.castedAfterCast cast
        concrete := by
          simpa [scalarLiteralSourceValue, targetType] using
            (ConcreteScalarCaseValueRelation.uint32
              (model := model) (clightContext := clightContext) value)
      }⟩
  | uint64 value =>
      let cast := casts.uint64 value memory
      exact ⟨{
        rightValue :=
          LiteralLowering.emittedIntegerLiteralValue model clightContext
            value.toNat .unsignedLongLong
        converted := model.longValue value
        evaluateRight :=
          LiteralLowering.evalEmittedIntegerLiteral model clightContext
            locals temps memory value.toNat .unsignedLongLong
        cast := by
          simpa [LiteralLowering.scalarLiteralClightExpr, targetType] using
            cast
        convertedCasted := by
          simpa [targetType] using memoryLaws.castedAfterCast cast
        concrete := by
          simpa [scalarLiteralSourceValue, targetType] using
            (ConcreteScalarCaseValueRelation.uint64
              (model := model) (clightContext := clightContext) value)
      }⟩
  | usize value =>
      let innerCast := casts.usize value memory
      have sizeType :
          ScalarClight.sizeType clightContext =
            .long .unsigned Clight.noAttr := by
        simp [ScalarClight.sizeType, target.pointerBits]
      have expressionCasted :
          ClightSemantics.CastedValue model
            (ScalarClight.sizeType clightContext)
            (model.longValue value) :=
        memoryLaws.castedAfterCast innerCast
      exact ⟨{
        rightValue := model.longValue value
        converted := model.longValue value
        evaluateRight :=
          ClightSemantics.EvalExpr.cast
            (LiteralLowering.evalEmittedIntegerLiteral model clightContext
              locals temps memory value.toNat .unsignedLongLong)
            innerCast
        cast := by
          simpa [LiteralLowering.scalarLiteralClightExpr,
            Clight.Expr.typeOf, targetType] using
              expressionCasted.cast memory
        convertedCasted := by
          simpa [targetType] using expressionCasted
        concrete := by
          simpa [scalarLiteralSourceValue, targetType, sizeType] using
            (ConcreteScalarCaseValueRelation.usize64
              (model := model) (clightContext := clightContext)
              value target.pointerBits)
      }⟩

end CertiLean.EmitC.Simulation
