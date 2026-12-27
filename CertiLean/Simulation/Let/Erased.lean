/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Let.Literal

/-!
# Erased lets

The source-stage lowering of erased jump arguments, which emit `lean_box(0)`.
The lowering of erased lets is the index-`0` case of `BoxedScalarLetLowering`
(`Simulation/Let/BoxedScalar.lean`).
-/

@[expose] public section

/-!
## Source-stage lowering of erased jump arguments

An erased LCNF jump argument emits `lean_box(0)` and assigns its result to the
exact generated local of the corresponding join parameter. This module records
that singleton compiler step independently of target execution.
-/

namespace CertiLean.EmitC.Clight1

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/-- The exact Surface-C assignment for one erased jump argument. -/
def jumpErasedSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      JoinParameterLocal directContext clightContext loweringState
        parameter)
    (zeroExpression : Surface.Expr) : Surface.Statement :=
  .assign
    (.local destination.destinationName destination.destinationSurfaceType)
    (Direct.boxCall zeroExpression)

/-- The exact source-stage Clight statement for one erased jump argument. -/
def jumpErasedClightStatement
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      JoinParameterLocal directContext clightContext loweringState
        parameter)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier)
        (Box.functionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier
        (RuntimeHeaderClight.objectPointerType clightContext)))

/-- Deterministic lowering of one erased jump-argument assignment. -/
structure JumpErasedLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      JoinParameterLocal directContext clightContext loweringState
        parameter)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  zeroExpression : Surface.Expr
  zeroEmission :
    Direct.natLiteral directContext 0 = .ok zeroExpression
  argumentEmission :
    Direct.emitArg directContext (.erased : Arg .impure) =
      .ok (Direct.boxCall zeroExpression)
  statementLowering :
    (ToClight.lowerStatement clightContext
      (jumpErasedSurfaceStatement destination zeroExpression)).run
        loweringState =
      .ok
        (jumpErasedClightStatement header destination fresh,
          fresh.finalState)

namespace JumpErasedLowering

/-- Build the complete singleton certificate from the emitted zero literal. -/
def ofZeroEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (destination :
      JoinParameterLocal directContext clightContext loweringState
        parameter)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (zeroExpression : Surface.Expr)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok zeroExpression) :
    JumpErasedLowering header destination fresh := by
  have leftLowering :=
    SemanticBridge.lower_local_lvalue clightContext loweringState
      destination.generatedLocal.binding destination.destinationName
      destination.destinationSurfaceType
      destination.generatedLocal.resolves destination.generatedLocal.kind
  have functionLowering :=
    Box.lowerFunction header loweringState
  have argumentLowering :=
    Box.lowerNatLiteralArguments directContext clightContext compatibility
      0 zeroExpression loweringState zeroEmission
  have assignmentLowering :=
    ToClight.lower_assignment_call_no_setup
      (context := clightContext)
      (initialState := loweringState)
      (leftState := loweringState)
      (functionState := loweringState)
      (argumentState := loweringState)
      (finalState := fresh.finalState)
      (surfaceLeft :=
        .local destination.destinationName destination.destinationSurfaceType)
      (surfaceFunction :=
        Direct.runtimeFunctionWithPrototype
          BoxHeader.boxName .leanObjectPointer EmitC.Box.surfaceParameters)
      (surfaceArguments := [zeroExpression])
      (surfaceResult := .leanObjectPointer)
      (clightLeft :=
        .variable (ToClight.localExpr destination.generatedLocal.binding))
      (clightFunction := Box.functionExpression header)
      (clightArguments := [emittedNatLiteralClightExpr clightContext 0])
      (clightResult :=
        RuntimeHeaderClight.objectPointerType clightContext)
      (result := fresh.identifier)
      (by simp [Surface.CType.leanObjectPointer])
      leftLowering functionLowering argumentLowering
      (RuntimeHeaderClight.ofType_leanObjectPointer clightContext)
      fresh.lower
  exact {
    zeroExpression := zeroExpression
    zeroEmission := zeroEmission
    argumentEmission := by
      change
        Direct.boxCall <$> Direct.natLiteral directContext 0 =
          .ok (Direct.boxCall zeroExpression)
      rw [zeroEmission]
      rfl
    statementLowering := by
      simpa [jumpErasedSurfaceStatement,
        jumpErasedClightStatement, Direct.boxCall,
        Direct.runtimeCallWithPrototype, EmitC.Box.surfaceParameters,
        Direct.boxParameterTypes, BoxHeader.boxName,
        ToClight.assignLValue] using assignmentLowering
  }

/-- The singleton erased assignment preserves all source-local bindings. -/
theorem locals_eq
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    {destination :
      JoinParameterLocal directContext clightContext loweringState
        parameter}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (_lowering :
      JumpErasedLowering header destination fresh) :
    fresh.finalState.locals = loweringState.locals := by
  rfl

end JumpErasedLowering

end CertiLean.EmitC.Clight1
