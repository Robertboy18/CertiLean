/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Let.Located

/-!
# Projection lets

The deterministic lowering of a constructor projection let.
-/

@[expose] public section

/-!
## Deterministic lowering of projection lets

This module lifts the exact object, machine-word, and scalar projection
expressions into the complete singleton assignment emitted for an ordinary
LCNF let. Runtime execution of the reconstructed internal getter and the
destination store remain separate later boundaries.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Shared Surface-C shape of a projection call assigned to a let local. -/
def projectionSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (function : Surface.Expr)
    (arguments : List Surface.Expr)
    (resultType : Surface.CType) : Surface.Statement :=
  .assign
    (.local (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType)
    (.call function arguments resultType)

/-- Shared Clight shape of the corresponding call and destination store. -/
def projectionClightStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (function : Clight.Expr)
    (arguments : List Clight.Expr)
    (resultType : Clight.CType)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        resultType) : Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier) function arguments))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier resultType))

/-- Compiler certificate shared by all projection lets. -/
structure ProjectionLetLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (surfaceFunction : Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (surfaceResult : Surface.CType)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (clightResult : Clight.CType)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        clightResult) : Type where
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [projectionSurfaceStatement destination surfaceFunction
          surfaceArguments surfaceResult]
  statementLowering :
    (ToClight.lowerStatement clightContext
      (projectionSurfaceStatement destination surfaceFunction
        surfaceArguments surfaceResult)).run loweringState =
      .ok
        (projectionClightStatement destination clightFunction
          clightArguments clightResult fresh,
          fresh.finalState)

end CertiLean.EmitC.Simulation

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.Simulation.projectionSurfaceStatement
