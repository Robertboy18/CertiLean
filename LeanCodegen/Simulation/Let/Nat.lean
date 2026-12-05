/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Let.String

/-!
# Natural-literal lets

The source-stage lowering of unsigned natural-literal lets.
-/

/-!
## Source-stage lowering of natural lets

This module records the exact unsigned-natural assignment before
`SimplLocals`. The emitted Surface-C statement and generated call expression
are unchanged, while the complete-program function atom denotes the restored
Clight1 `lean_unsigned_to_nat` body.
-/

namespace LeanCodegen.EmitC.Clight1

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.Simulation

/--
Checked source-stage lowering of a natural literal below
`UInt32.size`.
-/
structure NaturalUnsignedLiteralLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      LiteralRuntimeHeader.BoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (value : Nat)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  range : value < UInt32.size
  surfaceArgument : Surface.Expr
  argumentEmission :
    Direct.integerLiteral directContext value .unsigned =
      .ok surfaceArgument
  valueEmission :
    Direct.emitLiteralValue directContext (.nat value) =
      .ok (naturalUnsignedSurfaceValue surfaceArgument)
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [scalarLiteralSurfaceStatement destination
          (naturalUnsignedSurfaceValue surfaceArgument)]
  statementLowering :
    (ToClight.lowerStatement clightContext
      (scalarLiteralSurfaceStatement destination
        (naturalUnsignedSurfaceValue surfaceArgument))).run loweringState =
      .ok
        (literalCallClightStatement destination
          (LiteralCallLowering.unsignedFunctionExpression header)
          [_root_.LeanCodegen.EmitC.LiteralLowering.emittedIntegerLiteralClightExpr
              clightContext value .unsigned]
          fresh,
          fresh.finalState)

namespace NaturalUnsignedLiteralLowering

/--
Successful unsigned-natural emission determines its complete checked Clight1
assignment lowering.
-/
theorem ofEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralRuntimeHeader.BoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    {value : Nat}
    (range : value < UInt32.size)
    (valueShape : declaration.value = .lit (.nat value))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Nonempty
      (NaturalUnsignedLiteralLowering
        header destination value fresh) := by
  -- The Rocq import's kernel overflows its stack converting
  -- `emitLiteralValue directContext (.nat value)` against its `if` body from
  -- the `if` side, whose test reduces `UInt32.size`. `unfold` is an `Eq.refl`
  -- of the `if` body and the error step is over any literal, so no check of
  -- this proof reduces the test.
  have unfold :
      Direct.emitLiteralValue directContext (.nat value) = _ :=
    Eq.refl (do
      if value < UInt32.size then
        return Direct.runtimeCallWithPrototype
          "lean_unsigned_to_nat" .leanObjectPointer
          Direct.unsignedToNatParameterTypes
          [← Direct.integerLiteral directContext value .unsigned]
      else
        return Direct.runtimeCallWithPrototype
          "lean_cstr_to_nat" .leanObjectPointer
          (Direct.cstrToNatParameterTypes directContext)
          [.string (toString value) directContext.target.charSignedness] :
      Direct.EmitResult Direct.SExpr)
  cases argumentEmission :
      Direct.integerLiteral directContext value .unsigned with
  | error error =>
      have literalError :
          Direct.emitLiteralValue directContext (.nat value) =
            .error error := by
        rw [unfold, ite_eq_left range, argumentEmission]
        rfl
      have letError :
          ∀ {literal : LitValue}, declaration.value = .lit literal →
            Direct.emitLiteralValue directContext literal = .error error →
              Direct.emitLet directContext declaration = .error error := by
        intro literal literalShape literalEmission
        simp only [Direct.emitLet, destination.typeEmission, literalShape,
          Direct.emitLiteral, literalEmission, Bind.bind, Except.bind]
      rw [letError valueShape literalError] at emission
      cases emission
  | ok surfaceArgument =>
      have valueEmission :
          Direct.emitLiteralValue directContext (.nat value) =
            .ok (naturalUnsignedSurfaceValue surfaceArgument) := by
        rw [unfold, ite_eq_left range, argumentEmission]
        rfl
      have emissionEq :
          Direct.emitLet directContext declaration =
            .ok
              [scalarLiteralSurfaceStatement destination
                (naturalUnsignedSurfaceValue surfaceArgument)] := by
        simpa [scalarLiteralSurfaceStatement] using
          SemanticBridge.emitLet_literal_assignment valueShape
            destination.typeEmission valueEmission
      have leftLowering :=
        SemanticBridge.lower_local_lvalue clightContext loweringState
          destination.generatedLocal.binding
          (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType
          destination.generatedLocal.resolves
          destination.generatedLocal.kind
      have functionLowering :=
        LiteralCallLowering.lowerUnsignedFunction header loweringState
      have argumentLowering :=
        LiteralCallLowering.lowerUnsignedArguments
          directContext clightContext compatibility value surfaceArgument
          loweringState argumentEmission
      have assignmentLowering :=
        ToClight.lower_assignment_call_no_setup
          (context := clightContext)
          (initialState := loweringState)
          (leftState := loweringState)
          (functionState := loweringState)
          (argumentState := loweringState)
          (finalState := fresh.finalState)
          (surfaceLeft :=
            .local (Direct.binderName declaration.binderName)
              destination.destinationSurfaceType)
          (surfaceFunction :=
            Direct.runtimeFunctionWithPrototype
              LiteralInlineClight.unsignedToNatName .leanObjectPointer
              _root_.LeanCodegen.EmitC.LiteralCallLowering.unsignedSurfaceParameters)
          (surfaceArguments := [surfaceArgument])
          (surfaceResult := .leanObjectPointer)
          (clightLeft :=
            .variable
              (ToClight.localExpr destination.generatedLocal.binding))
          (clightFunction :=
            LiteralCallLowering.unsignedFunctionExpression header)
          (clightArguments :=
            [_root_.LeanCodegen.EmitC.LiteralLowering.emittedIntegerLiteralClightExpr
                clightContext value .unsigned])
          (clightResult :=
            RuntimeHeaderClight.objectPointerType clightContext)
          (result := fresh.identifier)
          (by simp [Surface.CType.leanObjectPointer])
          leftLowering functionLowering argumentLowering
          (RuntimeHeaderClight.ofType_leanObjectPointer clightContext) fresh.lower
      exact ⟨{
        range
        surfaceArgument
        argumentEmission
        valueEmission
        prefixEmission := emissionEq
        statementLowering := by
          simpa [scalarLiteralSurfaceStatement,
            literalCallClightStatement,
            naturalUnsignedSurfaceValue,
            Direct.runtimeCallWithPrototype,
            ToClight.assignLValue] using assignmentLowering
      }⟩

/-- Lift the exact assignment lowering to its emitted singleton prefix. -/
theorem prefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      LiteralRuntimeHeader.BoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState
        declaration}
    {value : Nat}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (certificate :
      NaturalUnsignedLiteralLowering
        header destination value fresh) :
    (ToClight.lowerStatements clightContext
      [scalarLiteralSurfaceStatement destination
        (naturalUnsignedSurfaceValue certificate.surfaceArgument)]).run
        loweringState =
      .ok
        ([literalCallClightStatement destination
          (LiteralCallLowering.unsignedFunctionExpression header)
          [_root_.LeanCodegen.EmitC.LiteralLowering.emittedIntegerLiteralClightExpr
              clightContext value .unsigned]
          fresh],
          fresh.finalState) :=
  SemanticBridge.lowerStatements_singleton certificate.statementLowering

end NaturalUnsignedLiteralLowering

end LeanCodegen.EmitC.Clight1
