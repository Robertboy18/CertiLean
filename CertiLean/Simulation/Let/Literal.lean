/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Let.Located
import CertiLean.Simulation.Call.Literal

/-!
# Literal lets

The common part of literal lets: deterministic lowering of literal bindings and of
call-valued literals, and the membership of their strings in the final string
table.
-/

/-!
## Deterministic lowering of literal let bindings

This module lifts exact literal-expression lowering to the real singleton
assignment emitted by `Direct.emitLet`. Runtime evaluation is not part of this
module.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- The exact Surface-C assignment emitted for a scalar literal let. -/
def scalarLiteralSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (surfaceValue : Surface.Expr) : Surface.Statement :=
  .assign
    (.local (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType)
    surfaceValue

/-- The exact Clight assignment obtained from a scalar literal let. -/
def scalarLiteralClightStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (literal : LitValue) : Clight.Statement :=
  .sequence .skip
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (LiteralLowering.scalarLiteralClightExpr clightContext literal))

/--
Compiler certificate for one scalar-literal assignment.

The right-hand expression is recovered from the actual emitter result, while
the checked Clight statement is determined by the literal and generated local.
-/
structure ScalarLiteralLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (literal : LitValue) : Type where
  scalar :
    LiteralLowering.IsScalarLiteral literal
  surfaceValue : Surface.Expr
  valueEmission :
    Direct.emitLiteralValue directContext literal = .ok surfaceValue
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [scalarLiteralSurfaceStatement destination
          surfaceValue]
  statementLowering :
    (ToClight.lowerStatement clightContext
      (scalarLiteralSurfaceStatement destination
        surfaceValue)).run loweringState =
      .ok
        (scalarLiteralClightStatement destination literal,
          loweringState)

namespace ScalarLiteralLowering

/--
Successful scalar-literal emission determines the complete checked assignment
lowering without accepting an independently chosen Clight expression.
-/
theorem ofEmission
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      LiteralLowering.TargetCompatibility
        directContext clightContext)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    {literal : LitValue}
    (scalar :
      LiteralLowering.IsScalarLiteral literal)
    (valueShape : declaration.value = .lit literal)
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix) :
    Nonempty
      (ScalarLiteralLowering destination literal) := by
  cases valueEmission :
      Direct.emitLiteralValue directContext literal with
  | error error =>
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitLiteral, valueEmission, Bind.bind, Except.bind] at emission
      cases emission
  | ok surfaceValue =>
      have leftLowering :=
        SemanticBridge.lower_local_lvalue clightContext loweringState
          destination.generatedLocal.binding
          (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType
          destination.generatedLocal.resolves
          destination.generatedLocal.kind
      have rightLowering :=
        LiteralLowering.lowerEmittedScalarLiteralValue
          directContext clightContext compatibility scalar surfaceValue
          loweringState valueEmission
      have assignmentLowering :=
        ToClight.lower_assignment_no_setup
          (context := clightContext)
          (initialState := loweringState)
          (leftState := loweringState)
          (finalState := loweringState)
          (surfaceLeft :=
            .local (Direct.binderName declaration.binderName)
              destination.destinationSurfaceType)
          (surfaceRight := surfaceValue)
          (clightLeft :=
            .variable
              (ToClight.localExpr destination.generatedLocal.binding))
          (clightRight :=
            LiteralLowering.scalarLiteralClightExpr
              clightContext literal)
          leftLowering rightLowering
      have emissionEq :
          Direct.emitLet directContext declaration =
            .ok
              [scalarLiteralSurfaceStatement destination
                surfaceValue] := by
        simpa [scalarLiteralSurfaceStatement] using
          SemanticBridge.emitLet_literal_assignment valueShape
            destination.typeEmission valueEmission
      have prefixShape :
          surfacePrefix =
            [scalarLiteralSurfaceStatement destination
              surfaceValue] :=
        Except.ok.inj (emission.symm.trans emissionEq)
      subst surfacePrefix
      exact ⟨{
        scalar := scalar
        surfaceValue := surfaceValue
        valueEmission := valueEmission
        prefixEmission := emissionEq
        statementLowering := by
          simpa [scalarLiteralSurfaceStatement,
            scalarLiteralClightStatement,
            ToClight.assignLValue] using assignmentLowering
      }⟩

/-- Lift the exact scalar assignment lowering to its singleton prefix. -/
theorem prefixLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState
        declaration}
    {literal : LitValue}
    (certificate :
      ScalarLiteralLowering destination literal) :
    (ToClight.lowerStatements clightContext
      [scalarLiteralSurfaceStatement destination
        certificate.surfaceValue]).run loweringState =
      .ok
        ([scalarLiteralClightStatement destination literal],
          loweringState) :=
  SemanticBridge.lowerStatements_singleton certificate.statementLowering

end ScalarLiteralLowering

end CertiLean.EmitC.Simulation

/-!
## Deterministic lowering of call-valued literals

Natural and string literals are emitted as calls into the Lean runtime. This
module proves the exact checked lowering of the following generated call shapes:

* an unsigned immediate passed to `lean_unsigned_to_nat`;
* a decimal string passed to `lean_cstr_to_nat`;
* a byte string and its two lengths passed to `lean_mk_string_unchecked`.

The word route is certified separately in `Let/Word.lean` and included in the total
`NaturalLiteralLowering` certificate. String-global registration and temporary allocation are kept explicit because
both are real state transitions of the Surface-C to Clight lowerer.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- The Clight statement of a call-valued literal let: the call of `function` on `arguments` into the fresh
object-pointer temporary, then the assignment of that temporary to the destination local. -/
def literalCallClightStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (function : Clight.Expr)
    (arguments : List Clight.Expr)
    {temporaryState : ToClight.State}
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext temporaryState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier) function arguments))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier
        (RuntimeHeaderClight.objectPointerType clightContext)))

/-- The Surface-C call `lean_unsigned_to_nat(argument)` emitted for a natural literal below `UInt32.size`. -/
def naturalUnsignedSurfaceValue
    (argument : Surface.Expr) : Surface.Expr :=
  Direct.runtimeCallWithPrototype
    LiteralInlineClight.unsignedToNatName .leanObjectPointer
    Direct.unsignedToNatParameterTypes [argument]

/-- The Surface-C call `lean_cstr_to_nat` on the decimal string of `value`, emitted for a natural literal of at least
`UInt64.size`. -/
def naturalCstrSurfaceValue
    (directContext : Direct.Context)
    (value : Nat) : Surface.Expr :=
  Direct.runtimeCallWithPrototype
    LiteralHeaderClight.cstrToNatName .leanObjectPointer
    (Direct.cstrToNatParameterTypes directContext)
    [.string (toString value) directContext.target.charSignedness]

/-- The wide literal let uses a word argument until the first value outside `uint64_t`. -/
def naturalWideSurfaceValue (directContext : Direct.Context) (value : Nat) : Surface.Expr :=
  if value < UInt64.size then
    Direct.runtimeCallWithPrototype "lean_uint64_to_nat" .leanObjectPointer [.uint64]
      [.integer value .unsignedLongLong (.longLong .unsigned)]
  else naturalCstrSurfaceValue directContext value

theorem emitLet_wideNatural {directContext : Direct.Context} {clightContext : ToClight.Context}
    {loweringState : ToClight.State} {declaration : LetDecl .impure}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    (destination : LetLocal directContext clightContext loweringState declaration) {value : Nat}
    (range : ¬ value < UInt32.size) (valueShape : declaration.value = .lit (.nat value)) :
    Direct.emitLet directContext declaration = .ok [scalarLiteralSurfaceStatement destination
      (naturalWideSurfaceValue directContext value)] := by
  have emitted : Direct.emitLiteralValue directContext (.nat value) =
      .ok (naturalWideSurfaceValue directContext value) := by
    by_cases word : value < UInt64.size
    · rw [Direct.emitLiteralValue_nat_uint64 directContext range word]
      simp [naturalWideSurfaceValue, word, Direct.integerLiteral, Surface.integerLiteralType,
        Surface.fitsUnsignedDecimal, compatibility.target_eq, compatibility.longLong_supported,
        Pure.pure, Except.pure]
      rfl
    · simpa [naturalWideSurfaceValue, word, naturalCstrSurfaceValue, LiteralHeaderClight.cstrToNatName]
        using Direct.emitLiteralValue_nat_decimal directContext word
  exact SemanticBridge.emitLet_literal_assignment valueShape destination.typeEmission emitted

/-- Invert successful prefix lowering without assuming that the wide literal has a decimal string. -/
theorem lowerWideNaturalPrefix {directContext : Direct.Context} {clightContext : ToClight.Context}
    {loweringState finalState : ToClight.State} {declaration : LetDecl .impure}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    (destination : LetLocal directContext clightContext loweringState declaration) {value : Nat}
    (range : ¬ value < UInt32.size) (valueShape : declaration.value = .lit (.nat value))
    {surfacePrefix : List Surface.Statement} {clightPrefix : List Clight.Statement}
    (emission : Direct.emitLet directContext declaration = .ok surfacePrefix)
    (lowering : (ToClight.lowerStatements clightContext surfacePrefix).run loweringState =
      .ok (clightPrefix, finalState)) :
    ∃ statement, (ToClight.lowerStatement clightContext (scalarLiteralSurfaceStatement destination
      (naturalWideSurfaceValue directContext value))).run loweringState = .ok (statement, finalState) ∧
      clightPrefix = [statement] := by
  cases Except.ok.inj (emission.symm.trans (emitLet_wideNatural compatibility destination range valueShape))
  exact ToClight.lowerStatements_singleton_success lowering

/-- The Surface-C call `lean_mk_string_unchecked` on the string `value` and the byte-size and length expressions,
emitted for a string literal. -/
def stringSurfaceValue
    (directContext : Direct.Context)
    (value : String)
    (byteExpression lengthExpression : Surface.Expr) : Surface.Expr :=
  Direct.runtimeCallWithPrototype
    LiteralHeaderClight.mkStringUncheckedName .leanObjectPointer
    (Direct.mkStringUncheckedParameterTypes directContext)
    [.string value directContext.target.charSignedness,
      byteExpression, lengthExpression]

/-- Exact decimal emission and checked lowering. The historical `range` field is retained;
`decimalRange` derives the actual `UInt64.size` bound from `valueEmission`. -/
structure NaturalCstrLiteralLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (value : Nat)
    (registration :
      LiteralStringLowering.Registration clightContext loweringState
        (toString value))
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  range : ¬ value < UInt32.size
  valueEmission :
    Direct.emitLiteralValue directContext (.nat value) =
      .ok (naturalCstrSurfaceValue directContext value)
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [scalarLiteralSurfaceStatement destination
          (naturalCstrSurfaceValue directContext value)]
  statementLowering :
    (ToClight.lowerStatement clightContext
      (scalarLiteralSurfaceStatement destination
        (naturalCstrSurfaceValue directContext value))).run loweringState =
      .ok
        (literalCallClightStatement destination
          (LiteralCallLowering.cstrFunctionExpression header)
          [LiteralStringLowering.clightExpr clightContext
            (toString value) registration.identifier]
          fresh,
          fresh.finalState)

namespace NaturalCstrLiteralLowering

/-- A natural literal let of a value of at least `UInt64.size` has a `NaturalCstrLiteralLowering`, given the target
compatibility of natural literals, a string registration of its decimal string and a fresh temporary. -/
theorem ofDecimalEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {value : Nat}
    (range : ¬ value < UInt64.size)
    (valueShape : declaration.value = .lit (.nat value))
    (registration :
      LiteralStringLowering.Registration clightContext loweringState
        (toString value))
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Nonempty
      (NaturalCstrLiteralLowering
        header destination value registration fresh) := by
  have valueEmission :
      Direct.emitLiteralValue directContext (.nat value) =
        .ok (naturalCstrSurfaceValue directContext value) := by
    simpa [naturalCstrSurfaceValue, LiteralHeaderClight.cstrToNatName] using
      Direct.emitLiteralValue_nat_decimal directContext range
  have emissionEq :
      Direct.emitLet directContext declaration =
        .ok
          [scalarLiteralSurfaceStatement destination
            (naturalCstrSurfaceValue directContext value)] := by
    simpa [scalarLiteralSurfaceStatement] using
      SemanticBridge.emitLet_literal_assignment valueShape
        destination.typeEmission valueEmission
  have leftLowering :=
    SemanticBridge.lower_local_lvalue clightContext loweringState
      destination.generatedLocal.binding
      (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType
      destination.generatedLocal.resolves destination.generatedLocal.kind
  have functionLowering :=
    LiteralCallLowering.lowerCstrFunction directContext compatibility header
      loweringState
  have argumentLowering :=
    LiteralCallLowering.lowerCstrArguments compatibility registration
  have assignmentLowering :=
    ToClight.lower_assignment_call_no_setup
      (context := clightContext)
      (initialState := loweringState)
      (leftState := loweringState)
      (functionState := loweringState)
      (argumentState := registration.finalState)
      (finalState := fresh.finalState)
      (surfaceLeft :=
        .local (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType)
      (surfaceFunction :=
        Direct.runtimeFunctionWithPrototype
          LiteralHeaderClight.cstrToNatName .leanObjectPointer
          (Direct.cstrToNatParameterTypes directContext))
      (surfaceArguments :=
        [.string (toString value) directContext.target.charSignedness])
      (surfaceResult := .leanObjectPointer)
      (clightLeft :=
        .variable (ToClight.localExpr destination.generatedLocal.binding))
      (clightFunction := LiteralCallLowering.cstrFunctionExpression header)
      (clightArguments :=
        [LiteralStringLowering.clightExpr clightContext
          (toString value) registration.identifier])
      (clightResult := RuntimeHeaderClight.objectPointerType clightContext)
      (result := fresh.identifier)
      (by simp [Surface.CType.leanObjectPointer])
      leftLowering functionLowering argumentLowering
      (RuntimeHeaderClight.ofType_leanObjectPointer clightContext) fresh.lower
  exact ⟨{
    range := fun small => range (Nat.lt_trans small (by decide))
    valueEmission := valueEmission
    prefixEmission := emissionEq
    statementLowering := by
      simpa [scalarLiteralSurfaceStatement,
        literalCallClightStatement, naturalCstrSurfaceValue,
        Direct.runtimeCallWithPrototype, ToClight.assignLValue] using
        assignmentLowering
  }⟩

/--
Recover string registration and the result temporary directly from successful
lowering of the exact emitted decimal-natural assignment.
-/
theorem ofDecimalStatementLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState finalState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {value : Nat}
    (range : ¬ value < UInt64.size)
    (valueShape : declaration.value = .lit (.nat value))
    {clightStatement : Clight.Statement}
    (statementLowering :
      (ToClight.lowerStatement clightContext
        (scalarLiteralSurfaceStatement destination
          (naturalCstrSurfaceValue directContext value))).run loweringState =
        .ok (clightStatement, finalState)) :
    ∃ registration :
        LiteralStringLowering.Registration clightContext loweringState
          (toString value),
      ∃ fresh :
          ToClight.FreshTemporaryCertificate clightContext
            registration.finalState
            (RuntimeHeaderClight.objectPointerType clightContext),
        Nonempty
          (NaturalCstrLiteralLowering
            header destination value registration fresh) := by
  obtain
      ⟨_binding, loweredRight, _localResolution, rightLowering,
        _statementShape⟩ :=
    ToClight.lower_local_assignment_success statementLowering
  obtain
      ⟨loweredFunction, functionState, argumentSetup, clightArguments,
        argumentState, clightResult, _result, functionLowering,
        argumentLowering, resultTypeLowering, freshLowering,
        _loweredShape⟩ :=
    ToClight.lower_call_success
      (surfaceResult := Surface.CType.leanObjectPointer)
      (by simp [Surface.CType.leanObjectPointer])
      (by
        simpa [naturalCstrSurfaceValue,
          Direct.runtimeCallWithPrototype] using rightLowering)
  have expectedFunctionLowering :=
    LiteralCallLowering.lowerCstrFunction directContext compatibility header
      loweringState
  have functionOutputShape :
      ({ setup := []
         value := LiteralCallLowering.cstrFunctionExpression header },
        loweringState) =
        (loweredFunction, functionState) :=
    Except.ok.inj
      (expectedFunctionLowering.symm.trans functionLowering)
  have functionStateShape :
      loweringState = functionState :=
    congrArg Prod.snd functionOutputShape
  subst functionState
  obtain
      ⟨loweredHead, _headState, _tailSetup, _tailExpressions,
        headLowering, _tailLowering, _argumentSetupShape,
        _argumentExpressionsShape⟩ :=
    ToClight.lowerExprList_cons_success argumentLowering
  have decimalStringShape :
      toString value = value.repr := rfl
  have headLoweringEq :
      (ToClight.lowerExpr clightContext
        (.string (toString value)
          clightContext.target.charSignedness)).run loweringState =
        .ok (loweredHead, _headState) := by
    simpa only [compatibility.target_eq, decimalStringShape] using
      headLowering
  obtain
      ⟨registration, _registrationStateShape,
        _loweredHeadShape⟩ :=
    LiteralStringLowering.Registration.ofLowering headLoweringEq
  have expectedArgumentLowering :=
    LiteralCallLowering.lowerCstrArguments compatibility registration
  have argumentOutputShape :
      (([],
          [LiteralStringLowering.clightExpr clightContext
            (toString value) registration.identifier]),
        registration.finalState) =
        ((argumentSetup, clightArguments), argumentState) :=
    Except.ok.inj
      (expectedArgumentLowering.symm.trans argumentLowering)
  have argumentStateShape :
      registration.finalState = argumentState :=
    congrArg Prod.snd argumentOutputShape
  subst argumentState
  have clightResultShape :
      RuntimeHeaderClight.objectPointerType clightContext =
        clightResult :=
    Except.ok.inj
      ((RuntimeHeaderClight.ofType_leanObjectPointer clightContext).symm.trans
        resultTypeLowering)
  subst clightResult
  obtain ⟨fresh, _identifierShape, _finalStateShape⟩ :=
    ToClight.FreshTemporaryCertificate.ofLowering freshLowering
  exact
    ⟨registration, fresh,
      ofDecimalEmission compatibility header destination range valueShape
        registration fresh⟩

/--
Recover the complete decimal-natural lowering certificate from the exact
checked lowering of its emitted basic-block prefix.
-/
theorem ofDecimalPrefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState finalState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {value : Nat}
    (range : ¬ value < UInt64.size)
    (valueShape : declaration.value = .lit (.nat value))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    {clightPrefix : List Clight.Statement}
    (prefixLowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          loweringState =
        .ok (clightPrefix, finalState)) :
    ∃ registration :
        LiteralStringLowering.Registration clightContext loweringState
          (toString value),
      ∃ fresh :
          ToClight.FreshTemporaryCertificate clightContext
            registration.finalState
            (RuntimeHeaderClight.objectPointerType clightContext),
        Nonempty
          (NaturalCstrLiteralLowering
            header destination value registration fresh) := by
  have valueEmission :
      Direct.emitLiteralValue directContext (.nat value) =
        .ok (naturalCstrSurfaceValue directContext value) := by
    simpa [naturalCstrSurfaceValue, LiteralHeaderClight.cstrToNatName] using
      Direct.emitLiteralValue_nat_decimal directContext range
  have emissionEq :
      Direct.emitLet directContext declaration =
        .ok
          [scalarLiteralSurfaceStatement destination
            (naturalCstrSurfaceValue directContext value)] := by
    simpa [scalarLiteralSurfaceStatement] using
      SemanticBridge.emitLet_literal_assignment valueShape
        destination.typeEmission valueEmission
  have surfaceShape :
      surfacePrefix =
        [scalarLiteralSurfaceStatement destination
          (naturalCstrSurfaceValue directContext value)] :=
    Except.ok.inj (emission.symm.trans emissionEq)
  subst surfacePrefix
  obtain ⟨clightStatement, statementLowering, _clightPrefixShape⟩ :=
    ToClight.lowerStatements_singleton_success prefixLowering
  exact
    ofDecimalStatementLowering compatibility header destination range valueShape
      statementLowering

/-- Exact decimal emission rules out the entire new word interval, without changing
    the historical range field or adding a premise to certificate consumers. -/
theorem decimalRange
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {value : Nat}
    {registration :
      LiteralStringLowering.Registration clightContext loweringState
        (toString value)}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (certificate :
      NaturalCstrLiteralLowering
        header destination value registration fresh) :
    ¬ value < UInt64.size :=
  (Direct.emitLiteralValue_nat_decimal_iff directContext).mp (by
    simpa [naturalCstrSurfaceValue, LiteralHeaderClight.cstrToNatName] using
      certificate.valueEmission)

/-- The emitted singleton prefix of a large natural literal let lowers to the singleton list of its
`literalCallClightStatement`, ending in the fresh temporary's final state. -/
theorem prefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {value : Nat}
    {registration :
      LiteralStringLowering.Registration clightContext loweringState
        (toString value)}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (certificate :
      NaturalCstrLiteralLowering
        header destination value registration fresh) :
    (ToClight.lowerStatements clightContext
      [scalarLiteralSurfaceStatement destination
        (naturalCstrSurfaceValue directContext value)]).run loweringState =
      .ok
        ([literalCallClightStatement destination
          (LiteralCallLowering.cstrFunctionExpression header)
          [LiteralStringLowering.clightExpr clightContext
            (toString value) registration.identifier]
          fresh],
          fresh.finalState) :=
  SemanticBridge.lowerStatements_singleton certificate.statementLowering

/--
The decimal string registered for this natural remains present after the
result temporary is allocated.
-/
theorem finalStringEntryMember
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {value : Nat}
    {registration :
      LiteralStringLowering.Registration clightContext loweringState
        (toString value)}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (_certificate :
      NaturalCstrLiteralLowering
        header destination value registration fresh) :
    (toString value, registration.identifier) ∈
      fresh.finalState.stringTable.entries := by
  have extension :=
    ToClight.freshTemporary_preservesRelation (relation := ToClight.StringRegistryExtension) clightContext
      (RuntimeHeaderClight.objectPointerType clightContext)
      registration.finalState fresh.identifier fresh.finalState fresh.lower
  exact
    extension.entries
      (toString value, registration.identifier)
      registration.finalEntryMember

end NaturalCstrLiteralLowering

/-- Emission and checked lowering of a string literal `value`: the let emits one assignment of `stringSurfaceValue` with
its byte-size and length literals, which lowers to `literalCallClightStatement` with a `lean_mk_string_unchecked` call.
-/
structure StringLiteralLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (value : String)
    (registration :
      LiteralStringLowering.Registration clightContext loweringState value)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  byteExpression : Surface.Expr
  lengthExpression : Surface.Expr
  byteEmission :
    Direct.natLiteral directContext value.utf8ByteSize = .ok byteExpression
  lengthEmission :
    Direct.natLiteral directContext value.length = .ok lengthExpression
  valueEmission :
    Direct.emitLiteralValue directContext (.str value) =
      .ok (stringSurfaceValue directContext value
        byteExpression lengthExpression)
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [scalarLiteralSurfaceStatement destination
          (stringSurfaceValue directContext value
            byteExpression lengthExpression)]
  statementLowering :
    (ToClight.lowerStatement clightContext
      (scalarLiteralSurfaceStatement destination
        (stringSurfaceValue directContext value
          byteExpression lengthExpression))).run loweringState =
      .ok
        (literalCallClightStatement destination
          (LiteralCallLowering.stringFunctionExpression header)
          [LiteralStringLowering.clightExpr clightContext value
              registration.identifier,
            emittedNatLiteralClightExpr clightContext value.utf8ByteSize,
            emittedNatLiteralClightExpr clightContext value.length]
          fresh,
          fresh.finalState)

namespace StringLiteralLowering

/-- A string literal let whose emission succeeds has a `StringLiteralLowering`, given the target compatibility of
natural literals, a string registration of `value` and a fresh temporary. -/
theorem ofEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {value : String}
    (valueShape : declaration.value = .lit (.str value))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (registration :
      LiteralStringLowering.Registration clightContext loweringState value)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Nonempty
      (StringLiteralLowering
        header destination value registration fresh) := by
  cases byteEmission :
      Direct.natLiteral directContext value.utf8ByteSize with
  | error error =>
      simp [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitLiteral, Direct.emitLiteralValue, byteEmission,
        Bind.bind, Except.bind] at emission
  | ok byteExpression =>
      cases lengthEmission :
          Direct.natLiteral directContext value.length with
      | error error =>
          simp [Direct.emitLet, destination.typeEmission, valueShape,
            Direct.emitLiteral, Direct.emitLiteralValue, byteEmission,
            lengthEmission, Bind.bind, Except.bind] at emission
      | ok lengthExpression =>
          have valueEmission :
              Direct.emitLiteralValue directContext (.str value) =
                .ok (stringSurfaceValue directContext value
                  byteExpression lengthExpression) := by
            simp [Direct.emitLiteralValue, byteEmission, lengthEmission,
              stringSurfaceValue,
              Direct.mkStringUncheckedParameterTypes,
              LiteralHeaderClight.mkStringUncheckedName,
              Bind.bind, Except.bind,
              Pure.pure, Except.pure]
          have emissionEq :
              Direct.emitLet directContext declaration =
                .ok
                  [scalarLiteralSurfaceStatement destination
                    (stringSurfaceValue directContext value
                      byteExpression lengthExpression)] := by
            simpa [scalarLiteralSurfaceStatement] using
              SemanticBridge.emitLet_literal_assignment valueShape
                destination.typeEmission valueEmission
          have surfaceShape :
              surfacePrefix =
                [scalarLiteralSurfaceStatement destination
                  (stringSurfaceValue directContext value
                    byteExpression lengthExpression)] :=
            Except.ok.inj (emission.symm.trans emissionEq)
          subst surfacePrefix
          have leftLowering :=
            SemanticBridge.lower_local_lvalue clightContext loweringState
              destination.generatedLocal.binding
              (Direct.binderName declaration.binderName)
              destination.destinationSurfaceType
              destination.generatedLocal.resolves
              destination.generatedLocal.kind
          have functionLowering :=
            LiteralCallLowering.lowerStringFunction directContext compatibility
              header loweringState
          have argumentLowering :=
            LiteralCallLowering.lowerStringArguments compatibility registration
              byteExpression lengthExpression byteEmission lengthEmission
          have assignmentLowering :=
            ToClight.lower_assignment_call_no_setup
              (context := clightContext)
              (initialState := loweringState)
              (leftState := loweringState)
              (functionState := loweringState)
              (argumentState := registration.finalState)
              (finalState := fresh.finalState)
              (surfaceLeft :=
                .local (Direct.binderName declaration.binderName)
                  destination.destinationSurfaceType)
              (surfaceFunction :=
                Direct.runtimeFunctionWithPrototype
                  LiteralHeaderClight.mkStringUncheckedName
                  .leanObjectPointer
                  (Direct.mkStringUncheckedParameterTypes directContext))
              (surfaceArguments :=
                [.string value directContext.target.charSignedness,
                  byteExpression, lengthExpression])
              (surfaceResult := .leanObjectPointer)
              (clightLeft :=
                .variable
                  (ToClight.localExpr destination.generatedLocal.binding))
              (clightFunction :=
                LiteralCallLowering.stringFunctionExpression header)
              (clightArguments :=
                [LiteralStringLowering.clightExpr clightContext value
                    registration.identifier,
                  emittedNatLiteralClightExpr clightContext value.utf8ByteSize,
                  emittedNatLiteralClightExpr clightContext value.length])
              (clightResult :=
                RuntimeHeaderClight.objectPointerType clightContext)
              (result := fresh.identifier)
              (by simp [Surface.CType.leanObjectPointer])
              leftLowering functionLowering argumentLowering
              (RuntimeHeaderClight.ofType_leanObjectPointer clightContext) fresh.lower
          exact ⟨{
            byteExpression := byteExpression
            lengthExpression := lengthExpression
            byteEmission := byteEmission
            lengthEmission := lengthEmission
            valueEmission := valueEmission
            prefixEmission := emissionEq
            statementLowering := by
              simpa [scalarLiteralSurfaceStatement,
                literalCallClightStatement, stringSurfaceValue,
                Direct.runtimeCallWithPrototype,
                ToClight.assignLValue] using assignmentLowering
          }⟩

/--
Recover string registration and the result temporary directly from successful
lowering of the exact emitted string-literal assignment.
-/
theorem ofStatementLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState finalState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {value : String}
    (valueShape : declaration.value = .lit (.str value))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    {byteExpression lengthExpression : Surface.Expr}
    (byteEmission :
      Direct.natLiteral directContext value.utf8ByteSize =
        .ok byteExpression)
    (lengthEmission :
      Direct.natLiteral directContext value.length =
        .ok lengthExpression)
    {clightStatement : Clight.Statement}
    (statementLowering :
      (ToClight.lowerStatement clightContext
        (scalarLiteralSurfaceStatement destination
          (stringSurfaceValue directContext value
            byteExpression lengthExpression))).run loweringState =
        .ok (clightStatement, finalState)) :
    ∃ registration :
        LiteralStringLowering.Registration clightContext loweringState value,
      ∃ fresh :
          ToClight.FreshTemporaryCertificate clightContext
            registration.finalState
            (RuntimeHeaderClight.objectPointerType clightContext),
        Nonempty
          (StringLiteralLowering
            header destination value registration fresh) := by
  obtain
      ⟨_binding, loweredRight, _localResolution, rightLowering,
        _statementShape⟩ :=
    ToClight.lower_local_assignment_success statementLowering
  obtain
      ⟨loweredFunction, functionState, argumentSetup, clightArguments,
        argumentState, clightResult, _result, functionLowering,
        argumentLowering, resultTypeLowering, freshLowering,
        _loweredShape⟩ :=
    ToClight.lower_call_success
      (surfaceResult := Surface.CType.leanObjectPointer)
      (by simp [Surface.CType.leanObjectPointer])
      (by
        simpa [stringSurfaceValue,
          Direct.runtimeCallWithPrototype] using rightLowering)
  have expectedFunctionLowering :=
    LiteralCallLowering.lowerStringFunction directContext compatibility header
      loweringState
  have functionOutputShape :
      ({ setup := []
         value := LiteralCallLowering.stringFunctionExpression header },
        loweringState) =
        (loweredFunction, functionState) :=
    Except.ok.inj
      (expectedFunctionLowering.symm.trans functionLowering)
  have functionStateShape :
      loweringState = functionState :=
    congrArg Prod.snd functionOutputShape
  subst functionState
  obtain
      ⟨loweredHead, _headState, _tailSetup, _tailExpressions,
        headLowering, _tailLowering, _argumentSetupShape,
        _argumentExpressionsShape⟩ :=
    ToClight.lowerExprList_cons_success argumentLowering
  have headLoweringEq :
      (ToClight.lowerExpr clightContext
        (.string value
          clightContext.target.charSignedness)).run loweringState =
        .ok (loweredHead, _headState) := by
    simpa only [compatibility.target_eq] using headLowering
  obtain
      ⟨registration, _registrationStateShape,
        _loweredHeadShape⟩ :=
    LiteralStringLowering.Registration.ofLowering headLoweringEq
  have expectedArgumentLowering :=
    LiteralCallLowering.lowerStringArguments compatibility registration
      byteExpression lengthExpression byteEmission lengthEmission
  have argumentOutputShape :
      (([],
          [LiteralStringLowering.clightExpr clightContext value
              registration.identifier,
            emittedNatLiteralClightExpr
              clightContext value.utf8ByteSize,
            emittedNatLiteralClightExpr
              clightContext value.length]),
        registration.finalState) =
        ((argumentSetup, clightArguments), argumentState) :=
    Except.ok.inj
      (expectedArgumentLowering.symm.trans argumentLowering)
  have argumentStateShape :
      registration.finalState = argumentState :=
    congrArg Prod.snd argumentOutputShape
  subst argumentState
  have clightResultShape :
      RuntimeHeaderClight.objectPointerType clightContext =
        clightResult :=
    Except.ok.inj
      ((RuntimeHeaderClight.ofType_leanObjectPointer clightContext).symm.trans
        resultTypeLowering)
  subst clightResult
  obtain ⟨fresh, _identifierShape, _finalStateShape⟩ :=
    ToClight.FreshTemporaryCertificate.ofLowering freshLowering
  exact
    ⟨registration, fresh,
      ofEmission compatibility header destination valueShape emission
        registration fresh⟩

/--
Recover the complete string-literal lowering certificate from the exact
checked lowering of its emitted basic-block prefix.
-/
theorem ofPrefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader)
    {loweringState finalState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {value : String}
    (valueShape : declaration.value = .lit (.str value))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    {clightPrefix : List Clight.Statement}
    (prefixLowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          loweringState =
        .ok (clightPrefix, finalState)) :
    ∃ registration :
        LiteralStringLowering.Registration clightContext loweringState value,
      ∃ fresh :
          ToClight.FreshTemporaryCertificate clightContext
            registration.finalState
            (RuntimeHeaderClight.objectPointerType clightContext),
        Nonempty
          (StringLiteralLowering
            header destination value registration fresh) := by
  cases byteEmission :
      Direct.natLiteral directContext value.utf8ByteSize with
  | error error =>
      simp [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitLiteral, Direct.emitLiteralValue, byteEmission,
        Bind.bind, Except.bind] at emission
  | ok byteExpression =>
      cases lengthEmission :
          Direct.natLiteral directContext value.length with
      | error error =>
          simp [Direct.emitLet, destination.typeEmission, valueShape,
            Direct.emitLiteral, Direct.emitLiteralValue, byteEmission,
            lengthEmission, Bind.bind, Except.bind] at emission
      | ok lengthExpression =>
          have valueEmission :
              Direct.emitLiteralValue directContext (.str value) =
                .ok (stringSurfaceValue directContext value
                  byteExpression lengthExpression) := by
            simp [Direct.emitLiteralValue, byteEmission, lengthEmission,
              stringSurfaceValue,
              Direct.mkStringUncheckedParameterTypes,
              LiteralHeaderClight.mkStringUncheckedName,
              Bind.bind, Except.bind,
              Pure.pure, Except.pure]
          have emissionEq :
              Direct.emitLet directContext declaration =
                .ok
                  [scalarLiteralSurfaceStatement destination
                    (stringSurfaceValue directContext value
                      byteExpression lengthExpression)] := by
            simpa [scalarLiteralSurfaceStatement] using
              SemanticBridge.emitLet_literal_assignment valueShape
                destination.typeEmission valueEmission
          have surfaceShape :
              surfacePrefix =
                [scalarLiteralSurfaceStatement destination
                  (stringSurfaceValue directContext value
                    byteExpression lengthExpression)] :=
            Except.ok.inj (emission.symm.trans emissionEq)
          subst surfacePrefix
          obtain
              ⟨clightStatement, statementLowering,
                _clightPrefixShape⟩ :=
            ToClight.lowerStatements_singleton_success prefixLowering
          exact
            ofStatementLowering compatibility header destination valueShape
              emission byteEmission lengthEmission statementLowering

/-- The emitted singleton prefix of a string literal let lowers to the singleton list of its
`literalCallClightStatement`, ending in the fresh temporary's final state. -/
theorem prefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {value : String}
    {registration :
      LiteralStringLowering.Registration clightContext loweringState value}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (certificate :
      StringLiteralLowering
        header destination value registration fresh) :
    (ToClight.lowerStatements clightContext
      [scalarLiteralSurfaceStatement destination
        (stringSurfaceValue directContext value
          certificate.byteExpression certificate.lengthExpression)]).run
        loweringState =
      .ok
        ([literalCallClightStatement destination
          (LiteralCallLowering.stringFunctionExpression header)
          [LiteralStringLowering.clightExpr clightContext value
              registration.identifier,
            emittedNatLiteralClightExpr clightContext value.utf8ByteSize,
            emittedNatLiteralClightExpr clightContext value.length]
          fresh],
          fresh.finalState) :=
  SemanticBridge.lowerStatements_singleton certificate.statementLowering

/--
The byte string registered for this literal remains present after the result
temporary is allocated.
-/
theorem finalStringEntryMember
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {value : String}
    {registration :
      LiteralStringLowering.Registration clightContext loweringState value}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext registration.finalState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (_certificate :
      StringLiteralLowering
        header destination value registration fresh) :
    (value, registration.identifier) ∈
      fresh.finalState.stringTable.entries := by
  have extension :=
    ToClight.freshTemporary_preservesRelation (relation := ToClight.StringRegistryExtension) clightContext
      (RuntimeHeaderClight.objectPointerType clightContext)
      registration.finalState fresh.identifier fresh.finalState fresh.lower
  exact
    extension.entries
      (value, registration.identifier)
      registration.finalEntryMember

end StringLiteralLowering

end CertiLean.EmitC.Simulation
