/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Call.Box

/-!
# Lowering of literal calls

The checked lowering of the runtime calls that build literals, after `SimplLocals`
and at Clight1.
-/

@[expose] public section

/-!
## Checked lowering of generated literal runtime calls

This module fixes the three function designators and argument lists emitted
for natural and string literals:

* `lean_unsigned_to_nat(uint32_t)`;
* `lean_cstr_to_nat(char const *)`;
* `lean_mk_string_unchecked(char const *, size_t, size_t)`.

It contains compiler facts only. Runtime execution and source-state
refinement are layered on these certificates by the let proof.
-/

namespace CertiLean.EmitC.LiteralCallLowering

open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Checked Clight function type of `lean_cstr_to_nat`: `char` pointer to `lean_object *`. -/
def cstrFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function
    [RuntimeHeaderClight.charPointerType context]
    (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

/-- Checked Clight function type of `lean_mk_string_unchecked`: `char` pointer and two `size_t` to `lean_object *`. -/
def stringFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function
    [RuntimeHeaderClight.charPointerType context,
      InitializationHeaderClight.sizeType context,
      InitializationHeaderClight.sizeType context]
    (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

/-- Generated `lean_cstr_to_nat` designator: the literal-header identifier at type `cstrFunctionType context`. -/
def cstrFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate context runtimeHeader) :
    Clight.Expr :=
  .variable header.cstrToNat.identifier
    (cstrFunctionType context)

/-- Generated `lean_mk_string_unchecked` designator: the literal-header identifier at type
`stringFunctionType context`. -/
def stringFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate context runtimeHeader) :
    Clight.Expr :=
  .variable header.mkStringUnchecked.identifier
    (stringFunctionType context)

/-- Under `NatLiteralTargetCompatibility`, the Surface-C pointer to the emitter target's `char` type translates to
`RuntimeHeaderClight.charPointerType`. -/
theorem ofType_charPointer
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext) :
    ToClight.ofType clightContext
        (.pointer (.char directContext.target.charSignedness)) =
      .ok (RuntimeHeaderClight.charPointerType clightContext) := by
  rw [compatibility.target_eq]
  simp [RuntimeHeaderClight.charPointerType,
    RuntimeHeaderClight.charType, ToClight.pointerType,
    ToClight.charType, ToClight.ofType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- `ToClight.ofType` translates the Surface-C prototype `lean_object * (Direct.unsignedToNatParameterTypes)` of
`lean_unsigned_to_nat` to `LiteralInlineClight.unsignedToNatFunctionType context`. -/
theorem ofType_unsignedFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .leanObjectPointer Direct.unsignedToNatParameterTypes) =
      .ok (LiteralInlineClight.unsignedToNatFunctionType context) := by
  simp [Direct.unsignedToNatParameterTypes,
    LiteralInlineClight.unsignedToNatFunctionType,
    LiteralInlineClight.uint32Type,
    LiteralInlineClight.objectPointerType,
    RuntimeRefinement.leanObjTagResultType,
    RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.uint32Type,
    InitializationHeaderClight.objectPointerType,
    ToClight.ofType, ToClight.ofTypes, ToClight.intType,
    RuntimeHeaderClight.ofType_leanObjectPointer,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Under `NatLiteralTargetCompatibility`, `ToClight.ofType` translates the Surface-C prototype of `lean_cstr_to_nat` to
`cstrFunctionType clightContext`. -/
theorem ofType_cstrFunction
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext) :
    ToClight.ofType clightContext
        (.function .leanObjectPointer
          (Direct.cstrToNatParameterTypes directContext)) =
      .ok (cstrFunctionType clightContext) := by
  simp [Direct.cstrToNatParameterTypes,
    cstrFunctionType, ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer,
    ofType_charPointer directContext clightContext compatibility,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Under `NatLiteralTargetCompatibility`, `ToClight.ofType` translates the Surface-C prototype of
`lean_mk_string_unchecked` to `stringFunctionType clightContext`. -/
theorem ofType_stringFunction
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext) :
    ToClight.ofType clightContext
        (.function .leanObjectPointer
          (Direct.mkStringUncheckedParameterTypes directContext)) =
      .ok (stringFunctionType clightContext) := by
  simp [Direct.mkStringUncheckedParameterTypes,
    stringFunctionType, ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer, InitializationHeaderClight.ofType_size,
    ofType_charPointer directContext clightContext compatibility,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The generated `lean_cstr_to_nat` designator lowers, without setup and without changing translator state, to
`cstrFunctionExpression header`. -/
theorem lowerCstrFunction
    {runtimeHeader : Program.HeaderBoundary}
    (directContext : Direct.Context)
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        clightContext runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        LiteralHeaderClight.cstrToNatName .leanObjectPointer
        (Direct.cstrToNatParameterTypes directContext))).run state =
      .ok
        ({ setup := []
           value := cstrFunctionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype,
    cstrFunctionExpression, cstrFunctionType,
    Direct.cstrToNatParameterTypes, LiteralHeaderClight.cstrToNatSpec,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression clightContext state
      LiteralHeaderClight.cstrToNatName
      (.function .leanObjectPointer
        (Direct.cstrToNatParameterTypes directContext))
      header.cstrToNat.identifier
      (cstrFunctionType clightContext)
      (by
        simpa [LiteralHeaderClight.cstrToNatSpec] using
          header.cstrToNat.identifier_eq)
      (ofType_cstrFunction
        directContext clightContext compatibility))

/-- The generated `lean_mk_string_unchecked` designator lowers, without setup and without changing translator state, to
`stringFunctionExpression header`. -/
theorem lowerStringFunction
    {runtimeHeader : Program.HeaderBoundary}
    (directContext : Direct.Context)
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        clightContext runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        LiteralHeaderClight.mkStringUncheckedName .leanObjectPointer
        (Direct.mkStringUncheckedParameterTypes directContext))).run state =
      .ok
        ({ setup := []
           value := stringFunctionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype,
    stringFunctionExpression, stringFunctionType,
    Direct.mkStringUncheckedParameterTypes,
    LiteralHeaderClight.mkStringUncheckedSpec,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression clightContext state
      LiteralHeaderClight.mkStringUncheckedName
      (.function .leanObjectPointer
        (Direct.mkStringUncheckedParameterTypes directContext))
      header.mkStringUnchecked.identifier
      (stringFunctionType clightContext)
      (by
        simpa [LiteralHeaderClight.mkStringUncheckedSpec] using
          header.mkStringUnchecked.identifier_eq)
      (ofType_stringFunction
        directContext clightContext compatibility))

/-- Under `NatLiteralTargetCompatibility`, if `value` is emitted as the unsigned literal `surfaceLiteral`, the argument
list `[surfaceLiteral]` lowers without setup to the emitted Clight integer literal, leaving the state unchanged. -/
theorem lowerUnsignedArguments
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (value : Nat)
    (surfaceLiteral : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.integerLiteral directContext value .unsigned =
        .ok surfaceLiteral) :
    (ToClight.lowerExprList clightContext [surfaceLiteral]).run state =
      .ok
        (([],
          [LiteralLowering.emittedIntegerLiteralClightExpr
            clightContext value .unsigned]),
          state) := by
  have literalLowering :=
    LiteralLowering.lowerEmittedIntegerLiteral
      directContext clightContext compatibility value .unsigned
      surfaceLiteral state emission
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [literalLowering]
  rfl

/-- Under `NatLiteralTargetCompatibility` and given a string registration for `value`, the argument list
`[string value]` lowers without setup to the registered string expression, ending in the registration's final state. -/
theorem lowerCstrArguments
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {initialState : ToClight.State}
    {value : String}
    (registration :
      LiteralStringLowering.Registration
        clightContext initialState value) :
    (ToClight.lowerExprList clightContext
      [.string value directContext.target.charSignedness]).run
        initialState =
      .ok
        (([],
          [LiteralStringLowering.clightExpr
            clightContext value registration.identifier]),
          registration.finalState) := by
  have stringLowering :
      (ToClight.lowerExpr clightContext
        (.string value directContext.target.charSignedness)).run
          initialState =
        .ok
          ({ setup := []
             value :=
               LiteralStringLowering.clightExpr
                 clightContext value registration.identifier },
            registration.finalState) := by
    rw [compatibility.target_eq]
    exact registration.lowerExpression
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [stringLowering]
  rfl

/-- Under `NatLiteralTargetCompatibility`, given a string registration for `value` and the emitted literals of its UTF-8
byte size and length, the list of these three arguments lowers without setup to the registered string expression and the
two Clight natural-number literals, ending in the registration's final state. -/
theorem lowerStringArguments
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {initialState : ToClight.State}
    {value : String}
    (registration :
      LiteralStringLowering.Registration
        clightContext initialState value)
    (byteExpression lengthExpression : Surface.Expr)
    (byteEmission :
      Direct.natLiteral directContext value.utf8ByteSize =
        .ok byteExpression)
    (lengthEmission :
      Direct.natLiteral directContext value.length =
        .ok lengthExpression) :
    (ToClight.lowerExprList clightContext
      [.string value directContext.target.charSignedness,
        byteExpression, lengthExpression]).run initialState =
      .ok
        (([],
          [LiteralStringLowering.clightExpr
              clightContext value registration.identifier,
            emittedNatLiteralClightExpr
              clightContext value.utf8ByteSize,
            emittedNatLiteralClightExpr
              clightContext value.length]),
          registration.finalState) := by
  have stringLowering :
      (ToClight.lowerExpr clightContext
        (.string value directContext.target.charSignedness)).run
          initialState =
        .ok
          ({ setup := []
             value :=
               LiteralStringLowering.clightExpr
                 clightContext value registration.identifier },
            registration.finalState) := by
    rw [compatibility.target_eq]
    exact registration.lowerExpression
  have byteLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      value.utf8ByteSize byteExpression registration.finalState
      byteEmission
  have lengthLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      value.length lengthExpression registration.finalState
      lengthEmission
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [stringLowering]
  simp only [Bind.bind, Except.bind]
  rw [byteLowering]
  simp only
  rw [lengthLowering]
  rfl

end CertiLean.EmitC.LiteralCallLowering

/-!
## Source-stage lowering of generated literal runtime calls

The generated call to `lean_unsigned_to_nat` is unchanged before
`SimplLocals`, but its complete-program target is the restored Clight1
function with a memory-bound parameter. This module fixes the exact
source-stage function designator while reusing the common argument lowering.
-/

namespace CertiLean.EmitC.Clight1.LiteralCallLowering

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- Generated `lean_unsigned_to_nat` designator at Clight1. -/
def unsignedFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      LiteralRuntimeHeader.BoundaryCertificate context runtimeHeader) :
    Clight.Expr :=
  .variable header.literalIds.unsignedToNat
    (LiteralInlineClight.unsignedToNatFunctionType context)

/--
The emitted unsigned-natural function expression lowers to the source-stage
header atom.
-/
theorem lowerUnsignedFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      LiteralRuntimeHeader.BoundaryCertificate context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        LiteralInlineClight.unsignedToNatName .leanObjectPointer
        Direct.unsignedToNatParameterTypes)).run state =
      .ok
        ({ setup := []
           value := unsignedFunctionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype,
    unsignedFunctionExpression, LiteralInlineClight.unsignedToNatFunctionType,
    Direct.unsignedToNatParameterTypes,
    LiteralInlineClight.unsignedToNatFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      LiteralInlineClight.unsignedToNatName
      (.function .leanObjectPointer Direct.unsignedToNatParameterTypes)
      header.literalIds.unsignedToNat
      (LiteralInlineClight.unsignedToNatFunctionType context)
      header.inline.literalIdentifiers.unsignedToNatIdentifier_eq
      (_root_.CertiLean.EmitC.LiteralCallLowering.ofType_unsignedFunction
        context))

end CertiLean.EmitC.Clight1.LiteralCallLowering
