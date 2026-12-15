/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Call.RefCount

/-!
# Lowering of field setters

The exact lowered calls of the scalar setters, `lean_ctor_set_tag` and
`lean_ctor_set_usize`.
-/

/-!
## Generated constructor-tag calls

This module isolates the deterministic part of the LCNF
constructor-tag instruction:

* the exact `lean_ctor_set_tag` prototype from the pinned runtime header;
* lowering of its global function designator;
* lowering of the captured object and emitted natural literal arguments;
* exact reconstructed-header membership.

Argument execution and the runtime state transition are kept in separate
modules.
-/

namespace CertiLean.EmitC.SetTag

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Surface-C parameter types used by the emitter. -/
def surfaceParameters : List Surface.CType :=
  Direct.setTagParameterTypes

/-- Checked Clight parameter types from pinned `lean/lean.h`. -/
def clightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [RuntimeHeaderClight.objectPointerType context,
    RuntimeHeaderClight.uint8Type]

/-- Checked function type of `lean_ctor_set_tag`. -/
def functionType
    (context : ToClight.Context) : Clight.CType :=
  .function (clightParameters context) .void
    Clight.defaultCallingConvention

/-- Generated function designator after checked lowering. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.identifier (functionType context)

/-- Checked translation of the pinned `uint8_t` formal type. -/
theorem ofType_uint8
    (context : ToClight.Context) :
    ToClight.ofType context .uint8 =
      .ok RuntimeHeaderClight.uint8Type := by
  simp [ToClight.ofType,
    RuntimeHeaderClight.uint8Type, Pure.pure, Except.pure]

/-- Checked translation of the complete pinned runtime prototype. -/
theorem ofType_function
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .void surfaceParameters) =
      .ok (functionType context) := by
  simp [surfaceParameters, Direct.setTagParameterTypes,
    functionType, clightParameters, ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer, ofType_uint8,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/--
The generated runtime function expression lowers to the exact header atom and
does not change translator state.
-/
theorem lowerFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        SetTagHeaderClight.name .void surfaceParameters)).run state =
      .ok
        ({ setup := []
           value := functionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, functionExpression,
    functionType, SetTagHeaderClight.spec, surfaceParameters,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      SetTagHeaderClight.name (.function .void surfaceParameters)
      header.identifier (functionType context)
      (by simpa [SetTagHeaderClight.spec] using header.identifier_eq)
      (ofType_function context))

/--
The complete checked lowering of one exact generated constructor-tag call.
Both argument expressions lower without setup statements or state changes.
-/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (tag : Nat) : Type where
  tagExpression : Surface.Expr
  clightArguments : List Clight.Expr
  tagEmission :
    Direct.natLiteral directContext tag = .ok tagExpression
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        SetTagHeaderClight.name .void surfaceParameters)).run loweringState =
      .ok
        ({ setup := []
           value := functionExpression header },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local read.sourceName read.sourceSurfaceType,
        tagExpression]).run loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr read.sourceBinding),
        emittedNatLiteralClightExpr clightContext tag]
  headerMember :
    (header.identifier,
      .function
        (RuntimeHeaderClight.externalFundef clightContext
          (SetTagHeaderClight.spec clightContext))) ∈
        runtimeHeader.definitions

/--
One emitted tag literal plus the captured local constructs the
complete deterministic lowering certificate.
-/
def loweringCertificate_of_emission
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (tag : Nat)
    (tagExpression : Surface.Expr)
    (tagEmission :
      Direct.natLiteral directContext tag = .ok tagExpression) :
    LoweringCertificate compatibility header read tag := by
  have literalLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      tag tagExpression loweringState tagEmission
  have argumentLowering :
      (ToClight.lowerExprList clightContext
        [.local read.sourceName read.sourceSurfaceType,
          tagExpression]).run loweringState =
        .ok
          (([],
            [ToClight.decayArray
                (ToClight.localExpr read.sourceBinding),
              emittedNatLiteralClightExpr clightContext tag]),
            loweringState) :=
    OwnershipIncrement.lower_two_expression_list clightContext loweringState
      (.local read.sourceName read.sourceSurfaceType) tagExpression
      (ToClight.decayArray
        (ToClight.localExpr read.sourceBinding))
      (emittedNatLiteralClightExpr clightContext tag)
      read.lowerExpression literalLowering
  exact {
    tagExpression
    clightArguments :=
      [ToClight.decayArray
          (ToClight.localExpr read.sourceBinding),
        emittedNatLiteralClightExpr clightContext tag]
    tagEmission
    lowerFunction := lowerFunction header loweringState
    lowerArguments := argumentLowering
    clightArguments_eq := rfl
    headerMember := header.member
  }

end CertiLean.EmitC.SetTag

/-!
## Generated machine-word field updates

This module isolates the deterministic part of the LCNF
machine-word field instruction:

* the exact `lean_ctor_set_usize` prototype from the pinned runtime header;
* lowering of its global function designator;
* left-to-right lowering of the captured object, emitted index literal, and
  captured machine-word value;
* exact reconstructed-header membership.

Argument execution and the runtime state transition are kept in separate
modules.
-/

namespace CertiLean.EmitC.USizeSet

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Surface-C parameter types used by the emitter. -/
def surfaceParameters : List Surface.CType :=
  Direct.usizeSetParameterTypes

/-- Checked Clight parameter types from pinned `lean/lean.h`. -/
def clightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [RuntimeHeaderClight.objectPointerType context,
    RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.sizeType context]

/-- Checked function type of `lean_ctor_set_usize`. -/
def functionType
    (context : ToClight.Context) : Clight.CType :=
  .function (clightParameters context) .void
    Clight.defaultCallingConvention

/-- Generated function designator after checked lowering. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      USizeSetHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.identifier (functionType context)

/-- CompCert external payload retained by the reconstructed header. -/
def external
    (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context USizeSetHeaderClight.name
    (ToClight.externalSignature (clightParameters context) .void
      Clight.defaultCallingConvention)

/-- Checked translation of the complete pinned runtime prototype. -/
theorem ofType_function
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .void surfaceParameters) =
      .ok (functionType context) := by
  simp [surfaceParameters, Direct.usizeSetParameterTypes,
    functionType, clightParameters, ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer, InitializationHeaderClight.ofType_size,
    RuntimeRefinement.leanObjTagResultType,
    RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type,
    ToClight.intType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/--
The generated runtime function expression lowers to the variable `identifier`
that the context assigns to `lean_ctor_set_usize`, at the checked function
type, and does not change translator state. The identifier is the external
declaration's (`USizeSetHeaderClight.HeaderBoundaryCertificate`) or the
internal body's.
-/
theorem lowerFunction
    {context : ToClight.Context}
    {identifier : Clight.Ident}
    (identifier_eq :
      context.identifier USizeSetHeaderClight.name = some identifier)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        USizeSetHeaderClight.name .void surfaceParameters)).run state =
      .ok
        ({ setup := []
           value := .variable identifier (functionType context) },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype,
    functionType, surfaceParameters,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      USizeSetHeaderClight.name (.function .void surfaceParameters)
      identifier (functionType context) identifier_eq
      (ofType_function context))

/-- The reconstructed header fundef is the exact named external payload. -/
theorem fundef_eq_external
    (context : ToClight.Context) :
    RuntimeHeaderClight.externalFundef context (USizeSetHeaderClight.spec context) =
      .external (external context) (clightParameters context) .void
        Clight.defaultCallingConvention := by
  rfl

/--
Lowering three expressions that individually need no setup statements
preserves their order, produces no setup, and leaves translator state
unchanged.
-/
theorem lower_three_expression_list
    (context : ToClight.Context)
    (state : ToClight.State)
    (first second third : Surface.Expr)
    (firstClight secondClight thirdClight : Clight.Expr)
    (firstLowering :
      (ToClight.lowerExpr context first).run state =
        .ok ({ setup := [], value := firstClight }, state))
    (secondLowering :
      (ToClight.lowerExpr context second).run state =
        .ok ({ setup := [], value := secondClight }, state))
    (thirdLowering :
      (ToClight.lowerExpr context third).run state =
        .ok ({ setup := [], value := thirdClight }, state)) :
    (ToClight.lowerExprList context [first, second, third]).run state =
      .ok (([], [firstClight, secondClight, thirdClight]), state) := by
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [firstLowering]
  simp only [Bind.bind, Except.bind]
  rw [secondLowering]
  simp only
  rw [thirdLowering]
  rfl

/--
The complete checked lowering of one exact generated machine-word update
whose setter is the variable `identifier`. All three argument expressions
lower without setup statements or state changes.
-/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (identifier : Clight.Ident)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId valueId : FVarId}
    {sourceObject sourceValue : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (valueRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory valueId sourceValue)
    (index : Nat) : Type where
  indexExpression : Surface.Expr
  clightArguments : List Clight.Expr
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        USizeSetHeaderClight.name .void surfaceParameters)).run loweringState =
      .ok
        ({ setup := []
           value := .variable identifier (functionType clightContext) },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.sourceName objectRead.sourceSurfaceType,
        indexExpression,
        .local valueRead.sourceName valueRead.sourceSurfaceType]).run
        loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.sourceBinding),
        emittedNatLiteralClightExpr clightContext index,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]

/--
The two captured locals and emitted index literal construct the
complete deterministic lowering certificate, for the identifier that the
context assigns to `lean_ctor_set_usize`.
-/
def loweringCertificate_of_emission
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {identifier : Clight.Ident}
    (identifier_eq :
      clightContext.identifier USizeSetHeaderClight.name = some identifier)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId valueId : FVarId}
    {sourceObject sourceValue : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (valueRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory valueId sourceValue)
    (index : Nat)
    (indexExpression : Surface.Expr)
    (indexEmission :
      Direct.natLiteral directContext index = .ok indexExpression) :
    LoweringCertificate compatibility identifier objectRead valueRead index := by
  have literalLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      index indexExpression loweringState indexEmission
  have argumentLowering :
      (ToClight.lowerExprList clightContext
        [.local objectRead.sourceName objectRead.sourceSurfaceType,
          indexExpression,
          .local valueRead.sourceName valueRead.sourceSurfaceType]).run
          loweringState =
        .ok
          (([],
            [ToClight.decayArray
                (ToClight.localExpr objectRead.sourceBinding),
              emittedNatLiteralClightExpr clightContext index,
              ToClight.decayArray
                (ToClight.localExpr valueRead.sourceBinding)]),
            loweringState) :=
    lower_three_expression_list clightContext loweringState
      (.local objectRead.sourceName objectRead.sourceSurfaceType)
      indexExpression
      (.local valueRead.sourceName valueRead.sourceSurfaceType)
      (ToClight.decayArray
        (ToClight.localExpr objectRead.sourceBinding))
      (emittedNatLiteralClightExpr clightContext index)
      (ToClight.decayArray
        (ToClight.localExpr valueRead.sourceBinding))
      objectRead.lowerExpression literalLowering valueRead.lowerExpression
  exact {
    indexExpression
    clightArguments :=
      [ToClight.decayArray
          (ToClight.localExpr objectRead.sourceBinding),
        emittedNatLiteralClightExpr clightContext index,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]
    indexEmission
    lowerFunction := lowerFunction identifier_eq loweringState
    lowerArguments := argumentLowering
    clightArguments_eq := rfl
  }

end CertiLean.EmitC.USizeSet

/-!
## Generated scalar field updates

This module isolates the deterministic part of the LCNF scalar
field instruction:

* the six exact scalar setter prototypes from the pinned runtime header;
* lowering of the selected global function designator;
* checked lowering of `sizeof(void*) * wordIndex + offset`;
* left-to-right lowering of the captured object, offset, and scalar value;
* exact reconstructed-header membership.

Argument execution and the runtime state transition are kept in separate
modules.
-/

namespace CertiLean.EmitC.ScalarSet

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Surface-C parameter types selected by one scalar field type. -/
def surfaceParameters
    (type : Correspondence.ScalarFieldType) : List Surface.CType :=
  ScalarSetHeaderClight.surfaceParameters type

/-- Checked Clight parameter types from pinned `lean/lean.h`. -/
def clightParameters
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) : List Clight.CType :=
  ScalarSetHeaderClight.clightParameters context type

/-- Checked function type of the selected scalar setter. -/
def functionType
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) : Clight.CType :=
  .function (clightParameters context type) .void
    Clight.defaultCallingConvention

/-- Generated function designator after checked lowering. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    {type : Correspondence.ScalarFieldType}
    (header :
      ScalarSetHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader type) : Clight.Expr :=
  .variable header.identifier (functionType context type)

/-- CompCert external payload retained by the reconstructed header. -/
def external
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context type.update
    (ToClight.externalSignature (clightParameters context type) .void
      Clight.defaultCallingConvention)

/-- Checked Clight type of generated `void*` size operands. -/
def voidPointerType : Clight.CType :=
  ToClight.pointerType .void

/--
Clight expression determined by successful offset emission.
-/
def clightOffsetExpression
    (context : ToClight.Context)
    (wordIndex offset : Nat) : Clight.Expr :=
  if wordIndex > 0 then
    let words :=
      Clight.Expr.binary .mul
        (.sizeOf voidPointerType (InitializationHeaderClight.sizeType context))
        (emittedNatLiteralClightExpr context wordIndex)
        (InitializationHeaderClight.sizeType context)
    if offset > 0 then
      .binary .add words
        (emittedNatLiteralClightExpr context offset)
        (InitializationHeaderClight.sizeType context)
    else
      words
  else
    emittedNatLiteralClightExpr context offset

/-- Checked translation of the generated `void*` operand of `sizeof`. -/
theorem ofType_voidPointer
    (context : ToClight.Context) :
    ToClight.ofType context .voidPointer =
      .ok voidPointerType := by
  simp [Surface.CType.voidPointer, voidPointerType,
    ToClight.ofType, ToClight.pointerType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Checked translation of the selected scalar value formal type. -/
theorem ofType_value
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    ToClight.ofType context
        (ScalarSetHeaderClight.surfaceValueType type) =
      .ok (ScalarSetHeaderClight.clightValueType type) := by
  cases type <;>
    simp [ScalarSetHeaderClight.surfaceValueType,
      ScalarSetHeaderClight.clightValueType,
      Correspondence.ScalarFieldType.supported,
      Correspondence.SupportedType.surface,
      RuntimeHeaderClight.float64Type,
      RuntimeHeaderClight.float32Type,
      RuntimeHeaderClight.uint8Type,
      RuntimeHeaderClight.uint16Type,
      RuntimeHeaderClight.uint32Type,
      RuntimeHeaderClight.uint64Type,
      InitializationHeaderClight.uint32Type,
      ToClight.ofType, ToClight.intType,
      Pure.pure, Except.pure]

/-- Checked translation of one complete pinned scalar setter prototype. -/
theorem ofType_function
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    ToClight.ofType context
        (.function .void (surfaceParameters type)) =
      .ok (functionType context type) := by
  simp [surfaceParameters, ScalarSetHeaderClight.surfaceParameters,
    functionType, clightParameters,
    ScalarSetHeaderClight.clightParameters,
    ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer, ofType_value,
    RuntimeRefinement.leanObjTagResultType,
    RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type,
    ToClight.intType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/--
The selected runtime function expression lowers to the variable `identifier`
that the context assigns to the setter's name, at the checked function type,
and does not change translator state. The identifier is the external
declaration's (`ScalarSetHeaderClight.HeaderBoundaryCertificate`) or the
internal body's.
-/
theorem lowerFunction
    {context : ToClight.Context}
    {type : Correspondence.ScalarFieldType}
    {identifier : Clight.Ident}
    (identifier_eq :
      context.identifier type.update = some identifier)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        type.update .void (surfaceParameters type))).run state =
      .ok
        ({ setup := []
           value := .variable identifier (functionType context type) },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype,
    functionType, surfaceParameters,
    ScalarSetHeaderClight.surfaceParameters,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      type.update
      (.function .void (surfaceParameters type))
      identifier (functionType context type)
      (by simpa using identifier_eq)
      (ofType_function context type))

/-- The reconstructed header fundef is the exact named external payload. -/
theorem fundef_eq_external
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    ScalarSetHeaderClight.fundef context type =
      .external (external context type) (clightParameters context type) .void
        Clight.defaultCallingConvention := by
  rfl

/-- Lowering `sizeof(void*)` is deterministic and state preserving. -/
theorem lowerSizeOfVoidPointer
    (context : ToClight.Context)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (.sizeOf .voidPointer .size)).run state =
      .ok
        ({ setup := []
           value := .sizeOf voidPointerType (InitializationHeaderClight.sizeType context) },
          state) := by
  simp [ToClight.lowerExpr, ofType_voidPointer,
    InitializationHeaderClight.ofType_size, Bind.bind, Pure.pure, StateT.bind,
    StateT.lift, StateT.pure, StateT.run, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift,
    Except.bind, Except.pure]

/--
Lowering a binary expression whose operands need no setup preserves the
translator state and produces the exact Clight operator.
-/
theorem lowerBinary
    (context : ToClight.Context)
    (state : ToClight.State)
    (surfaceOperation : Surface.BinaryOperation)
    (operation : Clight.BinaryOperation)
    (left right : Surface.Expr)
    (leftClight rightClight : Clight.Expr)
    (surfaceType : Surface.CType)
    (type : Clight.CType)
    (operationLowering :
      ToClight.ofBinaryOperation surfaceOperation = some operation)
    (leftLowering :
      (ToClight.lowerExpr context left).run state =
        .ok ({ setup := [], value := leftClight }, state))
    (rightLowering :
      (ToClight.lowerExpr context right).run state =
        .ok ({ setup := [], value := rightClight }, state))
    (typeLowering :
      ToClight.ofType context surfaceType = .ok type) :
    (ToClight.lowerExpr context
      (.binary surfaceOperation left right surfaceType)).run state =
      .ok
        ({ setup := []
           value := .binary operation leftClight rightClight type },
          state) := by
  simp only [ToClight.lowerExpr, operationLowering, StateT.run_bind]
  rw [leftLowering]
  simp only [Bind.bind, Except.bind]
  rw [rightLowering]
  simp [typeLowering, StateT.lift, StateT.pure,
    StateT.run, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/--
The compact printer form has the same checked Clight lowering as the ordinary
binary form.
-/
theorem lowerBinaryCompact
    (context : ToClight.Context)
    (state : ToClight.State)
    (surfaceOperation : Surface.BinaryOperation)
    (operation : Clight.BinaryOperation)
    (left right : Surface.Expr)
    (leftClight rightClight : Clight.Expr)
    (surfaceType : Surface.CType)
    (type : Clight.CType)
    (operationLowering :
      ToClight.ofBinaryOperation surfaceOperation = some operation)
    (leftLowering :
      (ToClight.lowerExpr context left).run state =
        .ok ({ setup := [], value := leftClight }, state))
    (rightLowering :
      (ToClight.lowerExpr context right).run state =
        .ok ({ setup := [], value := rightClight }, state))
    (typeLowering :
      ToClight.ofType context surfaceType = .ok type) :
    (ToClight.lowerExpr context
      (.binaryCompact surfaceOperation left right surfaceType)).run state =
      .ok
        ({ setup := []
           value := .binary operation leftClight rightClight type },
          state) := by
  simpa only [ToClight.lowerExpr] using
    lowerBinary context state surfaceOperation operation left right
      leftClight rightClight surfaceType type operationLowering
      leftLowering rightLowering typeLowering

/--
Successful offset emission fixes its exact checked Clight
arithmetic expression.
-/
theorem lowerOffsetExpression
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (wordIndex offset : Nat)
    (expression : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.offsetExpression directContext wordIndex offset =
        .ok expression) :
    (ToClight.lowerExpr clightContext expression).run state =
      .ok
        ({ setup := []
           value :=
             clightOffsetExpression clightContext wordIndex offset },
          state) := by
  by_cases hword : wordIndex > 0
  · cases wordEmission :
      Direct.natLiteral directContext wordIndex with
    | error error =>
        simp only [Direct.offsetExpression, hword] at emission
        rw [wordEmission] at emission
        change Except.error error = Except.ok expression at emission
        cases emission
    | ok wordExpression =>
        have wordLowering :=
          lowerEmittedNatLiteral directContext clightContext compatibility
            wordIndex wordExpression state wordEmission
        have wordsLowering :=
          lowerBinaryCompact clightContext state
            .multiply .mul
            (.sizeOf .voidPointer .size) wordExpression
            (.sizeOf voidPointerType (InitializationHeaderClight.sizeType clightContext))
            (emittedNatLiteralClightExpr clightContext wordIndex)
            .size (InitializationHeaderClight.sizeType clightContext)
            rfl
            (lowerSizeOfVoidPointer clightContext state)
            wordLowering
            (InitializationHeaderClight.ofType_size clightContext)
        by_cases hoffset : offset > 0
        · cases offsetEmission :
            Direct.natLiteral directContext offset with
          | error error =>
              simp only [Direct.offsetExpression, hword, hoffset]
                at emission
              rw [wordEmission, offsetEmission] at emission
              change Except.error error = Except.ok expression at emission
              cases emission
          | ok offsetExpression =>
              have offsetLowering :=
                lowerEmittedNatLiteral directContext clightContext
                  compatibility offset offsetExpression state offsetEmission
              simp only [Direct.offsetExpression, hword, hoffset,
                wordEmission, offsetEmission] at emission
              injection emission with expression_eq
              subst expression
              simpa [clightOffsetExpression, hword, hoffset] using
                (lowerBinary clightContext state
                  .add .add
                  (.binaryCompact .multiply
                    (.sizeOf .voidPointer .size)
                    wordExpression .size)
                  offsetExpression
                  (.binary .mul
                    (.sizeOf voidPointerType (InitializationHeaderClight.sizeType clightContext))
                    (emittedNatLiteralClightExpr
                      clightContext wordIndex)
                    (InitializationHeaderClight.sizeType clightContext))
                  (emittedNatLiteralClightExpr clightContext offset)
                  .size (InitializationHeaderClight.sizeType clightContext)
                  rfl wordsLowering offsetLowering
                  (InitializationHeaderClight.ofType_size clightContext))
        · simp only [Direct.offsetExpression, hword, hoffset,
            wordEmission] at emission
          injection emission with expression_eq
          subst expression
          simpa [clightOffsetExpression, hword, hoffset] using
            wordsLowering
  · have literalEmission :
      Direct.natLiteral directContext offset = .ok expression := by
      simpa [Direct.offsetExpression, hword] using emission
    simpa [clightOffsetExpression, hword] using
      (lowerEmittedNatLiteral directContext clightContext compatibility
        offset expression state literalEmission)

/--
The complete checked lowering of one exact generated scalar field update of
`type` whose setter is the variable `identifier`. All three argument
expressions lower without setup statements or state changes.
-/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (type : Correspondence.ScalarFieldType)
    (identifier : Clight.Ident)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId valueId : FVarId}
    {sourceObject sourceValue : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (valueRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory valueId sourceValue)
    (wordIndex offset : Nat) : Type where
  offsetExpression : Surface.Expr
  clightArguments : List Clight.Expr
  offsetEmission :
    Direct.offsetExpression directContext wordIndex offset =
      .ok offsetExpression
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        type.update .void (surfaceParameters type))).run
        loweringState =
      .ok
        ({ setup := []
           value := .variable identifier (functionType clightContext type) },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.sourceName objectRead.sourceSurfaceType,
        offsetExpression,
        .local valueRead.sourceName valueRead.sourceSurfaceType]).run
        loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.sourceBinding),
        clightOffsetExpression clightContext wordIndex offset,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]

/--
The two captured locals and emitted offset construct the complete
deterministic lowering certificate, for the identifier that the context
assigns to the setter's name.
-/
def loweringCertificate_of_emission
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {type : Correspondence.ScalarFieldType}
    {identifier : Clight.Ident}
    (identifier_eq :
      clightContext.identifier type.update = some identifier)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId valueId : FVarId}
    {sourceObject sourceValue : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (valueRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory valueId sourceValue)
    (wordIndex offset : Nat)
    (offsetExpression : Surface.Expr)
    (offsetEmission :
      Direct.offsetExpression directContext wordIndex offset =
        .ok offsetExpression) :
    LoweringCertificate compatibility type identifier objectRead valueRead
      wordIndex offset := by
  have offsetLowering :=
    lowerOffsetExpression directContext clightContext compatibility
      wordIndex offset offsetExpression loweringState offsetEmission
  have argumentLowering :
      (ToClight.lowerExprList clightContext
        [.local objectRead.sourceName objectRead.sourceSurfaceType,
          offsetExpression,
          .local valueRead.sourceName valueRead.sourceSurfaceType]).run
          loweringState =
        .ok
          (([],
            [ToClight.decayArray
                (ToClight.localExpr objectRead.sourceBinding),
              clightOffsetExpression clightContext wordIndex offset,
              ToClight.decayArray
                (ToClight.localExpr valueRead.sourceBinding)]),
            loweringState) :=
    USizeSet.lower_three_expression_list clightContext loweringState
      (.local objectRead.sourceName objectRead.sourceSurfaceType)
      offsetExpression
      (.local valueRead.sourceName valueRead.sourceSurfaceType)
      (ToClight.decayArray
        (ToClight.localExpr objectRead.sourceBinding))
      (clightOffsetExpression clightContext wordIndex offset)
      (ToClight.decayArray
        (ToClight.localExpr valueRead.sourceBinding))
      objectRead.lowerExpression offsetLowering valueRead.lowerExpression
  exact {
    offsetExpression
    clightArguments :=
      [ToClight.decayArray
          (ToClight.localExpr objectRead.sourceBinding),
        clightOffsetExpression clightContext wordIndex offset,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]
    offsetEmission
    lowerFunction := lowerFunction identifier_eq loweringState
    lowerArguments := argumentLowering
    clightArguments_eq := rfl
  }

end CertiLean.EmitC.ScalarSet
