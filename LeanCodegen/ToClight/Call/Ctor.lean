/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Call.Box
import LeanCodegen.ToClight.Call.Field

/-!
# Lowering of constructor calls

The exact lowered calls of constructor allocation and object-field updates,
including the source-stage lowering of erased field updates.
-/

/-!
## Generated object-field updates

This module isolates the deterministic lowering of the LCNF
object-field instruction.

There are two exact generated forms:

* a captured-variable argument lowers directly to one `lean_ctor_set` call;
* an erased argument lowers `lean_box(0)` into a fresh Clight temporary before
  passing that temporary to `lean_ctor_set`.

The certificates below retain the exact runtime-header atoms, prototypes,
temporary-allocation state, argument order, and generated statement shape.
Target execution and runtime-state refinement are kept in later modules.
-/

namespace LeanCodegen.EmitC.ObjectSet

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/-- Surface-C parameter types used by the generated setter call. -/
def setterSurfaceParameters : List Surface.CType :=
  Direct.objectSetParameterTypes

/-- Checked Clight parameter types of `lean_ctor_set`. -/
def setterClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  RuntimeHeaderClight.objectSetParameters context

/-- Checked function type of `lean_ctor_set`. -/
def setterFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function (setterClightParameters context) .void
    Clight.defaultCallingConvention

/-- Generated setter designator after checked lowering. -/
def setterFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.setterIdentifier (setterFunctionType context)

/-- Surface-C parameter types used by `lean_box`. -/
def boxSurfaceParameters : List Surface.CType :=
  Box.surfaceParameters

/-- Checked Clight parameter types of `lean_box`. -/
def boxClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  Box.clightParameters context

/-- Generated boxing designator after checked lowering. -/
def boxFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  Box.functionExpression header.toBoxHeader

/-- External payload retained for `lean_ctor_set`. -/
def setterExternal
    (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context ObjectSetHeaderClight.setterName
    (ToClight.externalSignature (setterClightParameters context) .void
      Clight.defaultCallingConvention)

/-- Checked translation of the complete setter prototype. -/
theorem ofType_setterFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .void setterSurfaceParameters) =
      .ok (setterFunctionType context) := by
  simp [setterSurfaceParameters, Direct.objectSetParameterTypes,
    setterFunctionType, setterClightParameters, InitializationHeaderClight.objectSetParameters,
    ToClight.ofType,
    ToClight.ofTypes, RuntimeHeaderClight.ofType_leanObjectPointer,
    RuntimeRefinement.leanObjTagResultType,
    RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type,
    ToClight.intType, ToClight.ofSignedness,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Checked translation of the complete boxing prototype. -/
theorem ofType_boxFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .leanObjectPointer boxSurfaceParameters) =
      .ok (ObjectSetHeaderClight.boxFunctionType context) := by
  simpa [boxSurfaceParameters, ObjectSetHeaderClight.boxFunctionType] using
    Box.ofType_function context

/-- The generated setter designator lowers to its exact runtime-header atom. -/
theorem lowerSetterFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.setterName .void
        setterSurfaceParameters)).run state =
      .ok
        ({ setup := []
           value := setterFunctionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, setterFunctionExpression,
    setterFunctionType, ObjectSetHeaderClight.setterName,
    setterSurfaceParameters, ToClight.decayArray,
    Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      ObjectSetHeaderClight.setterName
      (.function .void setterSurfaceParameters)
      header.setterIdentifier (setterFunctionType context)
      header.setterIdentifier_eq
      (ofType_setterFunction context))

/-- The generated boxing designator lowers to its exact runtime-header atom. -/
theorem lowerBoxFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.boxName .leanObjectPointer
        boxSurfaceParameters)).run state =
      .ok
        ({ setup := []
           value := boxFunctionExpression header },
          state) := by
  simpa [boxSurfaceParameters, boxFunctionExpression,
    ObjectSetHeaderClight.boxName] using
    Box.lowerFunction header.toBoxHeader state

/--
Lower three expressions when only the last contributes setup statements.
The setup remains before the completed argument list, in source order.
-/
theorem lower_three_expression_list_last_setup
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (first second third : Surface.Expr)
    (firstClight secondClight thirdClight : Clight.Expr)
    (thirdSetup : List Clight.Statement)
    (firstLowering :
      (ToClight.lowerExpr context first).run initialState =
        .ok ({ setup := [], value := firstClight }, initialState))
    (secondLowering :
      (ToClight.lowerExpr context second).run initialState =
        .ok ({ setup := [], value := secondClight }, initialState))
    (thirdLowering :
      (ToClight.lowerExpr context third).run initialState =
        .ok
          ({ setup := thirdSetup, value := thirdClight },
            finalState)) :
    (ToClight.lowerExprList context [first, second, third]).run
        initialState =
      .ok
        ((thirdSetup,
          [firstClight, secondClight, thirdClight]),
          finalState) := by
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [firstLowering]
  simp only [Bind.bind, Except.bind]
  rw [secondLowering]
  simp only
  rw [thirdLowering]
  simp only [Pure.pure]
  unfold StateT.pure StateT.run
  simp only [Pure.pure, Except.pure]
  simp only [List.nil_append, List.append_nil]

/--
Deterministic lowering of an object-field update whose value is a
captured source variable.
-/
structure FVarLoweringCertificate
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
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {valueId : FVarId}
    {sourceValue : rt.Value}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (valueRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory valueId sourceValue)
    (index : Nat) : Type where
  indexExpression : Surface.Expr
  clightArguments : List Clight.Expr
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  argumentEmission :
    Direct.emitArg directContext (.fvar valueId : Arg .impure) =
      .ok
        (.local valueRead.sourceName valueRead.sourceSurfaceType)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        .local valueRead.sourceName valueRead.sourceSurfaceType]).run
        loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]
  lowerStatement :
    (ToClight.lowerStatement clightContext
      (.expression
        (Direct.runtimeCallWithPrototype
          ObjectSetHeaderClight.setterName .void
          setterSurfaceParameters
          [.local objectRead.name objectRead.surfaceType,
            indexExpression,
            .local valueRead.sourceName
              valueRead.sourceSurfaceType]))).run loweringState =
      .ok
        (.sequence .skip
          (.call none (setterFunctionExpression header)
            clightArguments),
          loweringState)
  setterMember :
    (header.setterIdentifier,
      .function
        (ObjectSetHeaderClight.setterFundef clightContext)) ∈
      runtimeHeader.definitions

/--
Deterministic lowering of an object-field update whose erased value is
materialized by the internal `lean_box` helper.
-/
structure ErasedLoweringCertificate
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (index : Nat)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  zeroExpression : Surface.Expr
  indexExpression : Surface.Expr
  zeroEmission :
    Direct.natLiteral directContext 0 = .ok zeroExpression
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  argumentEmission :
    Direct.emitArg directContext (.erased : Arg .impure) =
      .ok (Direct.boxCall zeroExpression)
  lowerBoxCall :
    (ToClight.lowerExpr clightContext
      (Direct.boxCall zeroExpression)).run loweringState =
      .ok
        ({ setup :=
            [.call (some fresh.identifier)
              (boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0]]
           value :=
            .tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType clightContext) },
          fresh.finalState)
  setterArguments : List Clight.Expr
  lowerSetterArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        Direct.boxCall zeroExpression]).run loweringState =
      .ok
        (([.call (some fresh.identifier)
            (boxFunctionExpression header)
            [emittedNatLiteralClightExpr clightContext 0]],
          setterArguments),
          fresh.finalState)
  setterArguments_eq :
    setterArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        .tempVariable fresh.identifier
          (RuntimeHeaderClight.objectPointerType clightContext)]
  lowerStatement :
    (ToClight.lowerStatement clightContext
      (.expression
        (Direct.runtimeCallWithPrototype
          ObjectSetHeaderClight.setterName .void
          setterSurfaceParameters
          [.local objectRead.name objectRead.surfaceType,
            indexExpression,
            Direct.boxCall zeroExpression]))).run loweringState =
      .ok
        (Clight.Statement.makeSeq
          [.call (some fresh.identifier)
              (boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0],
            .call none (setterFunctionExpression header)
              setterArguments],
          fresh.finalState)
  boxMember :
    (header.boxIdentifier,
      .function
        (.internal
          (ObjectSetHeaderClight.boxFunction
            clightContext header.ids))) ∈
      runtimeHeader.definitions
  setterMember :
    (header.setterIdentifier,
      .function
        (ObjectSetHeaderClight.setterFundef clightContext)) ∈
      runtimeHeader.definitions

/-- Construct the exact erased-value object-set lowering certificate. -/
def erasedLoweringCertificate_of_emission
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      ObjectSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (index : Nat)
    (zeroExpression indexExpression : Surface.Expr)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok zeroExpression)
    (indexEmission :
      Direct.natLiteral directContext index = .ok indexExpression)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    ErasedLoweringCertificate compatibility header objectRead index
      fresh := by
  have zeroLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      0 zeroExpression loweringState zeroEmission
  have indexLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      index indexExpression loweringState indexEmission
  have zeroArgumentsLowering :
      (ToClight.lowerExprList clightContext [zeroExpression]).run
          loweringState =
        .ok
          (([], [emittedNatLiteralClightExpr clightContext 0]),
            loweringState) :=
    ScalarBoxing.lowerExprList_singleton clightContext loweringState
      zeroExpression
      (emittedNatLiteralClightExpr clightContext 0) zeroLowering
  have boxCallLowering :
      (ToClight.lowerExpr clightContext
        (Direct.boxCall zeroExpression)).run loweringState =
        .ok
          ({ setup :=
              [.call (some fresh.identifier)
                (boxFunctionExpression header)
                [emittedNatLiteralClightExpr clightContext 0]]
             value :=
              .tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType clightContext) },
            fresh.finalState) := by
    simpa [Direct.boxCall, Direct.runtimeCallWithPrototype,
      ObjectSetHeaderClight.boxName, BoxHeaderClight.boxName,
      boxSurfaceParameters, Box.surfaceParameters] using
      (ToClight.lower_call_no_setup clightContext
        loweringState loweringState loweringState fresh.finalState
        (Direct.runtimeFunctionWithPrototype
          ObjectSetHeaderClight.boxName .leanObjectPointer
          boxSurfaceParameters)
        [zeroExpression] .leanObjectPointer
        (boxFunctionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]
        (RuntimeHeaderClight.objectPointerType clightContext)
        fresh.identifier
        (by simp [Surface.CType.leanObjectPointer])
        (lowerBoxFunction header loweringState)
        zeroArgumentsLowering
        (RuntimeHeaderClight.ofType_leanObjectPointer clightContext)
        fresh.lower)
  have setterArgumentsLowering :
      (ToClight.lowerExprList clightContext
        [.local objectRead.name objectRead.surfaceType,
          indexExpression,
          Direct.boxCall zeroExpression]).run loweringState =
        .ok
          (([.call (some fresh.identifier)
              (boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0]],
            [ToClight.decayArray
                (ToClight.localExpr objectRead.binding),
              emittedNatLiteralClightExpr clightContext index,
              .tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType clightContext)]),
            fresh.finalState) :=
    lower_three_expression_list_last_setup clightContext
      loweringState fresh.finalState
      (.local objectRead.name objectRead.surfaceType)
      indexExpression (Direct.boxCall zeroExpression)
      (ToClight.decayArray
        (ToClight.localExpr objectRead.binding))
      (emittedNatLiteralClightExpr clightContext index)
      (.tempVariable fresh.identifier
        (RuntimeHeaderClight.objectPointerType clightContext))
      [.call (some fresh.identifier)
        (boxFunctionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]]
      objectRead.lowerExpression indexLowering boxCallLowering
  have statementLowering :=
    SemanticBridge.lower_void_call_with_argument_setup
      clightContext loweringState loweringState fresh.finalState
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.setterName .void setterSurfaceParameters)
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        Direct.boxCall zeroExpression]
      (setterFunctionExpression header)
      [.call (some fresh.identifier)
        (boxFunctionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]]
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        .tempVariable fresh.identifier
          (RuntimeHeaderClight.objectPointerType clightContext)]
      (lowerSetterFunction header loweringState)
      setterArgumentsLowering
  exact {
    zeroExpression
    indexExpression
    zeroEmission
    indexEmission
    argumentEmission :=
      SemanticBridge.emitArg_erased zeroEmission
    lowerBoxCall := boxCallLowering
    setterArguments :=
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        .tempVariable fresh.identifier
          (RuntimeHeaderClight.objectPointerType clightContext)]
    lowerSetterArguments := setterArgumentsLowering
    setterArguments_eq := rfl
    lowerStatement := by
      simpa [Direct.runtimeCallWithPrototype] using statementLowering
    boxMember := header.boxMember
    setterMember := header.setterMember
  }

end LeanCodegen.EmitC.ObjectSet

/-!
## Source-stage lowering of erased object-field updates

The generated object-set statement is already in its final expression-lowered
shape at Clight1. Its internal `lean_box` target, however, is the source-stage
memory-local function rather than the post-`SimplLocals` fixture. This module
provides the matching header and lowering certificates without conflating
those two helper definitions.
-/

namespace LeanCodegen.EmitC.Clight1.ObjectSet

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/-- Object-set view of a source-stage runtime header. -/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  ids : InitializationHeaderClight.Identifiers
  initialization :
    RuntimeHeader.InitializationBoundaryCertificate context header ids

namespace HeaderBoundaryCertificate

/-- Forget the setter boundary and retain the exact source-stage box helper. -/
def toBoxHeader
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight1.BoxHeader.HeaderBoundaryCertificate context header where
  runtime := {
    ids := certificate.ids
    initialization := certificate.initialization
  }

/-- Identifier of the source-stage `lean_box` recorded by the certificate, `ids.box`. -/
def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.ids.box

/-- Identifier of `lean_ctor_set` recorded by the certificate, `ids.ctorSet`. -/
def setterIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.ids.ctorSet

/-- The lowering context resolves `ObjectSetHeaderClight.boxName` (`lean_box`) to `certificate.boxIdentifier`. -/
theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier ObjectSetHeaderClight.boxName =
      some certificate.boxIdentifier := by
  exact certificate.initialization.boxIdentifier_eq

/-- The lowering context resolves `ObjectSetHeaderClight.setterName` (`lean_ctor_set`) to
`certificate.setterIdentifier`. -/
theorem setterIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier ObjectSetHeaderClight.setterName =
      some certificate.setterIdentifier := by
  exact certificate.initialization.ctorSetIdentifier_eq

/-- The header defines `certificate.boxIdentifier` as the internal source-stage `lean_box` function
`InitializationHeader.boxFunction context certificate.ids`. -/
theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.boxIdentifier,
      .function
        (.internal
          (InitializationHeader.boxFunction context certificate.ids))) ∈
      header.definitions := by
  exact certificate.initialization.boxMember

/-- The header defines `certificate.setterIdentifier` as the external `lean_ctor_set` fundef
`InitializationHeaderClight.ctorSetFundef context`. -/
theorem setterMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.setterIdentifier,
      .function
        (InitializationHeaderClight.ctorSetFundef context)) ∈
      header.definitions := by
  exact certificate.initialization.ctorSetMember

end HeaderBoundaryCertificate

/-- Surface-C parameter types used by `lean_ctor_set`. -/
abbrev setterSurfaceParameters : List Surface.CType :=
  LeanCodegen.EmitC.ObjectSet.setterSurfaceParameters

/-- Checked Clight parameter types used by `lean_ctor_set`. -/
abbrev setterClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  LeanCodegen.EmitC.ObjectSet.setterClightParameters context

/-- Checked function type of `lean_ctor_set`. -/
abbrev setterFunctionType
    (context : ToClight.Context) : Clight.CType :=
  LeanCodegen.EmitC.ObjectSet.setterFunctionType context

/-- Generated setter designator at the source stage. -/
def setterFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header : HeaderBoundaryCertificate context runtimeHeader) :
    Clight.Expr :=
  .variable header.setterIdentifier (setterFunctionType context)

/-- Surface-C parameter types used by `lean_box`. -/
abbrev boxSurfaceParameters : List Surface.CType :=
  LeanCodegen.EmitC.ObjectSet.boxSurfaceParameters

/-- Checked Clight parameter types used by `lean_box`. -/
abbrev boxClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  LeanCodegen.EmitC.ObjectSet.boxClightParameters context

/-- Generated boxing designator at the source stage. -/
def boxFunctionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header : HeaderBoundaryCertificate context runtimeHeader) :
    Clight.Expr :=
  .variable header.boxIdentifier
    (ObjectSetHeaderClight.boxFunctionType context)

/-- External payload retained for `lean_ctor_set`. -/
abbrev setterExternal
    (context : ToClight.Context) : Clight.ExternalFunction :=
  LeanCodegen.EmitC.ObjectSet.setterExternal context

/-- The generated setter designator lowers to its source-stage header atom. -/
theorem lowerSetterFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header : HeaderBoundaryCertificate context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.setterName .void
        setterSurfaceParameters)).run state =
      .ok
        ({ setup := []
           value := setterFunctionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, setterFunctionExpression,
    LeanCodegen.EmitC.ObjectSet.setterFunctionType,
    ObjectSetHeaderClight.setterName,
    LeanCodegen.EmitC.ObjectSet.setterSurfaceParameters,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      ObjectSetHeaderClight.setterName
      (.function .void setterSurfaceParameters)
      header.setterIdentifier (setterFunctionType context)
      header.setterIdentifier_eq
      (LeanCodegen.EmitC.ObjectSet.ofType_setterFunction
        context))

/-- The generated boxing designator lowers to its source-stage header atom. -/
theorem lowerBoxFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header : HeaderBoundaryCertificate context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.boxName .leanObjectPointer
        boxSurfaceParameters)).run state =
      .ok
        ({ setup := []
           value := boxFunctionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, boxFunctionExpression,
    ObjectSetHeaderClight.boxName,
    LeanCodegen.EmitC.ObjectSet.boxSurfaceParameters,
    ObjectSetHeaderClight.boxFunctionType,
    BoxHeaderClight.boxFunctionType,
    InitializationHeaderClight.boxFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      ObjectSetHeaderClight.boxName
      (.function .leanObjectPointer boxSurfaceParameters)
      header.boxIdentifier
      (ObjectSetHeaderClight.boxFunctionType context)
      header.boxIdentifier_eq
      (LeanCodegen.EmitC.ObjectSet.ofType_boxFunction context))

/--
Deterministic source-stage lowering of an object-field update whose
value is read from a captured source variable.
-/
structure FVarLoweringCertificate
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header : HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {valueId : FVarId}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (valueRead :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory valueId)
    (index : Nat) : Type where
  indexExpression : Surface.Expr
  clightArguments : List Clight.Expr
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  argumentEmission :
    Direct.emitArg directContext (.fvar valueId : Arg .impure) =
      .ok
        (.local valueRead.sourceName valueRead.sourceSurfaceType)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        .local valueRead.sourceName valueRead.sourceSurfaceType]).run
        loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]
  lowerStatement :
    (ToClight.lowerStatement clightContext
      (.expression
        (Direct.runtimeCallWithPrototype
          ObjectSetHeaderClight.setterName .void
          setterSurfaceParameters
          [.local objectRead.name objectRead.surfaceType,
            indexExpression,
            .local valueRead.sourceName
              valueRead.sourceSurfaceType]))).run loweringState =
      .ok
        (.sequence .skip
          (.call none (setterFunctionExpression header)
            clightArguments),
          loweringState)
  setterMember :
    (header.setterIdentifier,
      .function
        (InitializationHeaderClight.ctorSetFundef clightContext)) ∈
      runtimeHeader.definitions

/-- Construct the exact source-stage captured-value lowering certificate. -/
def fvarLoweringCertificate_of_emission
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header : HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {valueId : FVarId}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (valueRead :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory valueId)
    (index : Nat)
    (indexExpression : Surface.Expr)
    (indexEmission :
      Direct.natLiteral directContext index = .ok indexExpression) :
    FVarLoweringCertificate compatibility header objectRead valueRead
      index := by
  have literalLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      index indexExpression loweringState indexEmission
  have argumentLowering :
      (ToClight.lowerExprList clightContext
        [.local objectRead.name objectRead.surfaceType,
          indexExpression,
          .local valueRead.sourceName valueRead.sourceSurfaceType]).run
          loweringState =
        .ok
          (([],
            [ToClight.decayArray
                (ToClight.localExpr objectRead.binding),
              emittedNatLiteralClightExpr clightContext index,
              ToClight.decayArray
                (ToClight.localExpr valueRead.sourceBinding)]),
            loweringState) :=
    USizeSet.lower_three_expression_list
      clightContext loweringState
      (.local objectRead.name objectRead.surfaceType)
      indexExpression
      (.local valueRead.sourceName valueRead.sourceSurfaceType)
      (ToClight.decayArray
        (ToClight.localExpr objectRead.binding))
      (emittedNatLiteralClightExpr clightContext index)
      (ToClight.decayArray
        (ToClight.localExpr valueRead.sourceBinding))
      objectRead.lowerExpression literalLowering valueRead.lowerExpression
  have statementLowering :=
    SemanticBridge.lower_void_call clightContext loweringState
      loweringState loweringState
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.setterName .void setterSurfaceParameters)
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        .local valueRead.sourceName valueRead.sourceSurfaceType]
      (setterFunctionExpression header)
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]
      (lowerSetterFunction header loweringState) argumentLowering
  exact {
    indexExpression
    clightArguments :=
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        ToClight.decayArray
          (ToClight.localExpr valueRead.sourceBinding)]
    indexEmission
    argumentEmission := by
      simpa [Direct.emitArg] using valueRead.argumentEmission
    lowerArguments := argumentLowering
    clightArguments_eq := rfl
    lowerStatement := by
      simpa [Direct.runtimeCallWithPrototype] using statementLowering
    setterMember := header.setterMember
  }

/--
Deterministic source-stage lowering of an object-field update whose
erased value is materialized by `lean_box(0)`.
-/
structure ErasedLoweringCertificate
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header : HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (index : Nat)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  zeroExpression : Surface.Expr
  indexExpression : Surface.Expr
  zeroEmission :
    Direct.natLiteral directContext 0 = .ok zeroExpression
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  argumentEmission :
    Direct.emitArg directContext (.erased : Arg .impure) =
      .ok (Direct.boxCall zeroExpression)
  lowerBoxCall :
    (ToClight.lowerExpr clightContext
      (Direct.boxCall zeroExpression)).run loweringState =
      .ok
        ({ setup :=
            [.call (some fresh.identifier)
              (boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0]]
           value :=
            .tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType clightContext) },
          fresh.finalState)
  setterArguments : List Clight.Expr
  lowerSetterArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        Direct.boxCall zeroExpression]).run loweringState =
      .ok
        (([.call (some fresh.identifier)
            (boxFunctionExpression header)
            [emittedNatLiteralClightExpr clightContext 0]],
          setterArguments),
          fresh.finalState)
  setterArguments_eq :
    setterArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        .tempVariable fresh.identifier
          (RuntimeHeaderClight.objectPointerType clightContext)]
  lowerStatement :
    (ToClight.lowerStatement clightContext
      (.expression
        (Direct.runtimeCallWithPrototype
          ObjectSetHeaderClight.setterName .void
          setterSurfaceParameters
          [.local objectRead.name objectRead.surfaceType,
            indexExpression,
            Direct.boxCall zeroExpression]))).run loweringState =
      .ok
        (Clight.Statement.makeSeq
          [.call (some fresh.identifier)
              (boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0],
            .call none (setterFunctionExpression header)
              setterArguments],
          fresh.finalState)
  boxMember :
    (header.boxIdentifier,
      .function
        (.internal
          (InitializationHeader.boxFunction clightContext header.ids))) ∈
      runtimeHeader.definitions
  setterMember :
    (header.setterIdentifier,
      .function
        (InitializationHeaderClight.ctorSetFundef clightContext)) ∈
      runtimeHeader.definitions

/-- Construct the exact source-stage erased-value lowering certificate. -/
def erasedLoweringCertificate_of_emission
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header : HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (index : Nat)
    (zeroExpression indexExpression : Surface.Expr)
    (zeroEmission :
      Direct.natLiteral directContext 0 = .ok zeroExpression)
    (indexEmission :
      Direct.natLiteral directContext index = .ok indexExpression)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    ErasedLoweringCertificate compatibility header objectRead index
      fresh := by
  have zeroLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      0 zeroExpression loweringState zeroEmission
  have indexLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      index indexExpression loweringState indexEmission
  have zeroArgumentsLowering :
      (ToClight.lowerExprList clightContext [zeroExpression]).run
          loweringState =
        .ok
          (([], [emittedNatLiteralClightExpr clightContext 0]),
            loweringState) :=
    ScalarBoxing.lowerExprList_singleton
      clightContext loweringState zeroExpression
      (emittedNatLiteralClightExpr clightContext 0) zeroLowering
  have boxCallLowering :
      (ToClight.lowerExpr clightContext
        (Direct.boxCall zeroExpression)).run loweringState =
        .ok
          ({ setup :=
              [.call (some fresh.identifier)
                (boxFunctionExpression header)
                [emittedNatLiteralClightExpr clightContext 0]]
             value :=
              .tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType clightContext) },
            fresh.finalState) := by
    simpa [Direct.boxCall, Direct.runtimeCallWithPrototype,
      ObjectSetHeaderClight.boxName, BoxHeaderClight.boxName,
      LeanCodegen.EmitC.ObjectSet.boxSurfaceParameters,
      LeanCodegen.EmitC.Box.surfaceParameters] using
      (ToClight.lower_call_no_setup clightContext
        loweringState loweringState loweringState fresh.finalState
        (Direct.runtimeFunctionWithPrototype
          ObjectSetHeaderClight.boxName .leanObjectPointer
          boxSurfaceParameters)
        [zeroExpression] .leanObjectPointer
        (boxFunctionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]
        (RuntimeHeaderClight.objectPointerType clightContext)
        fresh.identifier
        (by simp [Surface.CType.leanObjectPointer])
        (lowerBoxFunction header loweringState)
        zeroArgumentsLowering
        (RuntimeHeaderClight.ofType_leanObjectPointer
          clightContext)
        fresh.lower)
  have setterArgumentsLowering :
      (ToClight.lowerExprList clightContext
        [.local objectRead.name objectRead.surfaceType,
          indexExpression,
          Direct.boxCall zeroExpression]).run loweringState =
        .ok
          (([.call (some fresh.identifier)
              (boxFunctionExpression header)
              [emittedNatLiteralClightExpr clightContext 0]],
            [ToClight.decayArray
                (ToClight.localExpr objectRead.binding),
              emittedNatLiteralClightExpr clightContext index,
              .tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType clightContext)]),
            fresh.finalState) :=
    LeanCodegen.EmitC.ObjectSet.lower_three_expression_list_last_setup
      clightContext loweringState fresh.finalState
      (.local objectRead.name objectRead.surfaceType)
      indexExpression (Direct.boxCall zeroExpression)
      (ToClight.decayArray
        (ToClight.localExpr objectRead.binding))
      (emittedNatLiteralClightExpr clightContext index)
      (.tempVariable fresh.identifier
        (RuntimeHeaderClight.objectPointerType clightContext))
      [.call (some fresh.identifier)
        (boxFunctionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]]
      objectRead.lowerExpression indexLowering boxCallLowering
  have statementLowering :=
    SemanticBridge.lower_void_call_with_argument_setup
      clightContext loweringState loweringState fresh.finalState
      (Direct.runtimeFunctionWithPrototype
        ObjectSetHeaderClight.setterName .void setterSurfaceParameters)
      [.local objectRead.name objectRead.surfaceType,
        indexExpression,
        Direct.boxCall zeroExpression]
      (setterFunctionExpression header)
      [.call (some fresh.identifier)
        (boxFunctionExpression header)
        [emittedNatLiteralClightExpr clightContext 0]]
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        .tempVariable fresh.identifier
          (RuntimeHeaderClight.objectPointerType clightContext)]
      (lowerSetterFunction header loweringState)
      setterArgumentsLowering
  exact {
    zeroExpression
    indexExpression
    zeroEmission
    indexEmission
    argumentEmission :=
      SemanticBridge.emitArg_erased zeroEmission
    lowerBoxCall := boxCallLowering
    setterArguments :=
      [ToClight.decayArray
          (ToClight.localExpr objectRead.binding),
        emittedNatLiteralClightExpr clightContext index,
        .tempVariable fresh.identifier
          (RuntimeHeaderClight.objectPointerType clightContext)]
    lowerSetterArguments := setterArgumentsLowering
    setterArguments_eq := rfl
    lowerStatement := by
      simpa [Direct.runtimeCallWithPrototype] using statementLowering
    boxMember := header.boxMember
    setterMember := header.setterMember
  }

end LeanCodegen.EmitC.Clight1.ObjectSet

/-!
## Generated constructor allocation

This module isolates the deterministic checked lowering of the
`lean_alloc_ctor(tag, size, scalarSize)` expression. The function designator
uses the exact runtime-header prototype, and the scalar-byte argument retains
the emitter's target-dependent `size_t` arithmetic before the
ordinary C conversion to the runtime's unsigned parameter.
-/

namespace LeanCodegen.EmitC.ConstructorAllocation

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/--
The allocator lowering and execution use only the exact `lean_alloc_ctor`
identifier and declaration. This boundary applies to both source-stage
Clight1 headers and later simplified runtime headers.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : InitializationHeaderClight.Identifiers) : Prop where
  allocCtorIdentifier_eq :
    context.identifier "lean_alloc_ctor" = some ids.allocCtor
  allocCtorMember :
    (ids.allocCtor,
      .function (InitializationHeaderClight.allocCtorFundef context)) ∈
      header.definitions

/-- Surface-C parameter types declared for `lean_alloc_ctor`. -/
def surfaceParameters : List Surface.CType :=
  Direct.allocCtorParameterTypes

/-- Checked Clight parameter types declared for `lean_alloc_ctor`. -/
def clightParameters : List Clight.CType :=
  [InitializationHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type]

/-- Checked Clight function type of `lean_alloc_ctor`. -/
def functionType
    (context : ToClight.Context) : Clight.CType :=
  .function clightParameters
    (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

/-- Generated allocation designator after checked lowering. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    {ids : InitializationHeaderClight.Identifiers}
    (_header :
      HeaderBoundaryCertificate context runtimeHeader ids) : Clight.Expr :=
  .variable ids.allocCtor (functionType context)

/-- External payload retained for `lean_alloc_ctor`. -/
def external
    (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_alloc_ctor"
    (ToClight.externalSignature clightParameters
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention)

/-- Checked translation of the complete allocation prototype. -/
theorem ofType_function
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .leanObjectPointer surfaceParameters) =
      .ok (functionType context) := by
  simp [surfaceParameters, Direct.allocCtorParameterTypes,
    functionType, clightParameters, ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer,
    RuntimeRefinement.leanObjTagResultType,
    InitializationHeaderClight.uint32Type,
    ToClight.intType, ToClight.ofSignedness,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The allocation designator lowers to the exact runtime-header atom. -/
theorem lowerFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      HeaderBoundaryCertificate context runtimeHeader ids)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        "lean_alloc_ctor" .leanObjectPointer surfaceParameters)).run state =
      .ok
        ({ setup := []
           value := functionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, functionExpression,
    functionType, surfaceParameters, ToClight.decayArray,
    Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      "lean_alloc_ctor"
      (.function .leanObjectPointer surfaceParameters)
      ids.allocCtor (functionType context)
      header.allocCtorIdentifier_eq
      (ofType_function context))

/-- The reconstructed allocation fundef is its exact named external payload. -/
theorem fundef_eq_external
    (context : ToClight.Context) :
    InitializationHeaderClight.allocCtorFundef context =
      .external (external context) clightParameters
        (RuntimeHeaderClight.objectPointerType context)
        Clight.defaultCallingConvention := by
  rfl

/-- Clight arithmetic generated for the scalar-byte allocation argument. -/
def clightScalarSizeExpression
    (context : ToClight.Context)
    (usize scalarBytes : Nat) : Clight.Expr :=
  if usize = 0 then
    emittedNatLiteralClightExpr context scalarBytes
  else
    let words :=
      Clight.Expr.binary .mul
        (.sizeOf
          (InitializationHeaderClight.sizeType context)
          (InitializationHeaderClight.sizeType context))
        (emittedNatLiteralClightExpr context usize)
        (InitializationHeaderClight.sizeType context)
    if scalarBytes = 0 then
      words
    else
      .binary .add words
        (emittedNatLiteralClightExpr context scalarBytes)
        (InitializationHeaderClight.sizeType context)

/-- Lowering `sizeof(size_t)` is deterministic and state preserving. -/
theorem lowerSizeOfSize
    (context : ToClight.Context)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (.sizeOf .size .size)).run state =
      .ok
        ({ setup := []
           value :=
            .sizeOf
              (InitializationHeaderClight.sizeType context)
              (InitializationHeaderClight.sizeType context) },
          state) := by
  simp [ToClight.lowerExpr, InitializationHeaderClight.ofType_size,
    Bind.bind, Pure.pure, StateT.bind, StateT.lift,
    StateT.pure, StateT.run, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift,
    Except.bind, Except.pure]

/--
Successful scalar-size emission fixes its exact checked Clight
arithmetic and produces no setup statements.
-/
theorem lowerScalarSizeExpression
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (usize scalarBytes : Nat)
    (expression : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.scalarSizeExpression directContext usize scalarBytes =
        .ok expression) :
    (ToClight.lowerExpr clightContext expression).run state =
      .ok
        ({ setup := []
           value :=
             clightScalarSizeExpression clightContext usize scalarBytes },
          state) := by
  by_cases husize : usize = 0
  · have literalEmission :
        Direct.natLiteral directContext scalarBytes = .ok expression := by
      simpa [Direct.scalarSizeExpression, husize] using emission
    simpa [clightScalarSizeExpression, husize] using
      (lowerEmittedNatLiteral directContext clightContext compatibility
        scalarBytes expression state literalEmission)
  · cases usizeEmission :
      Direct.natLiteral directContext usize with
    | error error =>
        simp only [Direct.scalarSizeExpression, husize] at emission
        rw [usizeEmission] at emission
        change Except.error error = Except.ok expression at emission
        cases emission
    | ok usizeExpression =>
        have usizeLowering :=
          lowerEmittedNatLiteral directContext clightContext compatibility
            usize usizeExpression state usizeEmission
        have wordsLowering :=
          ScalarSet.lowerBinaryCompact clightContext state
            .multiply .mul
            (.sizeOf .size .size) usizeExpression
            (.sizeOf
              (InitializationHeaderClight.sizeType clightContext)
              (InitializationHeaderClight.sizeType clightContext))
            (emittedNatLiteralClightExpr clightContext usize)
            .size (InitializationHeaderClight.sizeType clightContext)
            rfl
            (lowerSizeOfSize clightContext state)
            usizeLowering
            (InitializationHeaderClight.ofType_size clightContext)
        by_cases hscalar : scalarBytes = 0
        · simp only [Direct.scalarSizeExpression, husize, hscalar,
            usizeEmission] at emission
          injection emission with expression_eq
          subst expression
          simpa [clightScalarSizeExpression, husize, hscalar] using
            wordsLowering
        · cases scalarEmission :
            Direct.natLiteral directContext scalarBytes with
          | error error =>
              simp only [Direct.scalarSizeExpression, husize, hscalar,
                usizeEmission] at emission
              rw [scalarEmission] at emission
              change Except.error error = Except.ok expression at emission
              cases emission
          | ok scalarExpression =>
              have scalarLowering :=
                lowerEmittedNatLiteral directContext clightContext
                  compatibility scalarBytes scalarExpression state
                  scalarEmission
              simp only [Direct.scalarSizeExpression, husize, hscalar,
                usizeEmission, scalarEmission] at emission
              injection emission with expression_eq
              subst expression
              simpa [clightScalarSizeExpression, husize, hscalar] using
                (ScalarSet.lowerBinary clightContext state
                  .add .add
                  (.binaryCompact .multiply
                    (.sizeOf .size .size) usizeExpression .size)
                  scalarExpression
                  (.binary .mul
                    (.sizeOf
                      (InitializationHeaderClight.sizeType clightContext)
                      (InitializationHeaderClight.sizeType clightContext))
                    (emittedNatLiteralClightExpr clightContext usize)
                    (InitializationHeaderClight.sizeType clightContext))
                  (emittedNatLiteralClightExpr clightContext scalarBytes)
                  .size (InitializationHeaderClight.sizeType clightContext)
                  rfl wordsLowering scalarLowering
                  (InitializationHeaderClight.ofType_size clightContext))

end LeanCodegen.EmitC.ConstructorAllocation
