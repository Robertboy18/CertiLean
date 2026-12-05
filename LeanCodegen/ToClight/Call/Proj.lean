/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Projection
import LeanCodegen.ToClight.Call.Field

/-!
# Generated constructor projections

This module isolates the deterministic compiler boundary shared by
object, machine-word, and scalar constructor projections:

* the exact two-argument prototype from the pinned runtime header;
* the reconstructed-header identifier selected by each projection;
* checked lowering of the selected global function designator;
* setup-free lowering of the captured object and emitted index or offset.

The internal getter execution, destination assignment, and recursive source
simulation are proved in later modules.
-/

namespace LeanCodegen.EmitC.Projection

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open ProjectionHeaderClight

/-- Checked Clight formal parameters from pinned `lean/lean.h`. -/
def clightParameters
    (ids : Identifiers) : List Clight.CType :=
  [objectPointerType ids, uint32Type]

/-- Checked result type selected by one scalar projection. -/
def scalarResultType :
    Correspondence.ScalarFieldType → Clight.CType
  | .float => float64Type
  | .float32 => float32Type
  | .uint8 => uint8Type
  | .uint16 => uint16Type
  | .uint32 => uint32Type
  | .uint64 => uint64Type

/-- Reconstructed-header identifier selected by one scalar projection. -/
def scalarIdentifier
    (ids : Identifiers) :
    Correspondence.ScalarFieldType → Clight.Ident
  | .float => ids.floatGet
  | .float32 => ids.float32Get
  | .uint8 => ids.uint8Get
  | .uint16 => ids.uint16Get
  | .uint32 => ids.uint32Get
  | .uint64 => ids.uint64Get

/-- Checked function type shared by one projection result. -/
def functionType
    (ids : Identifiers)
    (result : Clight.CType) : Clight.CType :=
  getterFunctionType ids result

/-- Clight designator of `lean_ctor_get`. -/
def objectFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.objectGet
    (functionType ids (objectPointerType ids))

/-- Clight designator of `lean_ctor_get_usize`. -/
def usizeFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.usizeGet
    (functionType ids uint64Type)

/-- Clight designator selected by one scalar projection. -/
def scalarFunctionExpression
    (ids : Identifiers)
    (type : Correspondence.ScalarFieldType) : Clight.Expr :=
  .variable (scalarIdentifier ids type)
    (functionType ids (scalarResultType type))

/--
Lowering of the captured object and one successfully emitted index.
-/
structure IndexedArguments
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceObject : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (index : Nat) : Type where
  indexExpression : Surface.Expr
  clightArguments : List Clight.Expr
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.sourceName objectRead.sourceSurfaceType,
        indexExpression]).run loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.sourceBinding),
        emittedNatLiteralClightExpr clightContext index]

/-- Deterministic lowering certificate for object projection. -/
structure ObjectLoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {ids : Identifiers}
    (header :
      HeaderBoundaryCertificate clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceObject : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (index : Nat) : Type where
  arguments : IndexedArguments compatibility objectRead index
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        "lean_ctor_get" .leanObjectPointer Direct.objectIndexParameterTypes)).run
        loweringState =
      .ok
        ({ setup := []
           value := objectFunctionExpression ids },
          loweringState)
  resultTypeLowering :
    ToClight.ofType clightContext .leanObjectPointer =
      .ok (objectPointerType ids)
  headerMember :
    (ids.objectGet,
      .function (.internal (objectGetFunction ids))) ∈
        runtimeHeader.definitions

/-- Deterministic lowering certificate for `size_t` projection. -/
structure USizeLoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {ids : Identifiers}
    (header :
      HeaderBoundaryCertificate clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceObject : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (index : Nat) : Type where
  arguments : IndexedArguments compatibility objectRead index
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        "lean_ctor_get_usize" .size Direct.objectIndexParameterTypes)).run
        loweringState =
      .ok
        ({ setup := []
           value := usizeFunctionExpression ids },
          loweringState)
  resultTypeLowering :
    ToClight.ofType clightContext .size =
      .ok uint64Type
  headerMember :
    (ids.usizeGet,
      .function (.internal (usizeGetFunction ids))) ∈
        runtimeHeader.definitions

/-- Deterministic lowering certificate for scalar projection. -/
structure ScalarLoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {ids : Identifiers}
    (header :
      HeaderBoundaryCertificate clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceObject : rt.Value}
    (objectRead :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceObject)
    (type : Correspondence.ScalarFieldType)
    (wordIndex offset : Nat) : Type where
  offsetExpression : Surface.Expr
  clightArguments : List Clight.Expr
  offsetEmission :
    Direct.offsetExpression directContext wordIndex offset =
      .ok offsetExpression
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        type.projection type.supported.surface
        Direct.objectIndexParameterTypes)).run loweringState =
      .ok
        ({ setup := []
           value := scalarFunctionExpression ids type },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local objectRead.sourceName objectRead.sourceSurfaceType,
        offsetExpression]).run loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
          (ToClight.localExpr objectRead.sourceBinding),
        ScalarSet.clightOffsetExpression
          clightContext wordIndex offset]
  resultTypeLowering :
    ToClight.ofType clightContext type.supported.surface =
      .ok (scalarResultType type)
  headerMember :
    (scalarIdentifier ids type,
      .function
        (.internal
          (scalarGetFunction ids (scalarResultType type)))) ∈
        runtimeHeader.definitions

end LeanCodegen.EmitC.Projection
