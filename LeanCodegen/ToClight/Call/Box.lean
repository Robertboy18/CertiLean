/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Clight1
import LeanCodegen.ToClight.Call.RefCount

/-!
# Lowering of boxing calls

The exact lowered calls to the internal `lean_box`, against the post-`SimplLocals`
and the source-stage header, and to the scalar boxing and unboxing helpers.
-/

/-!
## Generated calls to the internal boxing helper

This module records the instruction-independent lowering boundary for
`lean_box`. It fixes the generated Surface-C prototype, the checked Clight
prototype and designator, and the exact lowering of that global expression.
Call arguments and operational execution are handled by `BoxExecution`.
-/

namespace LeanCodegen.EmitC.Box

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/-- Surface-C parameter types used by generated `lean_box` calls. -/
def surfaceParameters : List Surface.CType :=
  Direct.boxParameterTypes

/-- Checked Clight parameter types of `lean_box`. -/
def clightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [InitializationHeaderClight.sizeType context]

/-- Generated boxing designator after checked lowering. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      BoxHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.boxIdentifier
    (BoxHeaderClight.boxFunctionType context)

/-- Checked translation of the complete generated boxing prototype. -/
theorem ofType_function
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .leanObjectPointer surfaceParameters) =
      .ok (BoxHeaderClight.boxFunctionType context) := by
  simp [surfaceParameters, Direct.boxParameterTypes,
    BoxHeaderClight.boxFunctionType,
    InitializationHeaderClight.boxFunctionType,
    RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.objectPointerType,
    ToClight.ofType, ToClight.ofTypes,
    RuntimeHeaderClight.ofType_leanObjectPointer,
    InitializationHeaderClight.ofType_size,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The generated boxing designator lowers to its exact runtime-header atom. -/
theorem lowerFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      BoxHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        BoxHeaderClight.boxName .leanObjectPointer
        surfaceParameters)).run state =
      .ok
        ({ setup := []
           value := functionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, functionExpression,
    BoxHeaderClight.boxName, surfaceParameters,
    BoxHeaderClight.boxFunctionType,
    InitializationHeaderClight.boxFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      BoxHeaderClight.boxName
      (.function .leanObjectPointer surfaceParameters)
      header.boxIdentifier
      (BoxHeaderClight.boxFunctionType context)
      header.boxIdentifier_eq
      (ofType_function context))

/--
Lower the single setup-free natural argument of a generated `lean_box` call.
-/
theorem lowerNatLiteralArguments
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (value : Nat)
    (surfaceLiteral : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.natLiteral directContext value =
        .ok surfaceLiteral) :
    (ToClight.lowerExprList clightContext [surfaceLiteral]).run state =
      .ok
        (([],
          [emittedNatLiteralClightExpr clightContext value]),
          state) := by
  have literalLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      value surfaceLiteral state emission
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [literalLowering]
  rfl

end LeanCodegen.EmitC.Box

/-!
## Generated boxing calls against the source-stage header

Generated C calls have the same checked expression before and after
`SimplLocals`; only the internal helper body changes representation.  This
module restates the exact lowering boundary against `Clight1.BoxHeader`.
-/

namespace LeanCodegen.EmitC.Clight1.Box

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/-- Generated boxing designator in a source-stage complete program. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      BoxHeader.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.boxIdentifier
    (BoxHeader.boxFunctionType context)

-- `BoxHeader.boxFunctionType` is `BoxHeaderClight.boxFunctionType`, so the checked translation
-- of the boxing prototype is `Box.ofType_function`.
export LeanCodegen.EmitC.Box (ofType_function)

/-- The generated boxing designator lowers to the source-stage header atom. -/
theorem lowerFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      BoxHeader.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        BoxHeader.boxName .leanObjectPointer
        EmitC.Box.surfaceParameters)).run state =
      .ok
        ({ setup := []
           value := functionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, functionExpression,
    BoxHeader.boxName, EmitC.Box.surfaceParameters, BoxHeader.boxFunctionType,
    InitializationHeaderClight.boxFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      BoxHeader.boxName
      (.function .leanObjectPointer EmitC.Box.surfaceParameters)
      header.boxIdentifier
      (BoxHeader.boxFunctionType context)
      header.boxIdentifier_eq
      (ofType_function context))

end LeanCodegen.EmitC.Clight1.Box

/-!
## Generated scalar boxing and unboxing helpers

Explicit boxing and unboxing select one helper from a finite table.
This module isolates the deterministic compiler boundary shared by every
selection:

* exact Surface-C and Clight prototypes;
* the reconstructed-header identifier and fundef;
* setup-free lowering of the single captured argument.

`UInt8` and `UInt16` boxing resolve to the internal `lean_box` definition.
Every other boxing helper and every unboxing helper resolve to an external
runtime declaration. Operational execution is kept in `ScalarBoxingExecution`.
-/

namespace LeanCodegen.EmitC.ScalarBoxing

open LeanCodegen.CompCert.V318

export LeanCodegen.EmitC.ScalarBoxingHeaderClight (ScalarBoxingType)

/-- Surface-C parameter types of the boxing helper selected by `type`, `type.boxParameters`. -/
def boxSurfaceParameters
    (type : ScalarBoxingType) : List Surface.CType :=
  type.boxParameters

/-- Surface-C result type of the boxing helper selected by `type`, `type.boxResult`. -/
def boxSurfaceResult
    (type : ScalarBoxingType) : Surface.CType :=
  type.boxResult

/-- Clight parameter types of the selected boxing helper, as in the reconstructed runtime header. -/
def boxClightParameters
    (context : ToClight.Context)
    (type : ScalarBoxingType) : List Clight.CType :=
  ScalarBoxingHeaderClight.boxParameters context type

/-- The single formal type of the selected boxing helper. -/
def boxArgumentType
    (context : ToClight.Context) :
    ScalarBoxingType → Clight.CType
  | .uint8 | .uint16 | .usize =>
      InitializationHeaderClight.sizeType context
  | .uint32 =>
      RuntimeHeaderClight.uint32Type
  | .uint64 =>
      RuntimeHeaderClight.uint64Type
  | .float =>
      RuntimeHeaderClight.float64Type
  | .float32 =>
      RuntimeHeaderClight.float32Type

/-- The Clight parameter list of the selected boxing helper is the singleton `[boxArgumentType context type]`. -/
@[simp] theorem boxClightParameters_eq
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    boxClightParameters context type =
      [boxArgumentType context type] := by
  cases type <;>
    rfl

/-- Clight result type of the selected boxing helper, as in the reconstructed runtime header. -/
def boxClightResult
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.CType :=
  ScalarBoxingHeaderClight.boxResult context type

/-- Clight function type of the selected boxing helper, as in the reconstructed runtime header. -/
def boxFunctionType
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.CType :=
  ScalarBoxingHeaderClight.boxFunctionType context type

/-- Identifier selected by the exact reconstructed-header box certificate. -/
def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary} :
    (type : ScalarBoxingType) →
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header type →
      Clight.Ident
  | .uint8, certificate => certificate.boxIdentifier
  | .uint16, certificate => certificate.boxIdentifier
  | .uint32, certificate => certificate.identifier
  | .uint64, certificate => certificate.identifier
  | .usize, certificate => certificate.identifier
  | .float, certificate => certificate.identifier
  | .float32, certificate => certificate.identifier

/-- Internal or external fundef selected by one exact boxing case. -/
def boxFundef
    {context : ToClight.Context}
    {header : Program.HeaderBoundary} :
    (type : ScalarBoxingType) →
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header type →
      Clight.Fundef
  | .uint8, certificate =>
      .internal
        (BoxHeaderClight.boxFunction context certificate.ids)
  | .uint16, certificate =>
      .internal
        (BoxHeaderClight.boxFunction context certificate.ids)
  | .uint32, _ =>
      ScalarBoxingHeaderClight.boxExternalFundef context .uint32
  | .uint64, _ =>
      ScalarBoxingHeaderClight.boxExternalFundef context .uint64
  | .usize, _ =>
      ScalarBoxingHeaderClight.boxExternalFundef context .usize
  | .float, _ =>
      ScalarBoxingHeaderClight.boxExternalFundef context .float
  | .float32, _ =>
      ScalarBoxingHeaderClight.boxExternalFundef context .float32

/-- The lowering context resolves the boxing operation name `type.boxOperation` to the identifier selected by the
reconstructed-header certificate. -/
theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header type) :
    context.identifier type.boxOperation =
      some (boxIdentifier type certificate) := by
  cases type with
  | uint8 =>
      simpa [boxIdentifier,
        Correspondence.ScalarBoxingType.boxOperation,
        Correspondence.ScalarBoxingType.supported,
        Correspondence.SupportedType.boxOperation,
        BoxHeaderClight.boxName] using certificate.boxIdentifier_eq
  | uint16 =>
      simpa [boxIdentifier,
        Correspondence.ScalarBoxingType.boxOperation,
        Correspondence.ScalarBoxingType.supported,
        Correspondence.SupportedType.boxOperation,
        BoxHeaderClight.boxName] using certificate.boxIdentifier_eq
  | uint32 | uint64 | usize | float | float32 =>
      simpa [boxIdentifier,
        ScalarBoxingHeaderClight.boxSpec] using
        certificate.identifier_eq

/-- The reconstructed header defines `boxIdentifier type certificate` as the function `boxFundef type certificate`. -/
theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header type) :
    (boxIdentifier type certificate,
      .function (boxFundef type certificate)) ∈
        header.definitions := by
  cases type with
  | uint8 | uint16 =>
      simpa [boxIdentifier, boxFundef] using certificate.boxMember
  | uint32 | uint64 | usize | float | float32 =>
      simpa [boxIdentifier, boxFundef,
        ScalarBoxingHeaderClight.boxExternalFundef] using
        certificate.member

/-- The fundef selected by `boxFundef type certificate` has Clight type `boxFunctionType context type`. -/
theorem boxFundef_type
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
  (certificate :
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header type) :
    ClightSemantics.fundefType (boxFundef type certificate) =
      boxFunctionType context type := by
  cases type with
  | uint8 =>
      change
        ClightSemantics.functionType
            (BoxHeaderClight.boxFunction context certificate.ids) =
          BoxHeaderClight.boxFunctionType context
      exact BoxHeaderClight.boxFunction_type context certificate.ids
  | uint16 =>
      change
        ClightSemantics.functionType
            (BoxHeaderClight.boxFunction context certificate.ids) =
          BoxHeaderClight.boxFunctionType context
      exact BoxHeaderClight.boxFunction_type context certificate.ids
  | uint32 | uint64 | usize | float | float32 =>
      simpa [boxFundef, boxFunctionType] using
        ScalarBoxingHeaderClight.boxExternalFundef_type context _

/-- CompCert external selected by a specialized boxing helper. -/
def boxExternal
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.ExternalFunction :=
  ToClight.externalFunction context type.boxOperation
    (ToClight.externalSignature
      (boxClightParameters context type)
      (boxClightResult context type)
      Clight.defaultCallingConvention)

/--
Every non-generic boxing fundef is the external function determined by the
same finite operation and prototype table used by emission.
-/
theorem boxFundef_eq_external
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header type)
    (notUInt8 : type ≠ .uint8)
    (notUInt16 : type ≠ .uint16) :
    boxFundef type certificate =
      .external (boxExternal context type)
        (boxClightParameters context type)
        (boxClightResult context type)
        Clight.defaultCallingConvention := by
  cases type <;>
    simp_all [boxFundef, boxExternal,
      boxClightParameters, boxClightResult,
      ScalarBoxingHeaderClight.boxParameters,
      ScalarBoxingHeaderClight.boxResult,
      ScalarBoxingHeaderClight.boxExternalFundef,
      RuntimeHeaderClight.externalFundef,
      ScalarBoxingHeaderClight.boxSpec]

/-- Checked translation of every exact boxing parameter list. -/
theorem boxParametersLowering
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    ToClight.ofTypes context (boxSurfaceParameters type) =
      .ok (boxClightParameters context type) := by
  cases type <;>
    simp [boxSurfaceParameters, boxClightParameters,
      Correspondence.ScalarBoxingType.boxParameters,
      ScalarBoxingHeaderClight.boxParameters,
      InitializationHeaderClight.ofType_size,
      RuntimeHeaderClight.uint32Type,
      RuntimeHeaderClight.uint64Type,
      RuntimeHeaderClight.float64Type,
      RuntimeHeaderClight.float32Type,
      InitializationHeaderClight.uint32Type,
      ToClight.ofTypes, ToClight.ofType, ToClight.intType,
      ToClight.ofSignedness, Bind.bind, Pure.pure,
      Except.bind, Except.pure]

/-- Checked translation of the object result shared by all box helpers. -/
theorem boxResultLowering
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    ToClight.ofType context (boxSurfaceResult type) =
      .ok (boxClightResult context type) := by
  simpa [boxSurfaceResult, boxClightResult,
    Correspondence.ScalarBoxingType.boxResult,
    ScalarBoxingHeaderClight.boxResult] using
    RuntimeHeaderClight.ofType_leanObjectPointer context

/-- Checked translation of one complete selected boxing prototype. -/
theorem ofType_boxFunction
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    ToClight.ofType context
        (.function (boxSurfaceResult type)
          (boxSurfaceParameters type)) =
      .ok (boxFunctionType context type) := by
  simp [boxFunctionType,
    ScalarBoxingHeaderClight.boxFunctionType,
    boxClightParameters, boxClightResult,
    ToClight.ofType, boxParametersLowering,
    boxResultLowering, Bind.bind, Pure.pure,
    Except.bind, Except.pure]

/-- Clight parameter types of the unboxing helper selected by `type`: one `lean_object *`. -/
def unboxClightParameters
    (context : ToClight.Context)
    (type : ScalarBoxingType) : List Clight.CType :=
  ScalarBoxingHeaderClight.unboxParameters context type

/-- Clight result type of the unboxing helper selected by `type`, as in the reconstructed runtime header. -/
def unboxClightResult
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.CType :=
  ScalarBoxingHeaderClight.unboxResult context type

/-- Identifier of the selected unboxing helper recorded by its reconstructed-header external certificate. -/
def unboxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {type : ScalarBoxingType}
    (certificate :
      ScalarBoxingHeaderClight.UnboxHeaderBoundaryCertificate
        context header type) : Clight.Ident :=
  certificate.identifier

/-- External fundef of the unboxing helper selected by `type`, as in the reconstructed runtime header. -/
def unboxFundef
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.Fundef :=
  ScalarBoxingHeaderClight.unboxFundef context type

/--
Lower one setup-free captured argument without changing translator state.
-/
theorem lowerExprList_singleton
    (context : ToClight.Context)
    (state : ToClight.State)
    (surface : Surface.Expr)
    (clight : Clight.Expr)
    (lowering :
      (ToClight.lowerExpr context surface).run state =
        .ok ({ setup := [], value := clight }, state)) :
    (ToClight.lowerExprList context [surface]).run state =
      .ok (([], [clight]), state) := by
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [lowering]
  rfl

end LeanCodegen.EmitC.ScalarBoxing

/-!
## Generated scalar-boxing helpers at Clight1

The emitted Surface-C names and prototypes are shared with the final Clight
view. This module resolves those generated designators against the exact
source-stage header, whose generic `lean_box` member still has its
memory-bound parameter.
-/

namespace LeanCodegen.EmitC.Clight1.ScalarBoxing

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarBoxingHeaderClight (ScalarBoxingType)

/-- Alias of `LeanCodegen.EmitC.ScalarBoxing.boxSurfaceParameters`: the Surface-C boxing parameter types are shared with
the final Clight view. -/
abbrev boxSurfaceParameters :=
  LeanCodegen.EmitC.ScalarBoxing.boxSurfaceParameters

/-- Alias of `LeanCodegen.EmitC.ScalarBoxing.boxSurfaceResult`: the Surface-C boxing result type is shared with the
final Clight view. -/
abbrev boxSurfaceResult :=
  LeanCodegen.EmitC.ScalarBoxing.boxSurfaceResult

/-- Alias of `LeanCodegen.EmitC.ScalarBoxing.boxClightParameters`: the Clight boxing parameter types are shared with the
final Clight view. -/
abbrev boxClightParameters :=
  LeanCodegen.EmitC.ScalarBoxing.boxClightParameters

/-- Alias of `LeanCodegen.EmitC.ScalarBoxing.boxClightResult`: the Clight boxing result type is shared with the final
Clight view. -/
abbrev boxClightResult :=
  LeanCodegen.EmitC.ScalarBoxing.boxClightResult

/-- Alias of `LeanCodegen.EmitC.ScalarBoxing.boxFunctionType`: the Clight boxing function type is shared with the final
Clight view. -/
abbrev boxFunctionType :=
  LeanCodegen.EmitC.ScalarBoxing.boxFunctionType

/-- Identifier selected by the source-stage header box certificate: the `lean_box` identifier for `UInt8` and `UInt16`,
and `LeanCodegen.EmitC.ScalarBoxing.boxIdentifier` for every other type. -/
def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary} :
    (type : ScalarBoxingType) →
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type →
      Clight.Ident
  | .uint8, certificate => certificate.boxIdentifier
  | .uint16, certificate => certificate.boxIdentifier
  | .uint32, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxIdentifier
        .uint32 certificate
  | .uint64, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxIdentifier
        .uint64 certificate
  | .usize, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxIdentifier
        .usize certificate
  | .float, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxIdentifier
        .float certificate
  | .float32, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxIdentifier
        .float32 certificate

/-- Source-stage fundef selected by one boxing case: the internal source-stage `lean_box` function for `UInt8` and
`UInt16`, and `LeanCodegen.EmitC.ScalarBoxing.boxFundef` for every other type. -/
def boxFundef
    {context : ToClight.Context}
    {header : Program.HeaderBoundary} :
    (type : ScalarBoxingType) →
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type →
      Clight.Fundef
  | .uint8, certificate =>
      .internal
        (BoxHeader.boxFunction context certificate.ids)
  | .uint16, certificate =>
      .internal
        (BoxHeader.boxFunction context certificate.ids)
  | .uint32, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxFundef
        .uint32 certificate
  | .uint64, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxFundef
        .uint64 certificate
  | .usize, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxFundef
        .usize certificate
  | .float, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxFundef
        .float certificate
  | .float32, certificate =>
      LeanCodegen.EmitC.ScalarBoxing.boxFundef
        .float32 certificate

/-- Generated designator of the selected boxing helper in a source-stage program: the global
`boxIdentifier type certificate` at type `boxFunctionType context type`. -/
def boxFunctionExpression
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type) : Clight.Expr :=
  .variable (boxIdentifier type certificate)
    (boxFunctionType context type)

/-- The lowering context resolves the boxing operation name `type.boxOperation` to the identifier selected by the
source-stage header certificate. -/
theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type) :
    context.identifier type.boxOperation =
      some (boxIdentifier type certificate) := by
  cases type with
  | uint8 =>
      simpa [boxIdentifier,
        Correspondence.ScalarBoxingType.boxOperation,
        Correspondence.ScalarBoxingType.supported,
        Correspondence.SupportedType.boxOperation,
        BoxHeader.boxName] using certificate.boxIdentifier_eq
  | uint16 =>
      simpa [boxIdentifier,
        Correspondence.ScalarBoxingType.boxOperation,
        Correspondence.ScalarBoxingType.supported,
        Correspondence.SupportedType.boxOperation,
        BoxHeader.boxName] using certificate.boxIdentifier_eq
  | uint32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier] using
        LeanCodegen.EmitC.ScalarBoxing.boxIdentifier_eq
          .uint32 certificate
  | uint64 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier] using
        LeanCodegen.EmitC.ScalarBoxing.boxIdentifier_eq
          .uint64 certificate
  | usize =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier] using
        LeanCodegen.EmitC.ScalarBoxing.boxIdentifier_eq
          .usize certificate
  | float =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier] using
        LeanCodegen.EmitC.ScalarBoxing.boxIdentifier_eq
          .float certificate
  | float32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier] using
        LeanCodegen.EmitC.ScalarBoxing.boxIdentifier_eq
          .float32 certificate

/-- The source-stage header defines `boxIdentifier type certificate` as the function `boxFundef type certificate`. -/
theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type) :
    (boxIdentifier type certificate,
      .function (boxFundef type certificate)) ∈
        header.definitions := by
  cases type with
  | uint8 | uint16 =>
      simpa [boxIdentifier, boxFundef] using certificate.boxMember
  | uint32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier, boxFundef] using
        LeanCodegen.EmitC.ScalarBoxing.boxMember
          .uint32 certificate
  | uint64 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier, boxFundef] using
        LeanCodegen.EmitC.ScalarBoxing.boxMember
          .uint64 certificate
  | usize =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier, boxFundef] using
        LeanCodegen.EmitC.ScalarBoxing.boxMember
          .usize certificate
  | float =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier, boxFundef] using
        LeanCodegen.EmitC.ScalarBoxing.boxMember
          .float certificate
  | float32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxIdentifier, boxFundef] using
        LeanCodegen.EmitC.ScalarBoxing.boxMember
          .float32 certificate

/-- The source-stage fundef `boxFundef type certificate` has Clight type `boxFunctionType context type`. -/
theorem boxFundef_type
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type) :
    ClightSemantics.fundefType (boxFundef type certificate) =
      boxFunctionType context type := by
  cases type with
  | uint8 =>
      change
        ClightSemantics.functionType
            (BoxHeader.boxFunction context certificate.ids) =
          BoxHeader.boxFunctionType context
      exact BoxHeader.boxFunction_type context certificate.ids
  | uint16 =>
      change
        ClightSemantics.functionType
            (BoxHeader.boxFunction context certificate.ids) =
          BoxHeader.boxFunctionType context
      exact BoxHeader.boxFunction_type context certificate.ids
  | uint32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxFunctionType] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_type
          .uint32 certificate
  | uint64 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxFunctionType] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_type
          .uint64 certificate
  | usize =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxFunctionType] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_type
          .usize certificate
  | float =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxFunctionType] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_type
          .float certificate
  | float32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxFunctionType] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_type
          .float32 certificate

/-- Alias of `LeanCodegen.EmitC.ScalarBoxing.boxExternal`, the CompCert external selected by a specialized boxing
helper. -/
abbrev boxExternal :=
  LeanCodegen.EmitC.ScalarBoxing.boxExternal

/-- For every type other than `UInt8` and `UInt16`, the source-stage boxing fundef is the external
`boxExternal context type` with the exact boxing parameter and result types and the default calling convention. -/
theorem boxFundef_eq_external
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type)
    (notUInt8 : type ≠ .uint8)
    (notUInt16 : type ≠ .uint16) :
    boxFundef type certificate =
      .external (boxExternal context type)
        (boxClightParameters context type)
        (boxClightResult context type)
        Clight.defaultCallingConvention := by
  cases type with
  | uint8 => exact (notUInt8 rfl).elim
  | uint16 => exact (notUInt16 rfl).elim
  | uint32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxExternal] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_eq_external
          .uint32 certificate (by decide) (by decide)
  | uint64 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxExternal] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_eq_external
          .uint64 certificate (by decide) (by decide)
  | usize =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxExternal] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_eq_external
          .usize certificate (by decide) (by decide)
  | float =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxExternal] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_eq_external
          .float certificate (by decide) (by decide)
  | float32 =>
      dsimp [ScalarBoxingHeader.BoxHeaderBoundaryCertificate] at certificate
      simpa [boxFundef, boxExternal] using
        LeanCodegen.EmitC.ScalarBoxing.boxFundef_eq_external
          .float32 certificate (by decide) (by decide)

/-- The generated designator of the selected boxing helper lowers, without setup and without changing translator state,
to `boxFunctionExpression type certificate`. -/
theorem lowerBoxFunction
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (type : ScalarBoxingType)
    (certificate :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        type.boxOperation
        (boxSurfaceResult type)
        (boxSurfaceParameters type))).run state =
      .ok
        ({ setup := []
           value := boxFunctionExpression type certificate },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype,
    boxFunctionExpression, boxFunctionType,
    LeanCodegen.EmitC.ScalarBoxing.boxFunctionType,
    ScalarBoxingHeaderClight.boxFunctionType,
    ToClight.decayArray,
    Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      type.boxOperation
      (.function (boxSurfaceResult type)
        (boxSurfaceParameters type))
      (boxIdentifier type certificate)
      (boxFunctionType context type)
      (boxIdentifier_eq type certificate)
      (LeanCodegen.EmitC.ScalarBoxing.ofType_boxFunction
        context type))

end LeanCodegen.EmitC.Clight1.ScalarBoxing
