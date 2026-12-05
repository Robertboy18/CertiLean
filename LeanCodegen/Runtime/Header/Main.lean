/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Clight1
import LeanCodegen.Runtime.Header.Projection
import LeanCodegen.ToClight.LP64

/-!
# Generated-main header helpers

The static-inline helpers called by generated `main` (`lean_unbox_uint32`,
`lean_io_result_is_ok`, `lean_io_result_get_value`) as transparent header
functions, the source-stage runtime header that contains them, and their Clight1
executions together with the object-tag and projection primitives they call.
-/

/-!
## Transparent generated-main helpers from the Lean runtime header

The generated process entry calls three functions whose pinned Lean 4.35.0
definitions are static-inline header code:

* `lean_unbox_uint32`
* `lean_io_result_is_ok`
* `lean_io_result_get_value`

On the pinned LP64 target their Clight bodies call the already reconstructed
`lean_unbox`, `lean_ptr_tag`, and `lean_ctor_get` helpers. This module gives
all of those functions one shared object and constructor layout, records the
three exact caller bodies, and exposes a single header certificate.

`lean_unbox_uint32` keeps its source test `sizeof(void*) == 4` in Clight
(CompCert still carries it into Cminor), so the body is an `if` whose 32-bit
branch calls `lean_ctor_get_uint32` and whose LP64 branch calls `lean_unbox`.
`SimplExpr` translates the branches before the condition, so the 32-bit call
owns `_t'1` and the LP64 call `_t'2`.

The definitions follow CompCert 3.18's output for the release-preprocessed source.
-/

namespace LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ToClight (Result)

export LeanCodegen.EmitC.ScalarClight (boolType)

/-- Object-tag identifiers projected from the shared layout package. -/
def objectTagIdentifiers
    (ids : Identifiers) : LeanObjectTagClight.Identifiers where
  objectComposite := ids.projection.objectComposite
  referenceCountField := ids.projection.referenceCountField
  scalarSizeField := ids.projection.scalarSizeField
  otherField := ids.projection.otherField
  tagField := ids.projection.tagField
  objectParameter := ids.projection.objectParameter
  isScalar := ids.isScalar
  unbox := ids.unbox
  pointerTag := ids.pointerTag
  objectTag := ids.objectTag
  unboxTemporary := ids.unboxTemporary
  pointerTagTemporary := ids.pointerTagTemporary
  isScalarTemporary := ids.isScalarTemporary

def objectType (ids : Identifiers) : Clight.CType :=
  ProjectionHeaderClight.objectType ids.projection

def objectPointerType (ids : Identifiers) : Clight.CType :=
  ProjectionHeaderClight.objectPointerType ids.projection

def unaryFunctionType
    (ids : Identifiers)
    (result : Clight.CType) : Clight.CType :=
  .function [objectPointerType ids] result
    Clight.defaultCallingConvention

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.projection.objectParameter (objectPointerType ids)

def resultArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.resultParameter (objectPointerType ids)

export LeanCodegen.EmitC.ScalarClight (zero)

def functionExpression
    (ids : Identifiers)
    (identifier : Clight.Ident)
    (result : Clight.CType) : Clight.Expr :=
  .variable identifier (unaryFunctionType ids result)

/-- The LP64 `lean_unbox` result inside `lean_unbox_uint32`. -/
def unboxTemporaryExpression (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary LeanObjectTagClight.uint64Type

def tagTemporaryExpression (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.inlineCallTemporary LeanObjectTagClight.uint8Type

def resultTemporaryExpression (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.inlineCallTemporary (objectPointerType ids)

/--
The source test `sizeof(void*) == 4` of `lean_unbox_uint32`, as CompCert
3.18 emits it: an `Esizeof` of type `size_t` compared with the `int` literal 4.
-/
def wordSizeTest : Clight.Expr :=
  .binary .equal
    (.sizeOf RuntimeHeaderClight.voidPointerType LeanObjectTagClight.uint64Type)
    (.constInt (UInt32.ofNat 4) LeanObjectTagClight.signedIntType)
    LeanObjectTagClight.signedIntType

/-- `lean_ctor_get_uint32(o, 0)`, the 32-bit branch of `lean_unbox_uint32`. -/
def unboxUInt32NarrowCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.inlineCallTemporary)
    (.variable ids.projection.uint32Get
      (ProjectionHeaderClight.getterFunctionType ids.projection LeanObjectTagClight.uint32Type))
    [objectArgument ids, zero]

/-- The 32-bit branch of `lean_unbox_uint32`, not taken on LP64. -/
def unboxUInt32NarrowBranch (ids : Identifiers) : Clight.Statement :=
  .sequence
    (unboxUInt32NarrowCall ids)
    (.return (some (.tempVariable ids.inlineCallTemporary LeanObjectTagClight.uint32Type)))

/-- `lean_unbox(o)`, the call of the LP64 branch of `lean_unbox_uint32`. -/
def unboxUInt32Call (ids : Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary)
    (functionExpression ids ids.unbox LeanObjectTagClight.uint64Type)
    [objectArgument ids]

/-- The LP64 branch of `lean_unbox_uint32`. -/
def unboxUInt32WideBranch (ids : Identifiers) : Clight.Statement :=
  .sequence
    (unboxUInt32Call ids)
    (.return (some (unboxTemporaryExpression ids)))

/--
Pinned body of `lean_unbox_uint32`, with both branches of the source
`sizeof(void*) == 4` test.
-/
def unboxUInt32Function (ids : Identifiers) : Clight.Function where
  returnType := LeanObjectTagClight.uint32Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids)
  ]
  variables := []
  temporaries := [
    (ids.secondCallTemporary, LeanObjectTagClight.uint64Type),
    (ids.inlineCallTemporary, LeanObjectTagClight.uint32Type)
  ]
  body :=
    .ifThenElse wordSizeTest
      (unboxUInt32NarrowBranch ids)
      (unboxUInt32WideBranch ids)

def resultIsOkCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.inlineCallTemporary)
    (functionExpression ids ids.pointerTag LeanObjectTagClight.uint8Type)
    [resultArgument ids]

def resultIsOkExpression (ids : Identifiers) : Clight.Expr :=
  .binary .equal (tagTemporaryExpression ids) zero LeanObjectTagClight.signedIntType

/-- Release body of `lean_io_result_is_ok`. -/
def resultIsOkFunction (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.resultParameter, objectPointerType ids)]
  variables := []
  temporaries := [(ids.inlineCallTemporary, LeanObjectTagClight.uint8Type)]
  body :=
    .sequence
      (resultIsOkCall ids)
      (.return (some (resultIsOkExpression ids)))

def objectGetFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.objectGet
    (ProjectionHeaderClight.getterFunctionType ids.projection
      (objectPointerType ids))

def resultGetValueCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.inlineCallTemporary)
    (objectGetFunctionExpression ids)
    [resultArgument ids, zero]

/--
Release body of `lean_io_result_get_value`. `NDEBUG` removes the source
assertion before Clight generation.
-/
def resultGetValueFunction (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.resultParameter, objectPointerType ids)]
  variables := []
  temporaries := [
    (ids.inlineCallTemporary, objectPointerType ids)
  ]
  body :=
    .sequence
      (resultGetValueCall ids)
      (.return (some (resultTemporaryExpression ids)))

def inlineDefinitions
    (ids : Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.unboxUInt32,
    .function (.internal (unboxUInt32Function ids))),
  (ids.resultIsOk,
    .function (.internal (resultIsOkFunction ids))),
  (ids.resultGetValue,
    .function (.internal (resultGetValueFunction ids)))
]

/--
All definitions needed by the three inline functions: the object-tag slice,
including the adapted external `lean_is_scalar` declaration, and the
projection helpers. Object-tag and projection functions share the same object
composite by construction.
-/
def definitions
    (ids : Identifiers) :
    List (Clight.Ident × Clight.GlobDef) :=
  LeanObjectTagClight.definitions (objectTagIdentifiers ids) ++
    ProjectionHeaderClight.definitions ids.projection ++
      inlineDefinitions ids

def compositeTypes
    (ids : Identifiers) : List Clight.CompositeDefinition := [
  ProjectionHeaderClight.objectComposite ids.projection,
  ProjectionHeaderClight.ctorComposite ids.projection
]

/--
One certificate for the transparent generated-main slice in a reconstructed
runtime header.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : Identifiers) : Prop where
  identifiers_eq :
    identifiers context = .ok ids
  pointerBits :
    context.target.pointerBits = 64
  leanObjectType :
    context.leanObjectType = objectType ids
  objectCompositeMember :
    ProjectionHeaderClight.objectComposite ids.projection ∈
      header.compositeTypes
  ctorCompositeMember :
    ProjectionHeaderClight.ctorComposite ids.projection ∈
      header.compositeTypes
  definitionsMember :
    ∀ definition ∈ definitions ids,
      definition ∈ header.definitions

end LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight

/-!
## Source-stage generated-main header

The exact header fixtures exported by `clightgen` are post-`SimplLocals`
Clight2 artifacts. CompCert's complete backend theorem begins one stage
earlier, with Clight1. This module reconstructs the corresponding source-stage
functions while keeping the exported functions available as independent
post-pass evidence.

Only `lean_io_result_mk_ok` has a source local in this slice. Its `result`
binding is restored to the function variable list; all other listed
temporaries were introduced by CompCert's expression lowering and remain
temporaries.
-/

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Header

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.Clight1.RestoreLiftedBindings (Binding)

/-- Clight1 form of the source inline `lean_box`. -/
def boxFunction
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Function :=
  Clight1.InitializationHeader.boxFunction context ids

/-- Clight1 form of the source inline `lean_io_result_mk_ok`. -/
def mkOkFunction
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Function :=
  Clight1.InitializationHeader.mkOkFunction context ids

/-- Clight1 form of the source inline `lean_usize_to_nat`. -/
def usizeToNatFunction
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) : Clight.Function :=
  Clight1.LiteralHeader.usizeToNatFunction
    context initializationIds ids

/-- Clight1 form of the source inline `lean_unsigned_to_nat`. -/
def unsignedToNatFunction
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) : Clight.Function :=
  Clight1.LiteralHeader.unsignedToNatFunction context ids

/-- Clight1 form of `lean_unbox`. -/
def unboxFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (LeanObjectTagClight.unboxFunction
      (InlineHeaderClight.objectTagIdentifiers ids))

/-- Clight1 form of `lean_ptr_tag`. -/
def pointerTagFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (LeanObjectTagClight.pointerTagFunction
      (InlineHeaderClight.objectTagIdentifiers ids))

/-- Clight1 form of `lean_obj_tag`. -/
def objectTagFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (LeanObjectTagClight.objectTagFunction
      (InlineHeaderClight.objectTagIdentifiers ids))

/-- Clight1 form of `lean_to_ctor`. -/
def toCtorFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (ProjectionHeaderClight.toCtorFunction ids.projection)

/-- Clight1 form of `lean_ctor_obj_cptr`. -/
def objectPointerDataFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (ProjectionHeaderClight.objectPointerDataFunction ids.projection)

/-- Clight1 form of `lean_ctor_get`. -/
def objectGetFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (ProjectionHeaderClight.objectGetFunction ids.projection)

/-- Clight1 form of `lean_unbox_uint32`. -/
def unboxUInt32Function
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (InlineHeaderClight.unboxUInt32Function ids)

/-- Clight1 form of `lean_io_result_is_ok`. -/
def resultIsOkFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (InlineHeaderClight.resultIsOkFunction ids)

/-- Clight1 form of `lean_io_result_get_value`. -/
def resultGetValueFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (InlineHeaderClight.resultGetValueFunction ids)

/--
Clight1 forms of the object-tag, projection, and generated-main inline helper
definitions. These functions have parameters but no source locals; the
adapted external `lean_is_scalar` declaration is unchanged by the
reconstruction.
-/
def inlineDefinitions
    (ids : InlineHeaderClight.Identifiers) :
    List (Clight.Ident × Clight.GlobDef) :=
  Clight1.RestoreLiftedBindings.definitionsWithoutLiftedLocals
    (InlineHeaderClight.definitions ids)

/-- The composite layout is unchanged across `SimplLocals`. -/
def compositeTypes
    (ids : InlineHeaderClight.Identifiers) :
    List Clight.CompositeDefinition :=
  InlineHeaderClight.compositeTypes ids

/-- Membership certificate for the source-stage inline helper closure. -/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : InlineHeaderClight.Identifiers) : Prop where
  identifiers_eq :
    InlineHeaderClight.identifiers context = .ok ids
  pointerBits :
    context.target.pointerBits = 64
  leanObjectType :
    context.leanObjectType = InlineHeaderClight.objectType ids
  objectCompositeMember :
    ProjectionHeaderClight.objectComposite ids.projection ∈
      header.compositeTypes
  ctorCompositeMember :
    ProjectionHeaderClight.ctorComposite ids.projection ∈
      header.compositeTypes
  definitionsMember :
    ∀ definition ∈ inlineDefinitions ids,
      definition ∈ header.definitions

end LeanCodegen.EmitC.GeneratedMain.Clight1Header

/-!
## Clight1 execution of object representation primitives

This module proves the source-stage Clight1 execution of the two transparent
object helpers used by the generated-main closure:

* `lean_unbox`;
* `lean_ptr_tag`.

Their parameters are memory-bound Clight1 variables. Function entry, body
evaluation, and local deallocation therefore use distinct memory states.

The third helper of the slice, `lean_is_scalar`, is the adapted header's
external declaration and has no Clight1 body; one call to it is
`AdaptedHeader.isScalar_steps` in any model.
-/

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Execution.ObjectTag

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain
open InlineHeaderClight

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.objectParameter
    (LeanObjectTagClight.objectPointerType
      (objectTagIdentifiers ids))

def unboxExpression (ids : Identifiers) : Clight.Expr :=
  .binary .shiftRight
    (.cast (objectArgument ids) LeanObjectTagClight.uint64Type)
    LeanObjectTagClight.one
    LeanObjectTagClight.uint64Type

def pointerTagExpression (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference (objectArgument ids)
      (LeanObjectTagClight.objectType (objectTagIdentifiers ids)))
    ids.projection.tagField
    LeanObjectTagClight.signedIntType

@[simp]
theorem unboxFunction_body (ids : Identifiers) :
    (Clight1Header.unboxFunction ids).body =
      .return (some (unboxExpression ids)) := by
  simp [Clight1Header.unboxFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    LeanObjectTagClight.unboxFunction,
    LeanObjectTagClight.unboxExpression,
    LeanObjectTagClight.objectArgument,
    LeanObjectTagClight.one,
    InlineHeaderClight.objectTagIdentifiers,
    unboxExpression, objectArgument]

@[simp]
theorem pointerTagFunction_body (ids : Identifiers) :
    (Clight1Header.pointerTagFunction ids).body =
      .return (some (pointerTagExpression ids)) := by
  simp [Clight1Header.pointerTagFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    LeanObjectTagClight.pointerTagFunction,
    LeanObjectTagClight.pointerTagExpression,
    LeanObjectTagClight.objectArgument,
    InlineHeaderClight.objectTagIdentifiers,
    pointerTagExpression, objectArgument]

/-- Source-stage execution data for `lean_unbox`. -/
structure UnboxExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue resultValue : model.Value)
    (initialMemory bodyMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  wordValue : model.Value
  shiftedValue : model.Value
  entry :
    functionEntry (Clight1Header.unboxFunction ids) [objectValue]
      initialMemory locals temps bodyMemory
  parameter :
    LocalRead model locals bodyMemory ids.projection.objectParameter
      (LeanObjectTagClight.objectPointerType
        (objectTagIdentifiers ids)) objectValue
  pointerCast :
    model.cast objectValue
        (LeanObjectTagClight.objectPointerType
          (objectTagIdentifiers ids))
        LeanObjectTagClight.uint64Type bodyMemory =
      some wordValue
  shift :
    model.binary .shiftRight wordValue LeanObjectTagClight.uint64Type
        (model.intValue (UInt32.ofNat 1))
        LeanObjectTagClight.signedIntType bodyMemory =
      some shiftedValue
  returnCast :
    model.cast shiftedValue LeanObjectTagClight.uint64Type
        LeanObjectTagClight.uint64Type bodyMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      bodyMemory finalMemory

theorem UnboxExecution.evaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      UnboxExecution model functionEntry ids objectValue resultValue
        initialMemory bodyMemory finalMemory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps
      bodyMemory (unboxExpression ids) execution.shiftedValue := by
  apply ClightSemantics.EvalExpr.binary
  · exact
      .cast execution.parameter.evaluation execution.pointerCast
  · exact .constInt
  · exact execution.shift

def UnboxExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      UnboxExecution model functionEntry ids objectValue resultValue
        initialMemory bodyMemory finalMemory) :
    UnaryReturnExecution model functionEntry
      (Clight1Header.unboxFunction ids) (unboxExpression ids)
      objectValue execution.shiftedValue resultValue
      initialMemory bodyMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

def UnboxExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      UnboxExecution model functionEntry ids objectValue resultValue
        initialMemory bodyMemory finalMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.unboxFunction ids) objectValue resultValue result
      callerLocals callerTemps initialMemory finalMemory :=
  execution.toUnaryReturn.callee
    (unboxFunction_body ids) result callerLocals callerTemps

/-- Source-stage execution data for `lean_ptr_tag`. -/
structure PointerTagExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue resultValue : model.Value)
    (initialMemory bodyMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  block : model.Block
  offset : model.Offset
  fieldDelta : model.Offset
  fieldBitfield : model.Bitfield
  loadedValue : model.Value
  entry :
    functionEntry (Clight1Header.pointerTagFunction ids) [objectValue]
      initialMemory locals temps bodyMemory
  parameter :
    LocalRead model locals bodyMemory ids.projection.objectParameter
      (LeanObjectTagClight.objectPointerType
        (objectTagIdentifiers ids)) objectValue
  pointerRepresentation :
    objectValue = model.pointerValue block offset
  structByReference :
    model.dereference
      (LeanObjectTagClight.objectType (objectTagIdentifiers ids))
      bodyMemory block offset model.fullBitfield
      (model.pointerValue block offset)
  fieldOffset :
    model.structFieldOffset ids.projection.objectComposite
        ids.projection.tagField =
      some (fieldDelta, fieldBitfield)
  fieldLoad :
    model.dereference LeanObjectTagClight.signedIntType bodyMemory block
      (model.addOffset offset fieldDelta) fieldBitfield loadedValue
  returnCast :
    model.cast loadedValue LeanObjectTagClight.signedIntType
        LeanObjectTagClight.uint8Type bodyMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      bodyMemory finalMemory

theorem PointerTagExecution.evaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      PointerTagExecution model functionEntry ids objectValue resultValue
        initialMemory bodyMemory finalMemory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps
      bodyMemory (pointerTagExpression ids) execution.loadedValue := by
  have argumentEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps
        bodyMemory (objectArgument ids)
        (model.pointerValue execution.block execution.offset) := by
    simpa [objectArgument, execution.pointerRepresentation] using
      execution.parameter.evaluation
  have dereferenceEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps
        bodyMemory
        (.dereference (objectArgument ids)
          (LeanObjectTagClight.objectType
            (objectTagIdentifiers ids)))
        (model.pointerValue execution.block execution.offset) :=
    .lvalue (.dereference argumentEvaluation)
      execution.structByReference
  exact
    .lvalue
      (.structField dereferenceEvaluation rfl execution.fieldOffset)
      execution.fieldLoad

def PointerTagExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      PointerTagExecution model functionEntry ids objectValue resultValue
        initialMemory bodyMemory finalMemory) :
    UnaryReturnExecution model functionEntry
      (Clight1Header.pointerTagFunction ids) (pointerTagExpression ids)
      objectValue execution.loadedValue resultValue
      initialMemory bodyMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

def PointerTagExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue resultValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      PointerTagExecution model functionEntry ids objectValue resultValue
        initialMemory bodyMemory finalMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.pointerTagFunction ids) objectValue resultValue result
      callerLocals callerTemps initialMemory finalMemory :=
  execution.toUnaryReturn.callee
    (pointerTagFunction_body ids) result callerLocals callerTemps

end LeanCodegen.EmitC.GeneratedMain.Clight1Execution.ObjectTag

/-!
## Clight1 execution of constructor projection helpers

This module proves the source-stage execution of the projection chain used by
`lean_io_result_get_value`:

* `lean_to_ctor`;
* `lean_ctor_obj_cptr`;
* `lean_ctor_get`.

The source parameters remain memory-bound Clight1 variables. Only the
call-result slots introduced by CompCert remain temporaries.
-/

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain

export LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight (Identifiers)

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.objectParameter
    (ProjectionHeaderClight.objectPointerType ids.projection)

def indexArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.indexParameter
    ProjectionHeaderClight.uint32Type

def toCtorExpression (ids : Identifiers) : Clight.Expr :=
  .cast (objectArgument ids)
    (ProjectionHeaderClight.ctorPointerType ids.projection)

def toCtorFunctionExpression (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.toCtorFunctionExpression ids.projection

def toCtorCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.projection.callTemporary)
    (toCtorFunctionExpression ids) [objectArgument ids]

def toCtorTemporary (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.toCtorTemporary ids.projection

def objectPointerDataReturnExpression
    (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference (toCtorTemporary ids)
      (ProjectionHeaderClight.ctorType ids.projection))
    ids.projection.objectsField
    (ProjectionHeaderClight.objectArrayType ids.projection)

def objectPointerDataFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.objectPointerDataFunctionExpression
    ids.projection

def objectPointerDataCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.projection.callTemporary)
    (objectPointerDataFunctionExpression ids) [objectArgument ids]

def objectPointerDataTemporary (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.objectPointerDataTemporary ids.projection

def indexedObjectPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add (objectPointerDataTemporary ids) (indexArgument ids)
    (ProjectionHeaderClight.objectPointerPointerType ids.projection)

def objectGetReturnExpression (ids : Identifiers) : Clight.Expr :=
  .dereference (indexedObjectPointer ids)
    (ProjectionHeaderClight.objectPointerType ids.projection)

@[simp]
theorem toCtorFunction_body (ids : Identifiers) :
    (Clight1Header.toCtorFunction ids).body =
      .return (some (toCtorExpression ids)) := by
  simp [Clight1Header.toCtorFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ProjectionHeaderClight.toCtorFunction,
    ProjectionHeaderClight.objectArgument,
    toCtorExpression, objectArgument]

@[simp]
theorem objectPointerDataFunction_body
    (ids : Identifiers)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary) :
    (Clight1Header.objectPointerDataFunction ids).body =
      .sequence (toCtorCall ids)
        (.return (some (objectPointerDataReturnExpression ids))) := by
  simp [Clight1Header.objectPointerDataFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ProjectionHeaderClight.objectPointerDataFunction,
    ProjectionHeaderClight.toCtorCall,
    ProjectionHeaderClight.toCtorFunctionExpression,
    ProjectionHeaderClight.objectArgument,
    ProjectionHeaderClight.toCtorTemporary,
    toCtorCall, toCtorFunctionExpression, objectArgument,
    objectPointerDataReturnExpression, toCtorTemporary,
    objectParameter_ne_temporary]

@[simp]
theorem objectGetFunction_body
    (ids : Identifiers)
    (objectParameter_ne_indexParameter :
      ids.projection.objectParameter ≠
        ids.projection.indexParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary)
    (indexParameter_ne_temporary :
      ids.projection.indexParameter ≠
        ids.projection.callTemporary) :
    (Clight1Header.objectGetFunction ids).body =
      .sequence (objectPointerDataCall ids)
        (.return (some (objectGetReturnExpression ids))) := by
  simp [Clight1Header.objectGetFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    ProjectionHeaderClight.objectGetFunction,
    ProjectionHeaderClight.objectPointerDataCall,
    ProjectionHeaderClight.objectPointerDataFunctionExpression,
    ProjectionHeaderClight.objectArgument,
    ProjectionHeaderClight.objectPointerDataTemporary,
    ProjectionHeaderClight.indexedObjectPointer,
    ProjectionHeaderClight.indexArgument,
    objectPointerDataCall, objectPointerDataFunctionExpression,
    objectArgument, objectGetReturnExpression, indexedObjectPointer,
    objectPointerDataTemporary, indexArgument,
    objectParameter_ne_indexParameter,
    objectParameter_ne_temporary, indexParameter_ne_temporary]

/-- Source-stage execution data for `lean_to_ctor`. -/
structure ToCtorExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue ctorValue : model.Value)
    (initialMemory bodyMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (Clight1Header.toCtorFunction ids) [objectValue]
      initialMemory locals temps bodyMemory
  parameter :
    LocalRead model locals bodyMemory
      ids.projection.objectParameter
      (ProjectionHeaderClight.objectPointerType ids.projection)
      objectValue
  pointerCast :
    model.cast objectValue
        (ProjectionHeaderClight.objectPointerType ids.projection)
        (ProjectionHeaderClight.ctorPointerType ids.projection)
        bodyMemory =
      some ctorValue
  returnCast :
    model.cast ctorValue
        (ProjectionHeaderClight.ctorPointerType ids.projection)
        (ProjectionHeaderClight.ctorPointerType ids.projection)
        bodyMemory =
      some ctorValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      bodyMemory finalMemory

theorem ToCtorExecution.evaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue ctorValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      ToCtorExecution model functionEntry ids objectValue ctorValue
        initialMemory bodyMemory finalMemory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps
      bodyMemory (toCtorExpression ids) ctorValue :=
  .cast execution.parameter.evaluation execution.pointerCast

def ToCtorExecution.toUnaryReturn
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue ctorValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      ToCtorExecution model functionEntry ids objectValue ctorValue
        initialMemory bodyMemory finalMemory) :
    UnaryReturnExecution model functionEntry
      (Clight1Header.toCtorFunction ids) (toCtorExpression ids)
      objectValue ctorValue ctorValue
      initialMemory bodyMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entry := execution.entry
  evaluation := execution.evaluation
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

def ToCtorExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue ctorValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      ToCtorExecution model functionEntry ids objectValue ctorValue
        initialMemory bodyMemory finalMemory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.toCtorFunction ids) objectValue ctorValue result
      callerLocals callerTemps initialMemory finalMemory :=
  execution.toUnaryReturn.callee (toCtorFunction_body ids)
    result callerLocals callerTemps

/-- Source-stage execution of `lean_ctor_obj_cptr`. -/
abbrev ObjectPointerDataExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue ctorValue _fieldValue resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :=
  CallReturnExecution model functionEntry
    (Clight1Header.objectPointerDataFunction ids)
    (Clight1Header.toCtorFunction ids)
    [objectValue] [objectValue] ctorValue resultValue
    ids.projection.callTemporary
    (toCtorFunctionExpression ids)
    [objectArgument ids]
    [ProjectionHeaderClight.objectPointerType ids.projection]
    (ProjectionHeaderClight.ctorPointerType ids.projection)
    (objectPointerDataReturnExpression ids)
    initialMemory bodyMemory callMemory finalMemory

def ObjectPointerDataExecution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue ctorValue fieldValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.objectPointerDataFunction ids)
        [objectValue] initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead model locals bodyMemory
        ids.projection.objectParameter
        (ProjectionHeaderClight.objectPointerType ids.projection)
        objectValue)
    (argumentCast :
      model.cast objectValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerType ids.projection)
          bodyMemory =
        some objectValue)
    (classify :
      model.classifyFunction (toCtorFunctionExpression ids).typeOf =
        some
          ([ProjectionHeaderClight.objectPointerType ids.projection],
            ProjectionHeaderClight.ctorPointerType ids.projection,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution model locals bodyMemory
        ids.projection.toCtor
        (ProjectionHeaderClight.unaryFunctionType
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.ctorPointerType ids.projection))
        (Clight1Header.toCtorFunction ids))
    (toCtor :
      RuntimeRefinement.InternalCalleeExecution model functionEntry
        (Clight1Header.toCtorFunction ids)
        objectValue ctorValue ids.projection.callTemporary
        locals temps bodyMemory callMemory)
    (field :
      ProjectionExecution.ObjectPointerDataFieldExecution model
        ids.projection locals
        (temps.set ids.projection.callTemporary ctorValue)
        callMemory ctorValue fieldValue resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    ObjectPointerDataExecution model functionEntry ids objectValue
      ctorValue fieldValue resultValue
      initialMemory bodyMemory callMemory finalMemory where
  locals := locals
  temps := temps
  entry := entry
  classify := classify
  functionValue := resolution.value
  evaluateFunction := resolution.evaluation temps
  evaluateArguments := parameter.singletonArgument argumentCast
  findFunction := resolution.findFunction
  functionType := by
    rfl
  calleeTraces := toCtor.traces
  executeCallee := fun continuation =>
    toCtor.execute (Clight1Header.objectPointerDataFunction ids)
      continuation
  returnExpressionValue := fieldValue
  returnEvaluation :=
    field.evaluation (by
      simp [ClightSemantics.TempEnvironment.set])
  returnCast := field.returnCast
  freeLocals := freeLocals

def ObjectPointerDataExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue ctorValue fieldValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      ObjectPointerDataExecution model functionEntry ids objectValue
        ctorValue fieldValue resultValue
        initialMemory bodyMemory callMemory finalMemory)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.objectPointerDataFunction ids)
      objectValue resultValue result callerLocals callerTemps
      initialMemory finalMemory :=
  CallReturnExecution.callee execution
    (objectPointerDataFunction_body ids
      objectParameter_ne_temporary)
    result callerLocals callerTemps

/-- The exact source-stage indexed object-pointer read. -/
structure ObjectReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (dataPointerValue indexValue loadedValue : model.Value) : Type where
  resultBlock : model.Block
  resultOffset : model.Offset
  indexParameter :
    LocalRead model locals memory ids.projection.indexParameter
      ProjectionHeaderClight.uint32Type indexValue
  pointerAddition :
    model.binary .add dataPointerValue
        (ProjectionHeaderClight.objectPointerPointerType
          ids.projection)
        indexValue ProjectionHeaderClight.uint32Type memory =
      some (model.pointerValue resultBlock resultOffset)
  load :
    model.dereference
      (ProjectionHeaderClight.objectPointerType ids.projection)
      memory resultBlock resultOffset model.fullBitfield loadedValue

theorem ObjectReadExecution.evaluation
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {dataPointerValue indexValue loadedValue : model.Value}
    (execution :
      ObjectReadExecution model ids locals temps memory
        dataPointerValue indexValue loadedValue) :
    ClightSemantics.EvalExpr model locals
      (temps.set ids.projection.callTemporary dataPointerValue)
      memory (objectGetReturnExpression ids) loadedValue := by
  have dataEvaluation :
      ClightSemantics.EvalExpr model locals
        (temps.set ids.projection.callTemporary dataPointerValue)
        memory (objectPointerDataTemporary ids) dataPointerValue :=
    .temp (by simp [ClightSemantics.TempEnvironment.set])
  have pointerEvaluation :
      ClightSemantics.EvalExpr model locals
        (temps.set ids.projection.callTemporary dataPointerValue)
        memory (indexedObjectPointer ids)
        (model.pointerValue execution.resultBlock
          execution.resultOffset) :=
    .binary dataEvaluation execution.indexParameter.evaluation
      execution.pointerAddition
  exact
    .lvalue (.dereference pointerEvaluation) execution.load

/-- Source-stage execution of `lean_ctor_get`. -/
abbrev ObjectGetExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue indexValue dataPointerValue _loadedValue
      resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :=
  BinaryCallReturnExecution model functionEntry
    (Clight1Header.objectGetFunction ids)
    (Clight1Header.objectPointerDataFunction ids)
    objectValue indexValue [objectValue] dataPointerValue resultValue
    ids.projection.callTemporary
    (objectPointerDataFunctionExpression ids)
    [objectArgument ids]
    [ProjectionHeaderClight.objectPointerType ids.projection]
    (ProjectionHeaderClight.objectPointerPointerType ids.projection)
    (objectGetReturnExpression ids)
    initialMemory bodyMemory callMemory finalMemory

def ObjectGetExecution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue indexValue dataPointerValue loadedValue
      resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.objectGetFunction ids)
        [objectValue, indexValue]
        initialMemory locals temps bodyMemory)
    (objectParameter :
      LocalRead model locals bodyMemory
        ids.projection.objectParameter
        (ProjectionHeaderClight.objectPointerType ids.projection)
        objectValue)
    (argumentCast :
      model.cast objectValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerType ids.projection)
          bodyMemory =
        some objectValue)
    (classify :
      model.classifyFunction
          (objectPointerDataFunctionExpression ids).typeOf =
        some
          ([ProjectionHeaderClight.objectPointerType ids.projection],
            ProjectionHeaderClight.objectPointerPointerType
              ids.projection,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution model locals bodyMemory
        ids.projection.objectPointerData
        (ProjectionHeaderClight.unaryFunctionType
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerPointerType
            ids.projection))
        (Clight1Header.objectPointerDataFunction ids))
    (objectPointerData :
      RuntimeRefinement.InternalCalleeExecution model functionEntry
        (Clight1Header.objectPointerDataFunction ids)
        objectValue dataPointerValue ids.projection.callTemporary
        locals temps bodyMemory callMemory)
    (read :
      ObjectReadExecution model ids locals temps callMemory
        dataPointerValue indexValue loadedValue)
    (returnCast :
      model.cast loadedValue
          (ProjectionHeaderClight.objectPointerType ids.projection)
          (ProjectionHeaderClight.objectPointerType ids.projection)
          callMemory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    ObjectGetExecution model functionEntry ids objectValue indexValue
      dataPointerValue loadedValue resultValue
      initialMemory bodyMemory callMemory finalMemory where
  locals := locals
  temps := temps
  entry := entry
  classify := classify
  functionValue := resolution.value
  evaluateFunction := resolution.evaluation temps
  evaluateArguments := objectParameter.singletonArgument argumentCast
  findFunction := resolution.findFunction
  functionType := by
    rfl
  calleeTraces := objectPointerData.traces
  executeCallee := fun continuation =>
    objectPointerData.execute (Clight1Header.objectGetFunction ids)
      continuation
  returnExpressionValue := loadedValue
  returnEvaluation := read.evaluation
  returnCast := returnCast
  freeLocals := freeLocals

def ObjectGetExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue indexValue dataPointerValue loadedValue
      resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      ObjectGetExecution model functionEntry ids objectValue indexValue
        dataPointerValue loadedValue resultValue
        initialMemory bodyMemory callMemory finalMemory)
    (objectParameter_ne_indexParameter :
      ids.projection.objectParameter ≠
        ids.projection.indexParameter)
    (objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary)
    (indexParameter_ne_temporary :
      ids.projection.indexParameter ≠
        ids.projection.callTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    BinaryInternalCalleeExecution model functionEntry
      (Clight1Header.objectGetFunction ids)
      objectValue indexValue resultValue result
      callerLocals callerTemps initialMemory finalMemory :=
  BinaryCallReturnExecution.callee execution
    (objectGetFunction_body ids
      objectParameter_ne_indexParameter
      objectParameter_ne_temporary
      indexParameter_ne_temporary)
    result callerLocals callerTemps

end LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection

/-!
## Clight1 execution of generated-main inline wrappers

This module proves the source-stage execution of the transparent unary
wrappers used directly by generated `main`. Their parameters are Clight1
memory variables, while call results remain compiler temporaries.
-/

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution
open LeanCodegen.EmitC.GeneratedMain

export LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight (Identifiers)

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.objectParameter
    (InlineHeaderClight.objectPointerType ids)

def resultArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.resultParameter
    (InlineHeaderClight.objectPointerType ids)

/-- The 32-bit branch call of `lean_unbox_uint32`, not taken on LP64. -/
def unboxUInt32NarrowCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.inlineCallTemporary)
    (.variable ids.projection.uint32Get
      (ProjectionHeaderClight.getterFunctionType ids.projection
        LeanObjectTagClight.uint32Type))
    [objectArgument ids, InlineHeaderClight.zero]

/-- The LP64 branch call `lean_unbox(o)` of `lean_unbox_uint32`. -/
def unboxUInt32Call (ids : Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary)
    (InlineHeaderClight.functionExpression
      ids ids.unbox LeanObjectTagClight.uint64Type)
    [objectArgument ids]

/-- The Clight1 body of `lean_unbox_uint32`. -/
def unboxUInt32Body (ids : Identifiers) : Clight.Statement :=
  .ifThenElse InlineHeaderClight.wordSizeTest
    (.sequence (unboxUInt32NarrowCall ids)
      (.return
        (some
          (.tempVariable ids.inlineCallTemporary
            LeanObjectTagClight.uint32Type))))
    (.sequence (unboxUInt32Call ids)
      (.return (some (InlineHeaderClight.unboxTemporaryExpression ids))))

def resultIsOkCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.inlineCallTemporary)
    (InlineHeaderClight.functionExpression
      ids ids.pointerTag LeanObjectTagClight.uint8Type)
    [resultArgument ids]

def resultGetValueCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.inlineCallTemporary)
    (InlineHeaderClight.objectGetFunctionExpression ids)
    [resultArgument ids, InlineHeaderClight.zero]

@[simp]
theorem unboxUInt32Function_body
    (ids : Identifiers)
    (parameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.inlineCallTemporary)
    (parameter_ne_secondTemporary :
      ids.projection.objectParameter ≠ ids.secondCallTemporary) :
    (Clight1Header.unboxUInt32Function ids).body =
      unboxUInt32Body ids := by
  simp [Clight1Header.unboxUInt32Function,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    InlineHeaderClight.unboxUInt32Function,
    InlineHeaderClight.wordSizeTest,
    InlineHeaderClight.unboxUInt32NarrowBranch,
    InlineHeaderClight.unboxUInt32NarrowCall,
    InlineHeaderClight.unboxUInt32WideBranch,
    InlineHeaderClight.unboxUInt32Call,
    InlineHeaderClight.functionExpression,
    InlineHeaderClight.objectArgument,
    InlineHeaderClight.zero,
    InlineHeaderClight.unboxTemporaryExpression,
    unboxUInt32Body, unboxUInt32NarrowCall, unboxUInt32Call,
    objectArgument, parameter_ne_temporary, parameter_ne_secondTemporary]

@[simp]
theorem resultIsOkFunction_body
    (ids : Identifiers)
    (parameter_ne_temporary :
      ids.resultParameter ≠ ids.inlineCallTemporary) :
    (Clight1Header.resultIsOkFunction ids).body =
      .sequence (resultIsOkCall ids)
        (.return
          (some (InlineHeaderClight.resultIsOkExpression ids))) := by
  simp [Clight1Header.resultIsOkFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    InlineHeaderClight.resultIsOkFunction,
    InlineHeaderClight.resultIsOkCall,
    InlineHeaderClight.functionExpression,
    InlineHeaderClight.resultArgument,
    InlineHeaderClight.resultIsOkExpression,
    InlineHeaderClight.tagTemporaryExpression,
    InlineHeaderClight.zero,
    resultIsOkCall, resultArgument, parameter_ne_temporary]

@[simp]
theorem resultGetValueFunction_body
    (ids : Identifiers)
    (parameter_ne_temporary :
      ids.resultParameter ≠ ids.inlineCallTemporary) :
    (Clight1Header.resultGetValueFunction ids).body =
      .sequence (resultGetValueCall ids)
        (.return
          (some
            (InlineHeaderClight.resultTemporaryExpression ids))) := by
  simp [Clight1Header.resultGetValueFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    InlineHeaderClight.resultGetValueFunction,
    InlineHeaderClight.resultGetValueCall,
    InlineHeaderClight.objectGetFunctionExpression,
    InlineHeaderClight.resultArgument,
    InlineHeaderClight.resultTemporaryExpression,
    InlineHeaderClight.zero,
    resultGetValueCall, resultArgument, parameter_ne_temporary]

/--
Source-stage execution of `lean_unbox_uint32`: the word-size test
evaluates to false, and the LP64 branch calls `lean_unbox` into
`secondCallTemporary` and returns it.
-/
structure UnboxUInt32Execution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue unboxedValue resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :
    Type where
  call :
    CallReturnExecution model functionEntry
      (Clight1Header.unboxUInt32Function ids)
      (Clight1Header.unboxFunction ids)
      [objectValue] [objectValue] unboxedValue resultValue
      ids.secondCallTemporary
      (InlineHeaderClight.functionExpression
        ids ids.unbox LeanObjectTagClight.uint64Type)
      [objectArgument ids]
      [InlineHeaderClight.objectPointerType ids]
      LeanObjectTagClight.uint64Type
      (InlineHeaderClight.unboxTemporaryExpression ids)
      initialMemory bodyMemory callMemory finalMemory
  wordSizeValue : model.Value
  evaluateWordSizeTest :
    ClightSemantics.EvalExpr model call.locals call.temps bodyMemory
      InlineHeaderClight.wordSizeTest wordSizeValue
  wordSizeTestFalse :
    model.boolValue wordSizeValue
        InlineHeaderClight.wordSizeTest.typeOf bodyMemory =
      some false

def UnboxUInt32Execution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue unboxedValue resultValue wordSizeValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.unboxUInt32Function ids)
        [objectValue] initialMemory locals temps bodyMemory)
    (wordSizeComparison :
      model.binary .equal
          (model.sizeValue
            (model.sizeOf RuntimeHeaderClight.voidPointerType))
          LeanObjectTagClight.uint64Type
          (model.intValue (UInt32.ofNat 4))
          LeanObjectTagClight.signedIntType bodyMemory =
        some wordSizeValue)
    (wordSizeTestFalse :
      model.boolValue wordSizeValue LeanObjectTagClight.signedIntType
          bodyMemory =
        some false)
    (parameter :
      LocalRead model locals bodyMemory ids.projection.objectParameter
        (InlineHeaderClight.objectPointerType ids) objectValue)
    (argumentCast :
      model.cast objectValue (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) bodyMemory =
        some objectValue)
    (classify :
      model.classifyFunction
          (InlineHeaderClight.functionExpression
            ids ids.unbox LeanObjectTagClight.uint64Type).typeOf =
        some
          ([InlineHeaderClight.objectPointerType ids],
            LeanObjectTagClight.uint64Type,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution model locals bodyMemory ids.unbox
        (InlineHeaderClight.unaryFunctionType
          ids LeanObjectTagClight.uint64Type)
        (Clight1Header.unboxFunction ids))
    (unbox :
      RuntimeRefinement.InternalCalleeExecution model functionEntry
        (Clight1Header.unboxFunction ids)
        objectValue unboxedValue ids.secondCallTemporary locals temps
        bodyMemory callMemory)
    (returnCast :
      model.cast unboxedValue LeanObjectTagClight.uint64Type
          LeanObjectTagClight.uint32Type callMemory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    UnboxUInt32Execution model functionEntry ids objectValue unboxedValue
      resultValue initialMemory bodyMemory callMemory finalMemory where
  call := {
    locals := locals
    temps := temps
    entry := entry
    classify := classify
    functionValue := resolution.value
    evaluateFunction := resolution.evaluation temps
    evaluateArguments := parameter.singletonArgument argumentCast
    findFunction := resolution.findFunction
    functionType := by
      rfl
    calleeTraces := unbox.traces
    executeCallee := fun continuation =>
      unbox.execute (Clight1Header.unboxUInt32Function ids) continuation
    returnExpressionValue := unboxedValue
    returnEvaluation :=
      .temp (by simp [ClightSemantics.TempEnvironment.set])
    returnCast := returnCast
    freeLocals := freeLocals
  }
  wordSizeValue := wordSizeValue
  evaluateWordSizeTest := .binary .sizeOf .constInt wordSizeComparison
  wordSizeTestFalse := wordSizeTestFalse

/-- The word-size test step followed by the call-return trace. -/
def UnboxUInt32Execution.traces
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue unboxedValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      UnboxUInt32Execution model functionEntry ids objectValue
        unboxedValue resultValue initialMemory bodyMemory callMemory
        finalMemory) :
    List model.Trace :=
  model.emptyTrace :: execution.call.traces

theorem UnboxUInt32Execution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue unboxedValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      UnboxUInt32Execution model functionEntry ids objectValue
        unboxedValue resultValue initialMemory bodyMemory callMemory
        finalMemory)
    (body :
      (Clight1Header.unboxUInt32Function ids).body = unboxUInt32Body ids)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (Clight1Header.unboxUInt32Function ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      execution.traces
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  rw [unboxUInt32Body] at body
  clight_steps [execution.call.entry, body,
    execution.evaluateWordSizeTest, execution.wordSizeTestFalse,
    execution.call.classify, execution.call.evaluateFunction,
    execution.call.evaluateArguments, execution.call.findFunction,
    execution.call.functionType, execution.call.executeCallee,
    execution.call.returnEvaluation, execution.call.returnCast,
    execution.call.freeLocals]

def UnboxUInt32Execution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue unboxedValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      UnboxUInt32Execution model functionEntry ids objectValue
        unboxedValue resultValue initialMemory bodyMemory callMemory
        finalMemory)
    (parameter_ne_temporary :
      ids.projection.objectParameter ≠ ids.inlineCallTemporary)
    (parameter_ne_secondTemporary :
      ids.projection.objectParameter ≠ ids.secondCallTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.unboxUInt32Function ids) objectValue resultValue
      result callerLocals callerTemps initialMemory finalMemory where
  traces := execution.traces
  execute := fun caller continuation =>
    execution.steps
      (unboxUInt32Function_body ids parameter_ne_temporary
        parameter_ne_secondTemporary)
      caller result callerLocals callerTemps continuation

abbrev ResultIsOkExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (resultObject tagValue _comparisonValue resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :=
  CallReturnExecution model functionEntry
    (Clight1Header.resultIsOkFunction ids)
    (Clight1Header.pointerTagFunction ids)
    [resultObject] [resultObject] tagValue resultValue
    ids.inlineCallTemporary
    (InlineHeaderClight.functionExpression
      ids ids.pointerTag LeanObjectTagClight.uint8Type)
    [resultArgument ids]
    [InlineHeaderClight.objectPointerType ids]
    LeanObjectTagClight.uint8Type
    (InlineHeaderClight.resultIsOkExpression ids)
    initialMemory bodyMemory callMemory finalMemory

def ResultIsOkExecution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {resultObject tagValue comparisonValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.resultIsOkFunction ids)
        [resultObject] initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead model locals bodyMemory ids.resultParameter
        (InlineHeaderClight.objectPointerType ids) resultObject)
    (argumentCast :
      model.cast resultObject
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) bodyMemory =
        some resultObject)
    (classify :
      model.classifyFunction
          (InlineHeaderClight.functionExpression
            ids ids.pointerTag LeanObjectTagClight.uint8Type).typeOf =
        some
          ([InlineHeaderClight.objectPointerType ids],
            LeanObjectTagClight.uint8Type,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution model locals bodyMemory ids.pointerTag
        (InlineHeaderClight.unaryFunctionType
          ids LeanObjectTagClight.uint8Type)
        (Clight1Header.pointerTagFunction ids))
    (pointerTag :
      RuntimeRefinement.InternalCalleeExecution model functionEntry
        (Clight1Header.pointerTagFunction ids)
        resultObject tagValue ids.inlineCallTemporary locals temps
        bodyMemory callMemory)
    (comparison :
      model.binary .equal tagValue LeanObjectTagClight.uint8Type
          (model.intValue (UInt32.ofNat 0))
          LeanObjectTagClight.signedIntType callMemory =
        some comparisonValue)
    (returnCast :
      model.cast comparisonValue LeanObjectTagClight.signedIntType
          InlineHeaderClight.boolType callMemory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    ResultIsOkExecution model functionEntry ids resultObject tagValue
      comparisonValue resultValue initialMemory bodyMemory callMemory
      finalMemory where
  locals := locals
  temps := temps
  entry := entry
  classify := classify
  functionValue := resolution.value
  evaluateFunction := resolution.evaluation temps
  evaluateArguments := parameter.singletonArgument argumentCast
  findFunction := resolution.findFunction
  functionType := by
    rfl
  calleeTraces := pointerTag.traces
  executeCallee := fun continuation =>
    pointerTag.execute (Clight1Header.resultIsOkFunction ids)
      continuation
  returnExpressionValue := comparisonValue
  returnEvaluation :=
    .binary
      (.temp (by simp [ClightSemantics.TempEnvironment.set]))
      .constInt comparison
  returnCast := returnCast
  freeLocals := freeLocals

def ResultIsOkExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {resultObject tagValue comparisonValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      ResultIsOkExecution model functionEntry ids resultObject tagValue
        comparisonValue resultValue initialMemory bodyMemory callMemory
        finalMemory)
    (parameter_ne_temporary :
      ids.resultParameter ≠ ids.inlineCallTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.resultIsOkFunction ids) resultObject resultValue
      result callerLocals callerTemps initialMemory finalMemory :=
  CallReturnExecution.callee execution
    (resultIsOkFunction_body ids parameter_ne_temporary)
    result callerLocals callerTemps

/-- Source-stage execution of `lean_io_result_get_value`. -/
abbrev ResultGetValueExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (resultObject indexValue payloadValue resultValue : model.Value)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) :=
  CallReturnExecution model functionEntry
    (Clight1Header.resultGetValueFunction ids)
    (Clight1Header.objectGetFunction ids)
    [resultObject] [resultObject, indexValue] payloadValue resultValue
    ids.inlineCallTemporary
    (InlineHeaderClight.objectGetFunctionExpression ids)
    [resultArgument ids, InlineHeaderClight.zero]
    [InlineHeaderClight.objectPointerType ids,
      LeanObjectTagClight.uint32Type]
    (InlineHeaderClight.objectPointerType ids)
    (InlineHeaderClight.resultTemporaryExpression ids)
    initialMemory bodyMemory callMemory finalMemory

def ResultGetValueExecution.of
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {resultObject indexValue payloadValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (entry :
      functionEntry (Clight1Header.resultGetValueFunction ids)
        [resultObject] initialMemory locals temps bodyMemory)
    (parameter :
      LocalRead model locals bodyMemory ids.resultParameter
        (InlineHeaderClight.objectPointerType ids) resultObject)
    (argumentCast :
      model.cast resultObject
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) bodyMemory =
        some resultObject)
    (zeroCast :
      model.cast (model.intValue (UInt32.ofNat 0))
          LeanObjectTagClight.signedIntType
          LeanObjectTagClight.uint32Type bodyMemory =
        some indexValue)
    (classify :
      model.classifyFunction
          (InlineHeaderClight.objectGetFunctionExpression ids).typeOf =
        some
          ([InlineHeaderClight.objectPointerType ids,
              LeanObjectTagClight.uint32Type],
            InlineHeaderClight.objectPointerType ids,
            Clight.defaultCallingConvention))
    (resolution :
      InternalFunctionResolution model locals bodyMemory
        ids.projection.objectGet
        (ProjectionHeaderClight.getterFunctionType ids.projection
          (InlineHeaderClight.objectPointerType ids))
        (Clight1Header.objectGetFunction ids))
    (objectGet :
      BinaryInternalCalleeExecution model functionEntry
        (Clight1Header.objectGetFunction ids)
        resultObject indexValue payloadValue ids.inlineCallTemporary
        locals temps bodyMemory callMemory)
    (returnCast :
      model.cast payloadValue
          (InlineHeaderClight.objectPointerType ids)
          (InlineHeaderClight.objectPointerType ids) callMemory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        callMemory finalMemory) :
    ResultGetValueExecution model functionEntry ids resultObject
      indexValue payloadValue resultValue
      initialMemory bodyMemory callMemory finalMemory where
  locals := locals
  temps := temps
  entry := entry
  classify := classify
  functionValue := resolution.value
  evaluateFunction := resolution.evaluation temps
  evaluateArguments :=
    .cons parameter.evaluation argumentCast
      (.cons .constInt zeroCast .nil)
  findFunction := resolution.findFunction
  functionType := by
    rfl
  calleeTraces := objectGet.traces
  executeCallee := fun continuation =>
    objectGet.execute (Clight1Header.resultGetValueFunction ids)
      continuation
  returnExpressionValue := payloadValue
  returnEvaluation :=
    .temp (by simp [ClightSemantics.TempEnvironment.set])
  returnCast := returnCast
  freeLocals := freeLocals

def ResultGetValueExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {resultObject indexValue payloadValue resultValue : model.Value}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      ResultGetValueExecution model functionEntry ids resultObject
        indexValue payloadValue resultValue
        initialMemory bodyMemory callMemory finalMemory)
    (parameter_ne_temporary :
      ids.resultParameter ≠ ids.inlineCallTemporary)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (Clight1Header.resultGetValueFunction ids)
      resultObject resultValue result callerLocals callerTemps
      initialMemory finalMemory :=
  CallReturnExecution.callee execution
    (resultGetValueFunction_body ids parameter_ne_temporary)
    result callerLocals callerTemps

end LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline

/-!
## Source-stage runtime header with transparent generated-main helpers

This module is the duplicate-free replacement runtime-header constructor for
the exact generated-main proof. Four names previously represented by external
declarations are supplied here by their pinned static-inline bodies:

* `lean_unbox`
* `lean_unbox_uint32`
* `lean_io_result_is_ok`
* `lean_io_result_get_value`

The remaining declarations retain the runtime boundary from
`RuntimeHeaderClight`. Internal bodies are reconstructed at the Clight1 stage
accepted by CompCert's complete backend theorem. The independently exported
post-`SimplLocals` Clight2 fixtures remain in their component modules.

The header is the `-DLEAN_COMPCERT` adaptation, so the object-tag slice
carries `lean_is_scalar` as the external declaration `AdaptedHeader.isScalar`
rather than as a static-inline body. Being an `extern` declaration, it is a
public name of the program.
-/

namespace LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

export LeanCodegen.EmitC.ToClight (Result)

/-- Header implementations supplied by the transparent inline slice. -/
def transparentNames : List String := [
  "lean_unbox",
  "lean_unbox_uint32",
  "lean_io_result_is_ok",
  "lean_io_result_get_value"
]

section ByteComparisons

attribute [local instance high] Utf8.decEq

def isTransparentName (name : String) : Bool :=
  transparentNames.contains name

end ByteComparisons

/-- `isTransparentName` with the default string equality: its membership test by bytes is `List.contains`. -/
theorem isTransparentName_eq (name : String) :
    isTransparentName name = transparentNames.contains name := by
  rw [isTransparentName, Utf8.beq_eq]

/--
Runtime declarations after removing names supplied by internal bodies: the entries of
`RuntimeHeaderClight.externalSpecs context`, in their order, whose names are not in `transparentNames`. The
list is a literal that `entries_except%` generates from the table when this definition is elaborated, marking an
entry by `isTransparentName` of its name at `LP64ClightContext.context` (no name depends on the context), so
evaluating it unfolds the kept entries of the table only and compares no names. `externalSpecs_eq_filter` is the
equation with the filter of the table by `isTransparentName`, at every context.
-/
def externalSpecs
    (context : ToClight.Context) :
    List RuntimeHeaderClight.ExternalSpec :=
  entries_except%
    ((RuntimeHeaderClight.externalSpecs LP64ClightContext.context).map fun specification =>
      isTransparentName specification.name)
    (RuntimeHeaderClight.externalSpecs context)

/-- `externalSpecs` is `RuntimeHeaderClight.externalSpecs` without the entries whose names are transparent. -/
theorem externalSpecs_eq_filter
    (context : ToClight.Context) :
    externalSpecs context =
      (RuntimeHeaderClight.externalSpecs context).filter fun specification =>
        !isTransparentName specification.name :=
  rfl

/-- A runtime declaration whose name is not transparent is a member of `externalSpecs`. -/
theorem mem_externalSpecs
    {context : ToClight.Context}
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member : specification ∈ RuntimeHeaderClight.externalSpecs context)
    (transparent : isTransparentName specification.name = false) :
    specification ∈ externalSpecs context := by
  rw [externalSpecs_eq_filter]
  exact List.mem_filter.mpr ⟨member, by simp [transparent]⟩

/-- `externalSpecs` followed by the imported initialization functions
(`RuntimeHeaderClight.importedInitializationSpecs`). -/
def externalSpecsWithInitializers
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    List RuntimeHeaderClight.ExternalSpec :=
  externalSpecs context ++
    RuntimeHeaderClight.importedInitializationSpecs context importedInitializationFunctions

/-- `externalSpecsWithInitializers` with the default string equality: its duplicate removal by bytes is
`List.eraseDups`. -/
theorem externalSpecsWithInitializers_eq
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    externalSpecsWithInitializers context importedInitializationFunctions =
      externalSpecs context ++
        importedInitializationFunctions.eraseDups.map
          (RuntimeHeaderClight.importedInitializationSpec context) := by
  rw [externalSpecsWithInitializers, RuntimeHeaderClight.importedInitializationSpecs_eq]

/--
Construct the exact runtime header with the generated-main inline dependency
closure represented by internal Clight functions.
-/
def build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    Result Program.HeaderBoundary := do
  let onceCellIds ← OnceCellClight.identifiers context
  let initializationIds ← RuntimeHeaderClight.identifiers context
  let literalIds ← LiteralInlineClight.identifiers context
  let inlineIds ← InlineHeaderClight.identifiers context
  let externalDefinitions ←
    (externalSpecsWithInitializers
      context importedInitializationFunctions).mapM
        (RuntimeHeaderClight.lowerExternal context)
  let definitions := [
    (initializationIds.box,
      .function (.internal
        (Clight1Header.boxFunction context initializationIds))),
    (initializationIds.mkOk,
      .function (.internal
        (Clight1Header.mkOkFunction
          context initializationIds))),
    (literalIds.usizeToNat,
      .function (.internal
        (Clight1Header.usizeToNatFunction
          context initializationIds literalIds))),
    (literalIds.unsignedToNat,
      .function (.internal
        (Clight1Header.unsignedToNatFunction context literalIds))),
    (initializationIds.allocCtor,
      .function
        (InitializationHeaderClight.allocCtorFundef context)),
    (initializationIds.ctorSet,
      .function
        (InitializationHeaderClight.ctorSetFundef context))
  ] ++ Clight1Header.inlineDefinitions inlineIds ++
    externalDefinitions
  pure {
    compositeTypes :=
      Clight1Header.compositeTypes inlineIds ++
        [OnceCellClight.composite onceCellIds]
    definitions
    publicInDefinitionOrder :=
      [initializationIds.allocCtor, initializationIds.ctorSet,
        inlineIds.isScalar] ++
        externalDefinitions.map Prod.fst
  }

set_option hygiene false in
/--
`header_compositeTypes_eq` declares, in the current namespace, `build_compositeTypes_eq`: a
successful `build` exposes the three-composite layout list
`Clight1Header.compositeTypes inlineIds ++ [OnceCellClight.composite onceCellIds]`. This header,
`DataRuntimeHeaderClight` and `DataSetterRuntimeHeaderClight` run it.
-/
macro "header_compositeTypes_eq" : command => `(
  /-- Successful construction exposes the exact three-composite layout list. -/
  theorem build_compositeTypes_eq
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (onceCellIds : OnceCellClight.Identifiers)
      (inlineIds : InlineHeaderClight.Identifiers)
      (onceCellIdentifiers_eq :
        OnceCellClight.identifiers context = .ok onceCellIds)
      (inlineIdentifiers_eq :
        InlineHeaderClight.identifiers context = .ok inlineIds)
      (built :
        build context importedInitializationFunctions = .ok header) :
      header.compositeTypes =
        Clight1Header.compositeTypes inlineIds ++
          [OnceCellClight.composite onceCellIds] := by
    lowering_cases built
      [build, onceCellIdentifiers_eq, inlineIdentifiers_eq]
    subst built
    rfl)

header_compositeTypes_eq

/--
Successful construction retains the complete transparent generated-main
header slice.
-/
theorem inlineBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (ids : InlineHeaderClight.Identifiers)
    (identifiers_eq :
      InlineHeaderClight.identifiers context = .ok ids)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType ids)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Clight1Header.HeaderBoundaryCertificate context header ids := by
  lowering_cases built [build, identifiers_eq] with _ _ _ _
  subst built
  exact {
    identifiers_eq
    pointerBits
    leanObjectType
    objectCompositeMember := by
      simp [Clight1Header.compositeTypes,
        InlineHeaderClight.compositeTypes]
    ctorCompositeMember := by
      simp [Clight1Header.compositeTypes,
        InlineHeaderClight.compositeTypes]
    definitionsMember := by
      intro definition member
      simp only [List.mem_append]
      exact Or.inl (Or.inr member)
  }

end LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.GeneratedMain.Clight1Header.inlineDefinitions
  LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight.definitions
  LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight.inlineDefinitions
  LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight.objectPointerType
