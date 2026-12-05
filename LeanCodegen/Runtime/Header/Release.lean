/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Basic
import LeanCodegen.Runtime.Header.Projection

/-!
# Constructor-field release

The Clight of the helpers used by `lean_ctor_release`, their executions (field
operations first, then the release loop), and the resolution of every call target,
including the adapted external `lean_is_scalar`.
-/

/-!
## Pinned Clight shape of constructor-field release

This module records the CompCert 3.18 Clight generated from the release
preprocessed Lean 4.35.0 definitions used by `lean_ctor_release`, with the
header compiled under `-DLEAN_COMPCERT`:

* `lean_internal_get_rc`
* `lean_internal_sub_rc`
* `lean_dec_ref`
* `lean_dec`
* `lean_ctor_release`

`lean_dec` tests its argument with `lean_is_scalar`, which the adapted header
only declares, so it is the external `AdaptedHeader.isScalar`; the unadapted
body would mask a pointer and has no CompCert result on a heap child.
The cold reference-count path also remains an external runtime
declaration. The projection helpers and `lean_box` are reused from their
independently checked header modules. The frontend output these
definitions follow is generated with `-DLEAN_COMPCERT`, so it declares `lean_is_scalar` as this
external.

Lean 4.35 reads and decrements `m_rc` through `lean_internal_get_rc` and
`lean_internal_sub_rc`. `LEAN_TSAN` is not defined outside ThreadSanitizer
builds, so the two helpers are the plain field load and the plain
`o->m_rc -= sub` update. `lean_dec_ref` reads the count twice, once for each
test. CompCert's `SimplExpr` translates both branches of an `if` before its
condition, so the inner `!= 0` test owns the first fresh temporary and the
outer `> 1` test the second.
-/

namespace LeanCodegen.EmitC.CtorReleaseHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarClight (signedIntType uint8Type uint32Type uint64Type)

def objectType (ids : Identifiers) : Clight.CType :=
  ProjectionHeaderClight.objectType ids.projection

def objectPointerPointerType (ids : Identifiers) : Clight.CType :=
  ProjectionHeaderClight.objectPointerPointerType ids.projection

def indexArgument (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.indexArgument ids.projection

def referenceCount (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference (objectArgument ids) (objectType ids))
    ids.projection.referenceCountField signedIntType

export LeanCodegen.EmitC.ScalarClight (zero one)

def boxFunctionType (ids : Identifiers) : Clight.CType :=
  .function [uint64Type] (objectPointerType ids)
    Clight.defaultCallingConvention

/-- The adapted header's out-of-line `lean_is_scalar` declaration. -/
def isScalarFundef (ids : Identifiers) : Clight.Fundef :=
  AdaptedHeader.isScalarFundef (objectPointerType ids)

def decRefColdFundef
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Fundef :=
  .external
    (ToClight.externalFunction context "lean_dec_ref_cold"
      (ToClight.externalSignature [objectPointerType ids] .void
        Clight.defaultCallingConvention))
    [objectPointerType ids] .void Clight.defaultCallingConvention

def decRefColdFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.decRefCold (unaryFunctionType ids .void)

def decRefColdCall (ids : Identifiers) : Clight.Statement :=
  .call none (decRefColdFunctionExpression ids) [objectArgument ids]

def getRcFunctionType (ids : Identifiers) : Clight.CType :=
  unaryFunctionType ids signedIntType

/-- `lean_internal_get_rc` outside ThreadSanitizer builds: `return o->m_rc;`. -/
def getRcFunction (ids : Identifiers) : Clight.Function where
  returnType := signedIntType
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids)
  ]
  variables := []
  temporaries := []
  body := .return (some (referenceCount ids))

def getRcFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.getRc (getRcFunctionType ids)

/-- One count read of `lean_dec_ref`, stored in `result`. -/
def getRcCall
    (ids : Identifiers)
    (result : Clight.Ident) : Clight.Statement :=
  .call (some result) (getRcFunctionExpression ids) [objectArgument ids]

def subRcFunctionType (ids : Identifiers) : Clight.CType :=
  .function [objectPointerType ids, signedIntType] .void
    Clight.defaultCallingConvention

def subtrahendArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.subParameter signedIntType

/-- The compound assignment `o->m_rc -= sub` after `SimplExpr`. -/
def subtractReferenceCount (ids : Identifiers) : Clight.Statement :=
  .assign (referenceCount ids)
    (.binary .sub (referenceCount ids) (subtrahendArgument ids)
      signedIntType)

/-- `lean_internal_sub_rc` outside ThreadSanitizer builds. -/
def subRcFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids),
    (ids.subParameter, signedIntType)
  ]
  variables := []
  temporaries := []
  body := subtractReferenceCount ids

def subRcFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.subRc (subRcFunctionType ids)

/-- The decrement `lean_internal_sub_rc(o, 1)`. -/
def subRcCall (ids : Identifiers) : Clight.Statement :=
  .call none (subRcFunctionExpression ids) [objectArgument ids, one]

/-- The count tested against one, read first. -/
def outerCount (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary signedIntType

/-- The count tested against zero, read only when the first test fails. -/
def innerCount (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.projection.callTemporary signedIntType

def outerCondition (ids : Identifiers) : Clight.Expr :=
  .binary .greater (outerCount ids) one signedIntType

def innerCondition (ids : Identifiers) : Clight.Expr :=
  .binary .notEqual (innerCount ids) zero signedIntType

/-- The inner `if` of `lean_dec_ref`, reached when the count is at most one. -/
def innerBranch (ids : Identifiers) : Clight.Statement :=
  .ifThenElse (innerCondition ids) (decRefColdCall ids) .skip

/-- The else branch of `lean_dec_ref`: a second count read, then `innerBranch`. -/
def decRefElse (ids : Identifiers) : Clight.Statement :=
  .sequence (getRcCall ids ids.projection.callTemporary)
    (innerBranch ids)

/-- The outer `if` of `lean_dec_ref`, after the first count read. -/
def outerBranch (ids : Identifiers) : Clight.Statement :=
  .ifThenElse (outerCondition ids) (subRcCall ids) (decRefElse ids)

def decRefFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids)
  ]
  variables := []
  temporaries := [
    (ids.secondCallTemporary, signedIntType),
    (ids.projection.callTemporary, signedIntType)
  ]
  body :=
    .sequence (getRcCall ids ids.secondCallTemporary) (outerBranch ids)

def objectPointerDataFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.objectPointerDataFunctionExpression ids.projection

def objectPointerDataCall (ids : Identifiers) : Clight.Statement :=
  ProjectionHeaderClight.objectPointerDataCall ids.projection

def objectPointerDataTemporary
    (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.objectPointerDataTemporary ids.projection

def objectsLocal (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.objectsLocal (objectPointerPointerType ids)

def saveObjectsLocal (ids : Identifiers) : Clight.Statement :=
  .setTemp ids.objectsLocal (objectPointerDataTemporary ids)

def indexedObjectPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add (objectsLocal ids) (indexArgument ids)
    (objectPointerPointerType ids)

def indexedObject (ids : Identifiers) : Clight.Expr :=
  .dereference (indexedObjectPointer ids) (objectPointerType ids)

def decFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.dec (unaryFunctionType ids .void)

def releaseChildCall (ids : Identifiers) : Clight.Statement :=
  .call none (decFunctionExpression ids) [indexedObject ids]

def boxFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.box.box (boxFunctionType ids)

def boxZeroCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary)
    (boxFunctionExpression ids) [zero]

def boxedZeroTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary (objectPointerType ids)

def clearReleasedField (ids : Identifiers) : Clight.Statement :=
  .assign (indexedObject ids) (boxedZeroTemporary ids)

def releaseFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, objectPointerType ids),
    (ids.projection.indexParameter, uint32Type)
  ]
  variables := []
  temporaries := [
    (ids.objectsLocal, objectPointerPointerType ids),
    (ids.secondCallTemporary, objectPointerType ids),
    (ids.projection.callTemporary, objectPointerPointerType ids)
  ]
  body :=
    .sequence
      (.sequence
        (objectPointerDataCall ids)
        (saveObjectsLocal ids))
      (.sequence
        (releaseChildCall ids)
        (.sequence
          (boxZeroCall ids)
          (clearReleasedField ids)))

/--
The reconstructed release header contains the independently checked
projection and boxing helpers, the adapted `lean_is_scalar` declaration, and
the exact decrement/release chain from the pinned frontend artifact.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : Identifiers) : Prop where
  projection :
    ProjectionHeaderClight.HeaderBoundaryCertificate
      context header ids.projection
  initialization :
    InitializationHeaderClight.HeaderBoundaryCertificate
      context header ids.box
  isScalarIdentifier_eq :
    context.identifier "lean_is_scalar" = some ids.isScalar
  getRcIdentifier_eq :
    context.identifier "lean_internal_get_rc" = some ids.getRc
  subRcIdentifier_eq :
    context.identifier "lean_internal_sub_rc" = some ids.subRc
  subParameterIdentifier_eq :
    context.identifier "sub" = some ids.subParameter
  decRefColdIdentifier_eq :
    context.identifier "lean_dec_ref_cold" = some ids.decRefCold
  decRefIdentifier_eq :
    context.identifier "lean_dec_ref" = some ids.decRef
  decIdentifier_eq :
    context.identifier "lean_dec" = some ids.dec
  releaseIdentifier_eq :
    context.identifier "lean_ctor_release" = some ids.release
  objectsLocalIdentifier_eq :
    context.identifier "objs" = some ids.objectsLocal
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.secondCallTemporary
  isScalarMember :
    (ids.isScalar, .function (isScalarFundef ids)) ∈
      header.definitions
  getRcMember :
    (ids.getRc, .function (.internal (getRcFunction ids))) ∈
      header.definitions
  subRcMember :
    (ids.subRc, .function (.internal (subRcFunction ids))) ∈
      header.definitions
  decRefColdMember :
    (ids.decRefCold, .function (decRefColdFundef context ids)) ∈
      header.definitions
  decRefMember :
    (ids.decRef, .function (.internal (decRefFunction ids))) ∈
      header.definitions
  decMember :
    (ids.dec, .function (.internal (decFunction ids))) ∈
      header.definitions
  releaseMember :
    (ids.release, .function (.internal (releaseFunction ids))) ∈
      header.definitions

structure ProgramInputCertificate
    (context : ToClight.Context)
    (program : Clight.ProgramInput)
    (ids : Identifiers) : Prop where
  projection :
    ProjectionHeaderClight.ProgramInputCertificate
      program ids.projection
  initialization :
    InitializationHeaderClight.ProgramInputCertificate
      context program ids.box
  isScalarMember :
    (ids.isScalar, .function (isScalarFundef ids)) ∈
      program.definitions
  getRcMember :
    (ids.getRc, .function (.internal (getRcFunction ids))) ∈
      program.definitions
  subRcMember :
    (ids.subRc, .function (.internal (subRcFunction ids))) ∈
      program.definitions
  decRefColdMember :
    (ids.decRefCold, .function (decRefColdFundef context ids)) ∈
      program.definitions
  decRefMember :
    (ids.decRef, .function (.internal (decRefFunction ids))) ∈
      program.definitions
  decMember :
    (ids.dec, .function (.internal (decFunction ids))) ∈
      program.definitions
  releaseMember :
    (ids.release, .function (.internal (releaseFunction ids))) ∈
      program.definitions

end LeanCodegen.EmitC.CtorReleaseHeaderClight

/-!
## Assembled-program resolution for constructor-field release

This module derives every call target used by `lean_ctor_release`, including
the adapted external `lean_is_scalar`, from membership in one assembled
`Clight.ProgramInput`.
The release helper therefore shares the same CompCert global environment as
the generated function that calls it.
-/

namespace LeanCodegen.EmitC.CtorReleaseProgram

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open CtorReleaseHeaderClight

namespace Header

structure Environment
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (program : Clight.ProgramInput)
    (memory : model.Memory)
    (ids : Identifiers) : Type where
  globalEnvironment :
    LeanObjectTagClight.ProgramGlobalEnvironment model program memory
  headerCertificate :
    HeaderBoundaryCertificate context header ids
  programCertificate :
    ProgramInputCertificate context program ids

end Header

end LeanCodegen.EmitC.CtorReleaseProgram

/-!
## Execution of constructor-field release helpers

This module follows the exact Clight bodies reconstructed in
`CtorReleaseHeaderClight`. It first isolates the indexed field operations;
the scalar test inside `lean_dec` is one external transition of the adapted
`lean_is_scalar` (`AdaptedHeader.isScalar_steps`). The complete release
execution can then keep the source order explicit: read the child, execute
`lean_dec`, call `lean_box(0)`, and finally assign tagged zero to the same
field.
-/

namespace LeanCodegen.EmitC.CtorReleaseExecution

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open CtorReleaseHeaderClight

/-- A complete one-argument internal call returning no C value. -/
structure UnaryVoidInternalCalleeExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (argument : model.Value)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  traces : List model.Trace
  execute :
    ∀ (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal function) [argument]
          (.call none caller callerLocals callerTemps continuation)
          initialMemory)
        traces
        (.executing caller .skip continuation callerLocals callerTemps
          finalMemory)

/-- A complete two-argument internal call returning no C value. -/
structure BinaryVoidInternalCalleeExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (first second : model.Value)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  traces : List model.Trace
  execute :
    ∀ (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal function) [first, second]
          (.call none caller callerLocals callerTemps continuation)
          initialMemory)
        traces
        (.executing caller .skip continuation callerLocals callerTemps
          finalMemory)

/--
The exact pointer addition and dereference selecting one constructor object
field. The same certificate supplies both the child read and the assignment
l-value.
-/
structure IndexedFieldExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (dataPointerValue indexValue loadedValue : model.Value) : Type where
  fieldBlock : model.Block
  fieldOffset : model.Offset
  objectsLocal :
    temps ids.objectsLocal = some dataPointerValue
  indexParameter :
    temps ids.projection.indexParameter = some indexValue
  objectsLocal_ne_indexParameter :
    ids.objectsLocal ≠ ids.projection.indexParameter
  pointerAddition :
    model.binary .add dataPointerValue
        (objectPointerPointerType ids)
        indexValue uint32Type memory =
      some (model.pointerValue fieldBlock fieldOffset)
  load :
    model.dereference (objectPointerType ids) memory fieldBlock
      fieldOffset model.fullBitfield loadedValue

/-- The final tagged-zero store in `lean_ctor_release`. -/
structure ClearFieldExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (dataPointerValue indexValue previousValue boxedZero converted :
      model.Value) : Type where
  field :
    IndexedFieldExecution model ids temps initialMemory
      dataPointerValue indexValue previousValue
  boxedZeroTemporary :
    temps ids.secondCallTemporary = some boxedZero
  valueCast :
    model.cast boxedZero (objectPointerType ids)
        (objectPointerType ids) initialMemory =
      some converted
  assign :
    model.assign (objectPointerType ids) initialMemory
        field.fieldBlock field.fieldOffset model.fullBitfield converted
        finalMemory

/-- Temporaries after `lean_ctor_obj_cptr` returns its data pointer. -/
def afterObjectPointerDataCall
    {model : ClightSemantics.Model}
    (ids : Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (dataPointerValue : model.Value) :
    ClightSemantics.TempEnvironment model :=
  temps.set ids.projection.callTemporary dataPointerValue

/-- Temporaries after the returned data pointer is copied into `objs`. -/
def afterSaveObjects
    {model : ClightSemantics.Model}
    (ids : Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (dataPointerValue : model.Value) :
    ClightSemantics.TempEnvironment model :=
  (afterObjectPointerDataCall ids temps dataPointerValue).set
    ids.objectsLocal dataPointerValue

/-- Temporaries after `lean_box(0)` returns tagged zero. -/
def afterBoxZero
    {model : ClightSemantics.Model}
    (ids : Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (dataPointerValue boxedZero : model.Value) :
    ClightSemantics.TempEnvironment model :=
  (afterSaveObjects ids temps dataPointerValue).set
    ids.secondCallTemporary boxedZero

/-- Evaluation of the literal argument in the exact `lean_box(0)` call. -/
structure BoxZeroArgumentExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentValue : model.Value) : Type where
  cast :
    model.cast
        (model.intValue (UInt32.ofNat 0)) signedIntType uint64Type
        memory =
      some argumentValue

/--
All model-specific resources needed to execute the exact
`lean_ctor_release(o, i)` body.

The memory phases expose the generated order. The selected child is loaded in
`entryMemory`, `lean_dec` produces `decrementedMemory`, tagged zero is written
to the same indexed slot to obtain `storedMemory`, and local deallocation
produces `finalMemory`.
-/
structure ReleaseBodyExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue indexValue ctorValue dataFieldValue dataPointerValue
      childValue retainedValue zeroArgumentValue boxedZero convertedZero :
      model.Value)
    (initialMemory entryMemory decrementedMemory storedMemory finalMemory :
      model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (releaseFunction ids) [objectValue, indexValue]
      initialMemory locals temps entryMemory
  objectParameter :
    temps ids.projection.objectParameter = some objectValue
  objectArgumentCast :
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) entryMemory =
      some objectValue
  classifyObjectPointerData :
    model.classifyFunction
        (objectPointerDataFunctionExpression ids).typeOf =
      some
        ([objectPointerType ids], objectPointerPointerType ids,
          Clight.defaultCallingConvention)
  objectPointerDataResolution :
    InternalFunctionExecution.Resolution model locals entryMemory
      ids.projection.objectPointerData
      (ProjectionHeaderClight.unaryFunctionType
        (objectPointerType ids) (objectPointerPointerType ids))
      (ProjectionHeaderClight.objectPointerDataFunction
        ids.projection)
  objectPointerDataCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (ProjectionHeaderClight.objectPointerDataFunction ids.projection)
      objectValue dataPointerValue ids.projection.callTemporary
      locals temps entryMemory entryMemory
  childField :
    IndexedFieldExecution model ids
      (afterSaveObjects ids temps dataPointerValue) entryMemory
      dataPointerValue indexValue childValue
  childCast :
    model.cast childValue (objectPointerType ids)
        (objectPointerType ids) entryMemory =
      some childValue
  classifyDec :
    model.classifyFunction (decFunctionExpression ids).typeOf =
      some
        ([objectPointerType ids], .void,
          Clight.defaultCallingConvention)
  decResolution :
    InternalFunctionExecution.Resolution model locals entryMemory
      ids.dec (unaryFunctionType ids .void) (decFunction ids)
  decCallee :
    UnaryVoidInternalCalleeExecution model functionEntry
      (decFunction ids) childValue locals
      (afterSaveObjects ids temps dataPointerValue)
      entryMemory decrementedMemory
  classifyBox :
    model.classifyFunction (boxFunctionExpression ids).typeOf =
      some
        ([uint64Type], objectPointerType ids,
          Clight.defaultCallingConvention)
  boxResolution :
    InternalFunctionExecution.Resolution model locals decrementedMemory
      ids.box.box (boxFunctionType ids)
      (InitializationHeaderClight.boxFunction context ids.box)
  boxTypeAgreement :
    boxFunctionType ids =
      InitializationHeaderClight.boxFunctionType context
  boxArgument :
    BoxZeroArgumentExecution model ids locals
      (afterSaveObjects ids temps dataPointerValue) decrementedMemory
      zeroArgumentValue
  boxCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (InitializationHeaderClight.boxFunction context ids.box)
      zeroArgumentValue boxedZero ids.secondCallTemporary locals
      (afterSaveObjects ids temps dataPointerValue)
      decrementedMemory decrementedMemory
  clear :
    ClearFieldExecution model ids locals
      (afterBoxZero ids temps dataPointerValue boxedZero)
      decrementedMemory storedMemory dataPointerValue indexValue
      retainedValue boxedZero convertedZero
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) storedMemory
      finalMemory

end LeanCodegen.EmitC.CtorReleaseExecution
