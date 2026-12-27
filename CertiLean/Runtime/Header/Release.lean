/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Basic
public import CertiLean.Runtime.Header.Projection

/-!
# Constructor-field release

The Clight of the helpers used by `lean_ctor_release`, the certificates that a header
boundary and an assembled program input contain them (including the adapted external
`lean_is_scalar`), and the execution resources of the release body (the indexed field
operations first, then the body of `lean_ctor_release`).
-/

@[expose] public section

/-!
## Pinned Clight shape of constructor-field release

This module records the CompCert 3.18 Clight generated from the release
preprocessed Lean 4.37.0 definitions used by `lean_ctor_release`, with the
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

Lean 4.37 reads and decrements `m_rc` through `lean_internal_get_rc` and
`lean_internal_sub_rc`. `LEAN_TSAN` is not defined outside ThreadSanitizer
builds, so the two helpers are the plain field load and the plain
`o->m_rc -= sub` update. `lean_dec_ref` reads the count twice, once for each
test. CompCert's `SimplExpr` translates both branches of an `if` before its
condition, so the inner `!= 0` test owns the first fresh temporary and the
outer `> 1` test the second.
-/

namespace CertiLean.EmitC.CtorReleaseHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType uint8Type uint32Type uint64Type)

/-- `lean_object **`, the type of the `objs` array pointer of `lean_ctor_release`. -/
def objectPointerPointerType (ids : Identifiers) : Clight.CType :=
  ProjectionHeaderClight.objectPointerPointerType ids.projection

/-- The parameter `i` of `lean_ctor_release` as an `unsigned` temporary. -/
def indexArgument (ids : Identifiers) : Clight.Expr :=
  ProjectionHeaderClight.indexArgument ids.projection

/-- The field `o->m_rc`, of type `int`, with `o` a temporary. -/
def referenceCount (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference ids.projection.objectArgument ids.projection.objectType)
    ids.projection.referenceCountField signedIntType

export CertiLean.EmitC.ScalarClight (zero one)

/-- The type `lean_object *(size_t)` of `lean_box`. -/
def boxFunctionType (ids : Identifiers) : Clight.CType :=
  .function [uint64Type] ids.projection.objectPointerType
    Clight.defaultCallingConvention

/-- The adapted header's out-of-line `lean_is_scalar` declaration. -/
def isScalarFundef (ids : Identifiers) : Clight.Fundef :=
  AdaptedHeader.isScalarFundef ids.projection.objectPointerType

/-- The external declaration `void lean_dec_ref_cold(lean_object *)`, the cold path of
`lean_dec_ref`. -/
def decRefColdFundef
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Fundef :=
  .external
    (ToClight.externalFunction context "lean_dec_ref_cold"
      (ToClight.externalSignature [ids.projection.objectPointerType] .void
        Clight.defaultCallingConvention))
    [ids.projection.objectPointerType] .void Clight.defaultCallingConvention

/-- The designator of `lean_dec_ref_cold`, of type `void (lean_object *)`. -/
def decRefColdFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.decRefCold (ids.projection.unaryFunctionType .void)

/-- The call `lean_dec_ref_cold(o);` of `lean_dec_ref`, with `o` a temporary. -/
def decRefColdCall (ids : Identifiers) : Clight.Statement :=
  .call none (decRefColdFunctionExpression ids) [ids.projection.objectArgument]

/-- `lean_internal_get_rc` outside ThreadSanitizer builds: `return o->m_rc;`. -/
def getRcFunction (ids : Identifiers) : Clight.Function where
  returnType := signedIntType
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, ids.projection.objectPointerType)
  ]
  variables := []
  temporaries := []
  body := .return (some (referenceCount ids))

/-- One count read of `lean_dec_ref`, stored in `result`. -/
def getRcCall
    (ids : Identifiers)
    (result : Clight.Ident) : Clight.Statement :=
  .call (some result) (ids.projection.getRcFunctionExpression ids.getRc)
    [ids.projection.objectArgument]

/-- The type `void (lean_object *, int)` of `lean_internal_sub_rc`. -/
def subRcFunctionType (ids : Identifiers) : Clight.CType :=
  .function [ids.projection.objectPointerType, signedIntType] .void
    Clight.defaultCallingConvention

/-- The parameter `sub` of `lean_internal_sub_rc` as an `int` temporary. -/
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
    (ids.projection.objectParameter, ids.projection.objectPointerType),
    (ids.subParameter, signedIntType)
  ]
  variables := []
  temporaries := []
  body := subtractReferenceCount ids

/-- The designator of `lean_internal_sub_rc`, of type `subRcFunctionType`. -/
def subRcFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.subRc (subRcFunctionType ids)

/-- The decrement `lean_internal_sub_rc(o, 1)`. -/
def subRcCall (ids : Identifiers) : Clight.Statement :=
  .call none (subRcFunctionExpression ids) [ids.projection.objectArgument, one]

/-- The count tested against one, read first. -/
def outerCount (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary signedIntType

/-- The count tested against zero, read only when the first test fails. -/
def innerCount (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.projection.callTemporary signedIntType

/-- The outer test `_t'2 > 1` of `lean_dec_ref`, of type `int`. -/
def outerCondition (ids : Identifiers) : Clight.Expr :=
  .binary .greater (outerCount ids) one signedIntType

/-- The inner test `_t'1 != 0` of `lean_dec_ref`, of type `int`. -/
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

/-- The Clight of `lean_dec_ref`: the count read `_t'2 = lean_internal_get_rc(o);` followed by
`outerBranch`, with the two count temporaries `_t'2` and `_t'1` at `int`. -/
def decRefFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, ids.projection.objectPointerType)
  ]
  variables := []
  temporaries := [
    (ids.secondCallTemporary, signedIntType),
    (ids.projection.callTemporary, signedIntType)
  ]
  body :=
    .sequence (getRcCall ids ids.secondCallTemporary) (outerBranch ids)

/-- The call `_t'1 = lean_ctor_obj_cptr(o);` that begins `lean_ctor_release`. -/
def objectPointerDataCall (ids : Identifiers) : Clight.Statement :=
  ProjectionHeaderClight.objectPointerDataCall ids.projection

/-- The local `objs` of `lean_ctor_release` as a `lean_object **` temporary. -/
def objectsLocal (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.objectsLocal (objectPointerPointerType ids)

/-- The assignment `objs = _t'1;` of the `lean_ctor_obj_cptr` result. -/
def saveObjectsLocal (ids : Identifiers) : Clight.Statement :=
  .setTemp ids.objectsLocal (ProjectionHeaderClight.objectPointerDataTemporary ids.projection)

/-- The pointer `objs + i` to the released field. -/
def indexedObjectPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add (objectsLocal ids) (indexArgument ids)
    (objectPointerPointerType ids)

/-- The designator of `lean_dec`, of type `void (lean_object *)`. -/
def decFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.dec (ids.projection.unaryFunctionType .void)

/-- The call `lean_dec(objs[i]);`, with the field read as `*(objs + i)`. -/
def releaseChildCall (ids : Identifiers) : Clight.Statement :=
  .call none (decFunctionExpression ids)
    [.dereference (indexedObjectPointer ids) ids.projection.objectPointerType]

/-- The designator of `lean_box`, of type `boxFunctionType`. -/
def boxFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.box.box (boxFunctionType ids)

/-- The call `_t'2 = lean_box(0);` of `lean_ctor_release`. -/
def boxZeroCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary)
    (boxFunctionExpression ids) [zero]

/-- The call temporary `_t'2` at `lean_object *`, which holds the `lean_box(0)` result. -/
def boxedZeroTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary ids.projection.objectPointerType

/-- The store `objs[i] = _t'2;`, as the assignment to `*(objs + i)`. -/
def clearReleasedField (ids : Identifiers) : Clight.Statement :=
  .assign (.dereference (indexedObjectPointer ids) ids.projection.objectPointerType)
    (boxedZeroTemporary ids)

/-- The Clight of `lean_ctor_release`: `_t'1 = lean_ctor_obj_cptr(o); objs = _t'1;` then
`lean_dec(*(objs + i)); _t'2 = lean_box(0); *(objs + i) = _t'2;`, with `o`, `i` and `objs`
temporaries. `NDEBUG` removes the source assertion. -/
def releaseFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, ids.projection.objectPointerType),
    (ids.projection.indexParameter, uint32Type)
  ]
  variables := []
  temporaries := [
    (ids.objectsLocal, objectPointerPointerType ids),
    (ids.secondCallTemporary, ids.projection.objectPointerType),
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

/-- The assembled CompCert program input contains the projection and initialization slices (their
`ProgramInputCertificate`s), the adapted `lean_is_scalar` declaration, the external
`lean_dec_ref_cold`, and the internal definitions of `lean_internal_get_rc`, `lean_internal_sub_rc`,
`lean_dec_ref`, `lean_dec` and `lean_ctor_release`. -/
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

end CertiLean.EmitC.CtorReleaseHeaderClight

/-!
## Assembled-program resolution for constructor-field release

`Header.Environment` packages the CompCert global environment of one assembled
`Clight.ProgramInput` with the header-boundary and program-input certificates
of the release slice. The certificates place the call targets used by
`lean_ctor_release`, including the adapted external `lean_is_scalar`, in that
program input, where the global environment can resolve them.
The release helper therefore shares the same CompCert global environment as
the generated function that calls it.
-/

namespace CertiLean.EmitC.CtorReleaseProgram

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CtorReleaseHeaderClight

namespace Header

/-- The CompCert global environment of the assembled `program` at `memory`, with the header-boundary
and program-input certificates of the release slice. -/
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

end CertiLean.EmitC.CtorReleaseProgram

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

namespace CertiLean.EmitC.CtorReleaseExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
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

end CertiLean.EmitC.CtorReleaseExecution
