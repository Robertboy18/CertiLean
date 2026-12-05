/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Assemble

/-!
# Exclusivity helpers

The Clight of `lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive` as
CompCert 3.18 compiles them from Lean 4.35's header, their executions, their
resolution in an assembled program, and the concrete composition of the
single-threaded branch.
-/

/-!
## Pinned Clight shape of Lean's exclusivity helpers

This module records the CompCert 3.18 Clight generated from the release
preprocessed Lean 4.35.0 definitions of:

* `lean_internal_get_rc`
* `lean_is_st`
* `lean_is_exclusive`

The definitions follow the output of CompCert 3.18's frontend. In particular,
the two header helpers return C `_Bool`, comparison expressions have signed
`int` type, and logical negation also produces signed `int` before the
generated assignment converts it to `uint8_t`.

Lean 4.35 reads `m_rc` through `lean_internal_get_rc`. `LEAN_TSAN` is not
defined outside ThreadSanitizer builds, so that helper is the plain field
load, and every use of it is a separate Clight call whose `int` result lands
in a fresh temporary. CompCert's `SimplExpr` translates both branches of an
`if` before its condition, so in `lean_is_exclusive` the count read by the
then-branch is the first fresh temporary and the `lean_is_st` result is the
second.
-/

namespace LeanCodegen.EmitC.IsSharedHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarClight (signedIntType boolType uint8Type)

/--
Identifiers of the exclusivity slice. `callTemporary` (`_t'1`) receives the
count returned by `lean_internal_get_rc`; `secondCallTemporary` (`_t'2`)
receives the `lean_is_st` result inside `lean_is_exclusive`.
-/
structure Identifiers where
  objectComposite : Clight.Ident
  referenceCountField : Clight.Ident
  scalarSizeField : Clight.Ident
  otherField : Clight.Ident
  tagField : Clight.Ident
  objectParameter : Clight.Ident
  getRc : Clight.Ident
  isSt : Clight.Ident
  isExclusive : Clight.Ident
  callTemporary : Clight.Ident
  secondCallTemporary : Clight.Ident

def objectType (ids : Identifiers) : Clight.CType :=
  .struct ids.objectComposite Clight.noAttr

def objectPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (objectType ids) Clight.noAttr

def helperFunctionType (ids : Identifiers) : Clight.CType :=
  .function [objectPointerType ids] boolType
    Clight.defaultCallingConvention

def getRcFunctionType (ids : Identifiers) : Clight.CType :=
  .function [objectPointerType ids] signedIntType
    Clight.defaultCallingConvention

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.objectParameter (objectPointerType ids)

def referenceCount (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference (objectArgument ids) (objectType ids))
    ids.referenceCountField signedIntType

export LeanCodegen.EmitC.ScalarClight (zero one)

/-- `lean_internal_get_rc` outside ThreadSanitizer builds: `return o->m_rc;`. -/
def getRcFunction (ids : Identifiers) : Clight.Function where
  returnType := signedIntType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := []
  body := .return (some (referenceCount ids))

def getRcFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.getRc (getRcFunctionType ids)

/-- The count read shared by `lean_is_st` and `lean_is_exclusive`. -/
def getRcCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary)
    (getRcFunctionExpression ids) [objectArgument ids]

def countTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.callTemporary signedIntType

def isStExpression (ids : Identifiers) : Clight.Expr :=
  .binary .greater (countTemporary ids) zero signedIntType

def isStFunction (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := [(ids.callTemporary, signedIntType)]
  body :=
    .sequence
      (getRcCall ids)
      (.return (some (isStExpression ids)))

def isStFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.isSt (helperFunctionType ids)

def isStCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary)
    (isStFunctionExpression ids) [objectArgument ids]

def isExclusiveCondition (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary boolType

def isExclusiveExpression (ids : Identifiers) : Clight.Expr :=
  .binary .equal (countTemporary ids) one signedIntType

/-- The single-threaded branch of `lean_is_exclusive`. -/
def isExclusiveThen (ids : Identifiers) : Clight.Statement :=
  .sequence
    (getRcCall ids)
    (.return (some (isExclusiveExpression ids)))

def isExclusiveFunction (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := [
    (ids.secondCallTemporary, boolType),
    (ids.callTemporary, signedIntType)
  ]
  body :=
    .sequence
      (isStCall ids)
      (.ifThenElse
        (isExclusiveCondition ids)
        (isExclusiveThen ids)
        (.return (some zero)))

def isExclusiveFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.isExclusive (helperFunctionType ids)

def objectComposite (ids : Identifiers) :
    Clight.CompositeDefinition where
  name := ids.objectComposite
  kind := .struct
  members := [
    .plain ids.referenceCountField signedIntType,
    .bitfield ids.scalarSizeField .i32 .unsigned
      Clight.noAttr 16 false,
    .bitfield ids.otherField .i32 .unsigned
      Clight.noAttr 8 false,
    .bitfield ids.tagField .i32 .unsigned
      Clight.noAttr 8 false
  ]
  attr := Clight.noAttr

def definitions (ids : Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.getRc, .function (.internal (getRcFunction ids))),
  (ids.isSt, .function (.internal (isStFunction ids))),
  (ids.isExclusive,
    .function (.internal (isExclusiveFunction ids)))
]

/--
The reconstructed release-header boundary contains the exact object layout
and the three internal exclusivity helpers extracted from the pinned
frontend.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : Identifiers) : Prop where
  pointerBits :
    context.target.pointerBits = 64
  leanObjectType :
    context.leanObjectType = objectType ids
  objectCompositeIdentifier_eq :
    context.identifier "__is_shared_lean_object" =
      some ids.objectComposite
  referenceCountFieldIdentifier_eq :
    context.identifier "m_rc" = some ids.referenceCountField
  scalarSizeFieldIdentifier_eq :
    context.identifier "m_cs_sz" = some ids.scalarSizeField
  otherFieldIdentifier_eq :
    context.identifier "m_other" = some ids.otherField
  tagFieldIdentifier_eq :
    context.identifier "m_tag" = some ids.tagField
  objectParameterIdentifier_eq :
    context.identifier "o" = some ids.objectParameter
  getRcIdentifier_eq :
    context.identifier "lean_internal_get_rc" = some ids.getRc
  isStIdentifier_eq :
    context.identifier "lean_is_st" = some ids.isSt
  isExclusiveIdentifier_eq :
    context.identifier "lean_is_exclusive" = some ids.isExclusive
  callTemporaryIdentifier_eq :
    context.freshIdentifier 0 = some ids.callTemporary
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.secondCallTemporary
  objectCompositeMember :
    objectComposite ids ∈ header.compositeTypes
  getRcMember :
    (ids.getRc, .function (.internal (getRcFunction ids))) ∈
      header.definitions
  isStMember :
    (ids.isSt, .function (.internal (isStFunction ids))) ∈
      header.definitions
  isExclusiveMember :
    (ids.isExclusive,
      .function (.internal (isExclusiveFunction ids))) ∈
        header.definitions

/--
The assembled CompCert program input retains the exact object layout and
the three internal helpers from the reconstructed header.
-/
structure ProgramInputCertificate
    (program : Clight.ProgramInput)
    (ids : Identifiers) : Prop where
  objectCompositeMember :
    objectComposite ids ∈ program.compositeTypes
  getRcMember :
    (ids.getRc, .function (.internal (getRcFunction ids))) ∈
      program.definitions
  isStMember :
    (ids.isSt, .function (.internal (isStFunction ids))) ∈
      program.definitions
  isExclusiveMember :
    (ids.isExclusive,
      .function (.internal (isExclusiveFunction ids))) ∈
        program.definitions

end LeanCodegen.EmitC.IsSharedHeaderClight

/-!
## Execution of Lean's pinned exclusivity helpers

This module proves the internal Clight execution of `lean_internal_get_rc`,
`lean_is_st`, and `lean_is_exclusive` exactly as reconstructed in
`IsSharedHeaderClight`. The semantic premises name the concrete field load,
comparison, `_Bool` conversion, condition test, and logical negation
operations. Calls between the helpers are internal callee executions;
`IsExclusiveConcreteExecution` fills them with the exact bodies.
-/

namespace LeanCodegen.EmitC.IsSharedExecution

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open IsSharedHeaderClight

/-- The concrete by-reference read of the signed `m_rc` field. -/
structure ReferenceCountReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (objectValue referenceCountValue : model.Value) : Type where
  objectBlock : model.Block
  objectOffset : model.Offset
  fieldDelta : model.Offset
  fieldBitfield : model.Bitfield
  objectValue_eq :
    objectValue = model.pointerValue objectBlock objectOffset
  objectByReference :
    model.dereference (objectType ids) memory objectBlock objectOffset
      model.fullBitfield
      (model.pointerValue objectBlock objectOffset)
  fieldOffset :
    model.structFieldOffset ids.objectComposite ids.referenceCountField =
      some (fieldDelta, fieldBitfield)
  fieldLoad :
    model.dereference signedIntType memory objectBlock
      (model.addOffset objectOffset fieldDelta) fieldBitfield
      referenceCountValue

/-- Target-model resources for the exact `lean_internal_get_rc` body. -/
structure GetRcBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue referenceCountValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (getRcFunction ids) [objectValue] memory
      locals temps memory
  objectParameter :
    temps ids.objectParameter = some objectValue
  referenceCount :
    ReferenceCountReadExecution model ids locals temps memory
      objectValue referenceCountValue
  returnCast :
    model.cast referenceCountValue signedIntType signedIntType memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

end LeanCodegen.EmitC.IsSharedExecution

/-!
## Concrete composition of Lean's exclusivity helpers

The exact `lean_is_exclusive` execution in `IsSharedExecution` calls
`lean_is_st`, which calls `lean_internal_get_rc`; the single-threaded branch
of `lean_is_exclusive` calls `lean_internal_get_rc` once more. This module
fills every nested call with the exact generated-C body, so callers receive
one closed execution certificate for either branch of `lean_is_exclusive`.

The frame structures below contain only model operations and function-entry
facts. Every internal call is supplied by a concrete generated-C body.
-/

namespace LeanCodegen.EmitC.IsExclusiveConcreteExecution

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open IsSharedHeaderClight

/-- Non-call resources for one `lean_internal_get_rc(o)` call statement. -/
structure GetRcCallFrame
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (objectValue : model.Value) : Type where
  objectParameter :
    temps ids.objectParameter = some objectValue
  argumentCast :
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory =
      some objectValue
  classifyGetRc :
    model.classifyFunction (getRcFunctionExpression ids).typeOf =
      some
        ([objectPointerType ids], signedIntType,
          Clight.defaultCallingConvention)
  getRcResolution :
    InternalFunctionExecution.Resolution model locals memory ids.getRc
      (getRcFunctionType ids) (getRcFunction ids)

/-- Non-call resources for the exact `lean_is_st` body. -/
structure IsStFrame
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue countValue comparisonValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (isStFunction ids) [objectValue] memory
      locals temps memory
  count :
    GetRcCallFrame model ids locals temps memory objectValue
  comparison :
    model.binary .greater countValue signedIntType
        (model.intValue (UInt32.ofNat 0)) signedIntType memory =
      some comparisonValue
  returnCast :
    model.cast comparisonValue signedIntType boolType memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

/-- One exact `lean_is_st` body together with its exact count read. -/
structure IsStExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  referenceCountValue : model.Value
  countValue : model.Value
  comparisonValue : model.Value
  frame :
    IsStFrame model functionEntry ids objectValue countValue
      comparisonValue resultValue memory
  getRc :
    IsSharedExecution.GetRcBodyExecution model functionEntry ids
      objectValue referenceCountValue countValue memory

/-- Non-call resources for the common prefix of `lean_is_exclusive`. -/
structure PrefixFrame
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue isStValue : model.Value)
    (decision : Bool)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (isExclusiveFunction ids) [objectValue] memory
      locals temps memory
  objectParameter :
    temps ids.objectParameter = some objectValue
  secondCallTemporary_ne_objectParameter :
    ids.secondCallTemporary ≠ ids.objectParameter
  argumentCast :
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory =
      some objectValue
  classifyIsSt :
    model.classifyFunction (isStFunctionExpression ids).typeOf =
      some
        ([objectPointerType ids], boolType,
          Clight.defaultCallingConvention)
  isStResolution :
    InternalFunctionExecution.Resolution model locals memory ids.isSt
      (helperFunctionType ids) (isStFunction ids)
  condition :
    model.boolValue isStValue boolType memory = some decision

/-- Non-call resources for the positive exclusivity branch. -/
structure PositiveFrame
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue isStValue countValue comparisonValue
      resultValue : model.Value)
    (memory : model.Memory) : Type where
  common :
    PrefixFrame model functionEntry ids objectValue isStValue true memory
  count :
    GetRcCallFrame model ids common.locals
      (common.temps.set ids.secondCallTemporary isStValue) memory
      objectValue
  comparison :
    model.binary .equal countValue signedIntType
        (model.intValue (UInt32.ofNat 1)) signedIntType memory =
      some comparisonValue
  returnCast :
    model.cast comparisonValue signedIntType boolType memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals common.locals) memory memory

/-- Non-call resources for the nonpositive exclusivity branch. -/
structure NonpositiveFrame
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue isStValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  common :
    PrefixFrame model functionEntry ids objectValue isStValue false memory
  returnCast :
    model.cast (model.intValue (UInt32.ofNat 0))
        signedIntType boolType memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals common.locals) memory memory

/--
Every exact generated-C path through `lean_is_exclusive`.

All intermediate counts and comparison values are constructor arguments,
leaving the public index at the helper input, output, and memory.
-/
inductive Execution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue resultValue : model.Value)
    (memory : model.Memory) : Type
  | positive
      {isStValue referenceCountValue countValue comparisonValue :
        model.Value}
      (frame :
        PositiveFrame model functionEntry ids objectValue isStValue
          countValue comparisonValue resultValue memory)
      (isSt :
        IsStExecution model functionEntry ids objectValue isStValue
          memory)
      (getRc :
        IsSharedExecution.GetRcBodyExecution model functionEntry ids
          objectValue referenceCountValue countValue memory)
  | nonpositive
      {isStValue : model.Value}
      (frame :
        NonpositiveFrame model functionEntry ids objectValue isStValue
          resultValue memory)
      (isSt :
        IsStExecution model functionEntry ids objectValue isStValue
          memory)

end LeanCodegen.EmitC.IsExclusiveConcreteExecution

/-!
## Assembled-program resolution for Lean's exclusivity helpers

This module derives the three internal helper resolutions from their exact
definitions in one assembled `Clight.ProgramInput`.
-/

namespace LeanCodegen.EmitC.IsSharedProgram

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open IsSharedHeaderClight

namespace Header

/-- The assembled exclusivity header and its concrete global environment. -/
structure Environment
    (model : ClightSemantics.Model)
    (program : Clight.ProgramInput)
    (memory : model.Memory)
    (ids : Identifiers) : Type where
  globalEnvironment :
    LeanObjectTagClight.ProgramGlobalEnvironment model program memory
  programCertificate :
    ProgramInputCertificate program ids

end Header

end LeanCodegen.EmitC.IsSharedProgram
