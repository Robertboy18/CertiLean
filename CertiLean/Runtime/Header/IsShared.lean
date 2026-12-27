/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Assemble

/-!
# Exclusivity helpers

The Clight of `lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive` as
CompCert 3.18 compiles them from Lean 4.37's header, their executions, their
resolution in an assembled program, and the concrete composition of the
single-threaded branch.
-/

@[expose] public section

/-!
## Pinned Clight shape of Lean's exclusivity helpers

This module records the CompCert 3.18 Clight generated from the release
preprocessed Lean 4.37.0 definitions of:

* `lean_internal_get_rc`
* `lean_is_st`
* `lean_is_exclusive`

The definitions follow the output of CompCert 3.18's frontend. In particular,
the two header helpers return C `_Bool`, comparison expressions have signed
`int` type, and logical negation also produces signed `int` before the
generated assignment converts it to `uint8_t`.

Lean 4.37 reads `m_rc` through `lean_internal_get_rc`. `LEAN_TSAN` is not
defined outside ThreadSanitizer builds, so that helper is the plain field
load, and every use of it is a separate Clight call whose `int` result lands
in a fresh temporary. CompCert's `SimplExpr` translates both branches of an
`if` before its condition, so in `lean_is_exclusive` the count read by the
then-branch is the first fresh temporary and the `lean_is_st` result is the
second.
-/

namespace CertiLean.EmitC.IsSharedHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType boolType uint8Type)

/--
Identifiers of the exclusivity slice. `callTemporary` (`_t'1`) receives the
count returned by `lean_internal_get_rc`; `secondCallTemporary` (`_t'2`)
receives the `lean_is_st` result inside `lean_is_exclusive`.
-/
structure Identifiers extends ObjectHeaderIdentifiers where
  getRc : Clight.Ident
  isSt : Clight.Ident
  isExclusive : Clight.Ident
  callTemporary : Clight.Ident
  secondCallTemporary : Clight.Ident

/-- The Clight type `_Bool (lean_object *)` of `lean_is_st` and `lean_is_exclusive`. -/
def helperFunctionType (ids : Identifiers) : Clight.CType :=
  .function [ids.objectPointerType] boolType
    Clight.defaultCallingConvention

/-- The field read `o->m_rc` of type signed `int`, through the `lean_object *` parameter `o`. -/
def referenceCount (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference ids.objectArgument ids.objectType)
    ids.referenceCountField signedIntType

export CertiLean.EmitC.ScalarClight (zero one)

/-- `lean_internal_get_rc` outside ThreadSanitizer builds: `return o->m_rc;`. -/
def getRcFunction (ids : Identifiers) : Clight.Function where
  returnType := signedIntType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
  variables := []
  temporaries := []
  body := .return (some (referenceCount ids))

/-- The count read shared by `lean_is_st` and `lean_is_exclusive`. -/
def getRcCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary)
    (ids.getRcFunctionExpression ids.getRc) [ids.objectArgument]

/-- The `int` temporary `_t'1` that holds the result of `lean_internal_get_rc(o)`. -/
def countTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.callTemporary signedIntType

/-- The returned expression of `lean_is_st`: `_t'1 > 0`, typed signed `int`. -/
def isStExpression (ids : Identifiers) : Clight.Expr :=
  .binary .greater (countTemporary ids) zero signedIntType

/--
`lean_is_st` as Clight: `_t'1 = lean_internal_get_rc(o); return _t'1 > 0;`, with `_Bool` result and the one
`int` temporary `_t'1`.
-/
def isStFunction (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
  variables := []
  temporaries := [(ids.callTemporary, signedIntType)]
  body :=
    .sequence
      (getRcCall ids)
      (.return (some (isStExpression ids)))

/-- The designator of `lean_is_st` at the identifier `isSt`, with type `helperFunctionType`. -/
def isStFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.isSt (helperFunctionType ids)

/-- The call `_t'2 = lean_is_st(o);` that opens `lean_is_exclusive`. -/
def isStCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.secondCallTemporary)
    (isStFunctionExpression ids) [ids.objectArgument]

/-- The `if` condition of `lean_is_exclusive`: the `_Bool` temporary `_t'2` holding the `lean_is_st` result. -/
def isExclusiveCondition (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.secondCallTemporary boolType

/-- The returned expression of the single-threaded branch: `_t'1 == 1`, typed signed `int`. -/
def isExclusiveExpression (ids : Identifiers) : Clight.Expr :=
  .binary .equal (countTemporary ids) one signedIntType

/-- The single-threaded branch of `lean_is_exclusive`. -/
def isExclusiveThen (ids : Identifiers) : Clight.Statement :=
  .sequence
    (getRcCall ids)
    (.return (some (isExclusiveExpression ids)))

/--
`lean_is_exclusive` as Clight: `_t'2 = lean_is_st(o);` then, if `_t'2`, the count read and `return _t'1 == 1;`,
otherwise `return 0;`. Its temporaries are `_t'2 : _Bool` and `_t'1 : int`.
-/
def isExclusiveFunction (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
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

/-- The designator of `lean_is_exclusive` at the identifier `isExclusive`, with type `helperFunctionType`. -/
def isExclusiveFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.isExclusive (helperFunctionType ids)

/--
The three internal global definitions `lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive`, in
that order.
-/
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
    context.leanObjectType = ids.objectType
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
    ids.composite ∈ header.compositeTypes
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
    ids.composite ∈ program.compositeTypes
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

end CertiLean.EmitC.IsSharedHeaderClight

/-!
## Execution of Lean's pinned exclusivity helpers

This section states the target-model resources for the internal Clight
execution of `lean_internal_get_rc` as reconstructed in
`IsSharedHeaderClight`: the by-reference load of the signed `m_rc` field,
the function entry, the return cast and the release of the locals. The
premises for the comparison, `_Bool` conversion and condition test of
`lean_is_st` and `lean_is_exclusive` are in `IsExclusiveConcreteExecution`,
which also fills the calls between the helpers with the exact bodies.
-/

namespace CertiLean.EmitC.IsSharedExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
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
    model.dereference ids.objectType memory objectBlock objectOffset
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

end CertiLean.EmitC.IsSharedExecution

/-!
## Concrete composition of Lean's exclusivity helpers

`Execution` below follows `lean_is_exclusive`, which calls `lean_is_st`,
which calls `lean_internal_get_rc`; the single-threaded branch of
`lean_is_exclusive` calls `lean_internal_get_rc` once more. Every nested call
is filled with the execution of its generated-C body (`IsStExecution`,
`IsSharedExecution.GetRcBodyExecution`), so callers receive one closed
execution certificate for either branch of `lean_is_exclusive`.

The frame structures below contain only model operations and function-entry
facts. Every internal call is supplied by a concrete generated-C body.
-/

namespace CertiLean.EmitC.IsExclusiveConcreteExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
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
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType memory =
      some objectValue
  classifyGetRc :
    model.classifyFunction (ids.getRcFunctionExpression ids.getRc).typeOf =
      some
        ([ids.objectPointerType], signedIntType,
          Clight.defaultCallingConvention)
  getRcResolution :
    InternalFunctionExecution.Resolution model locals memory ids.getRc
      (ids.unaryFunctionType signedIntType) (getRcFunction ids)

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
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType memory =
      some objectValue
  classifyIsSt :
    model.classifyFunction (isStFunctionExpression ids).typeOf =
      some
        ([ids.objectPointerType], boolType,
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

end CertiLean.EmitC.IsExclusiveConcreteExecution
