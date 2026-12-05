/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Assemble

/-!
# Constructor projection helpers

The Clight of Lean's constructor getters (`lean_to_ctor`, `lean_ctor_obj_cptr`,
`lean_ctor_get` and the scalar getters) on the pinned target, their executions, and
their resolution in an assembled program.
-/

/-!
## Pinned Clight shape of constructor projection helpers

This module records the CompCert 3.18 Clight generated from the release
preprocessed Lean 4.35.0 constructor getters on the pinned x86-64 target:

* `lean_to_ctor`
* `lean_ctor_obj_cptr`
* `lean_ctor_get`
* `lean_ctor_get_usize`
* the six typed scalar getters

The definitions follow the output of CompCert 3.18's frontend.
Release builds define `NDEBUG`, so the source assertions do not contribute
Clight statements. The definitions below retain both anonymous composite
layouts, the zero-length flexible-array normalization, every generated
temporary, cast, pointer addition, and typed dereference.
-/

namespace LeanCodegen.EmitC.ProjectionHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarClight (signedIntType uint8Type uint16Type uint32Type uint64Type
  float32Type float64Type)

def objectPointerPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (objectPointerType ids) Clight.noAttr

def ctorType (ids : Identifiers) : Clight.CType :=
  .struct ids.ctorComposite Clight.noAttr

def ctorPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (ctorType ids) Clight.noAttr

def objectArrayType (ids : Identifiers) : Clight.CType :=
  .array (objectPointerType ids) 0 Clight.noAttr

def bytePointerType : Clight.CType :=
  .pointer uint8Type Clight.noAttr

export LeanCodegen.EmitC.ToClight (pointerType)

def unaryFunctionType
    (argument result : Clight.CType) : Clight.CType :=
  .function [argument] result Clight.defaultCallingConvention

def getterFunctionType
    (ids : Identifiers)
    (result : Clight.CType) : Clight.CType :=
  .function [objectPointerType ids, uint32Type] result
    Clight.defaultCallingConvention

def indexArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.indexParameter uint32Type

def offsetArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.offsetParameter uint32Type

def toCtorFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.toCtor
    (unaryFunctionType (objectPointerType ids) (ctorPointerType ids))

def objectPointerDataFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.objectPointerData
    (unaryFunctionType
      (objectPointerType ids) (objectPointerPointerType ids))

def objectPointerDataTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.callTemporary (objectPointerPointerType ids)

def toCtorTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.callTemporary (ctorPointerType ids)

def toCtorCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary)
    (toCtorFunctionExpression ids) [objectArgument ids]

def toCtorFunction (ids : Identifiers) : Clight.Function where
  returnType := ctorPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := []
  body :=
    .return
      (some (.cast (objectArgument ids) (ctorPointerType ids)))

def objectPointerDataFunction (ids : Identifiers) : Clight.Function where
  returnType := objectPointerPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, objectPointerType ids)]
  variables := []
  temporaries := [(ids.callTemporary, ctorPointerType ids)]
  body :=
    .sequence
      (toCtorCall ids)
      (.return
        (some
          (.field
            (.dereference (toCtorTemporary ids) (ctorType ids))
            ids.objectsField (objectArrayType ids))))

def objectPointerDataCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary)
    (objectPointerDataFunctionExpression ids) [objectArgument ids]

def indexedObjectPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add (objectPointerDataTemporary ids) (indexArgument ids)
    (objectPointerPointerType ids)

def byteOffsetPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add
    (.cast (objectPointerDataTemporary ids) bytePointerType)
    (offsetArgument ids) bytePointerType

def typedScalarRead
    (ids : Identifiers)
    (type : Clight.CType) : Clight.Expr :=
  .dereference
    (.cast (byteOffsetPointer ids) (pointerType type))
    type

def objectGetFunction (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.objectParameter, objectPointerType ids),
    (ids.indexParameter, uint32Type)
  ]
  variables := []
  temporaries := [
    (ids.callTemporary, objectPointerPointerType ids)
  ]
  body :=
    .sequence
      (objectPointerDataCall ids)
      (.return
        (some
          (.dereference (indexedObjectPointer ids)
            (objectPointerType ids))))

def usizeGetFunction (ids : Identifiers) : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.objectParameter, objectPointerType ids),
    (ids.indexParameter, uint32Type)
  ]
  variables := []
  temporaries := [
    (ids.callTemporary, objectPointerPointerType ids)
  ]
  body :=
    .sequence
      (objectPointerDataCall ids)
      (.return
        (some
          (.dereference
            (.cast (indexedObjectPointer ids) (pointerType uint64Type))
            uint64Type)))

def scalarGetFunction
    (ids : Identifiers)
    (result : Clight.CType) : Clight.Function where
  returnType := result
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.objectParameter, objectPointerType ids),
    (ids.offsetParameter, uint32Type)
  ]
  variables := []
  temporaries := [
    (ids.callTemporary, objectPointerPointerType ids)
  ]
  body :=
    .sequence
      (objectPointerDataCall ids)
      (.return (some (typedScalarRead ids result)))

def uint8GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint8Type

def uint16GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint16Type

def uint32GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint32Type

def uint64GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint64Type

def floatGetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids float64Type

def float32GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids float32Type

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

def ctorComposite (ids : Identifiers) :
    Clight.CompositeDefinition where
  name := ids.ctorComposite
  kind := .struct
  members := [
    .plain ids.headerField (objectType ids),
    .plain ids.objectsField (objectArrayType ids)
  ]
  attr := Clight.noAttr

def definitions (ids : Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.toCtor, .function (.internal (toCtorFunction ids))),
  (ids.objectPointerData,
    .function (.internal (objectPointerDataFunction ids))),
  (ids.objectGet, .function (.internal (objectGetFunction ids))),
  (ids.usizeGet, .function (.internal (usizeGetFunction ids))),
  (ids.uint8Get, .function (.internal (uint8GetFunction ids))),
  (ids.uint16Get, .function (.internal (uint16GetFunction ids))),
  (ids.uint32Get, .function (.internal (uint32GetFunction ids))),
  (ids.uint64Get, .function (.internal (uint64GetFunction ids))),
  (ids.floatGet, .function (.internal (floatGetFunction ids))),
  (ids.float32Get, .function (.internal (float32GetFunction ids)))
]

/--
The reconstructed release-header boundary contains the exact composite
layouts and internal getter definitions extracted from the pinned frontend.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : Identifiers) : Prop where
  pointerBits :
    context.target.pointerBits = 64
  leanObjectType :
    context.leanObjectType = objectType ids
  objectParameterIdentifier_eq :
    context.identifier "o" = some ids.objectParameter
  indexParameterIdentifier_eq :
    context.identifier "i" = some ids.indexParameter
  offsetParameterIdentifier_eq :
    context.identifier "offset" = some ids.offsetParameter
  toCtorIdentifier_eq :
    context.identifier "lean_to_ctor" = some ids.toCtor
  objectPointerDataIdentifier_eq :
    context.identifier "lean_ctor_obj_cptr" =
      some ids.objectPointerData
  objectGetIdentifier_eq :
    context.identifier "lean_ctor_get" = some ids.objectGet
  usizeGetIdentifier_eq :
    context.identifier "lean_ctor_get_usize" = some ids.usizeGet
  uint8GetIdentifier_eq :
    context.identifier "lean_ctor_get_uint8" = some ids.uint8Get
  uint16GetIdentifier_eq :
    context.identifier "lean_ctor_get_uint16" = some ids.uint16Get
  uint32GetIdentifier_eq :
    context.identifier "lean_ctor_get_uint32" = some ids.uint32Get
  uint64GetIdentifier_eq :
    context.identifier "lean_ctor_get_uint64" = some ids.uint64Get
  floatGetIdentifier_eq :
    context.identifier "lean_ctor_get_float" = some ids.floatGet
  float32GetIdentifier_eq :
    context.identifier "lean_ctor_get_float32" = some ids.float32Get
  objectCompositeMember :
    objectComposite ids ∈ header.compositeTypes
  ctorCompositeMember :
    ctorComposite ids ∈ header.compositeTypes
  toCtorMember :
    (ids.toCtor, .function (.internal (toCtorFunction ids))) ∈
      header.definitions
  objectPointerDataMember :
    (ids.objectPointerData,
      .function (.internal (objectPointerDataFunction ids))) ∈
        header.definitions
  objectGetMember :
    (ids.objectGet, .function (.internal (objectGetFunction ids))) ∈
      header.definitions
  usizeGetMember :
    (ids.usizeGet, .function (.internal (usizeGetFunction ids))) ∈
      header.definitions
  uint8GetMember :
    (ids.uint8Get, .function (.internal (uint8GetFunction ids))) ∈
      header.definitions
  uint16GetMember :
    (ids.uint16Get, .function (.internal (uint16GetFunction ids))) ∈
      header.definitions
  uint32GetMember :
    (ids.uint32Get, .function (.internal (uint32GetFunction ids))) ∈
      header.definitions
  uint64GetMember :
    (ids.uint64Get, .function (.internal (uint64GetFunction ids))) ∈
      header.definitions
  floatGetMember :
    (ids.floatGet, .function (.internal (floatGetFunction ids))) ∈
      header.definitions
  float32GetMember :
    (ids.float32Get, .function (.internal (float32GetFunction ids))) ∈
      header.definitions

structure ProgramInputCertificate
    (program : Clight.ProgramInput)
    (ids : Identifiers) : Prop where
  objectCompositeMember :
    objectComposite ids ∈ program.compositeTypes
  ctorCompositeMember :
    ctorComposite ids ∈ program.compositeTypes
  toCtorMember :
    (ids.toCtor, .function (.internal (toCtorFunction ids))) ∈
      program.definitions
  objectPointerDataMember :
    (ids.objectPointerData,
      .function (.internal (objectPointerDataFunction ids))) ∈
        program.definitions
  objectGetMember :
    (ids.objectGet, .function (.internal (objectGetFunction ids))) ∈
      program.definitions
  usizeGetMember :
    (ids.usizeGet, .function (.internal (usizeGetFunction ids))) ∈
      program.definitions
  uint8GetMember :
    (ids.uint8Get, .function (.internal (uint8GetFunction ids))) ∈
      program.definitions
  uint16GetMember :
    (ids.uint16Get, .function (.internal (uint16GetFunction ids))) ∈
      program.definitions
  uint32GetMember :
    (ids.uint32Get, .function (.internal (uint32GetFunction ids))) ∈
      program.definitions
  uint64GetMember :
    (ids.uint64Get, .function (.internal (uint64GetFunction ids))) ∈
      program.definitions
  floatGetMember :
    (ids.floatGet, .function (.internal (floatGetFunction ids))) ∈
      program.definitions
  float32GetMember :
    (ids.float32Get, .function (.internal (float32GetFunction ids))) ∈
      program.definitions

end LeanCodegen.EmitC.ProjectionHeaderClight

/-!
## Execution of the pinned constructor projection helpers

This module proves the internal Clight execution shared by Lean's generated
constructor projections. The proofs follow the exact release-header call
chain reconstructed in `ProjectionHeaderClight`:

* `lean_to_ctor`
* `lean_ctor_obj_cptr`
* the object, `size_t`, and typed scalar getters

The semantic premises name individual CompCert operations. No helper call is
treated as an external action.
-/

namespace LeanCodegen.EmitC.ProjectionExecution

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open ProjectionHeaderClight

export LeanCodegen.EmitC.Clight1.InternalExecution (InternalFunctionResolution)

/-- The concrete operations performed by the exact `lean_to_ctor` body. -/
structure ToCtorBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue ctorValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (toCtorFunction ids) [objectValue] memory
      locals temps memory
  objectParameter :
    temps ids.objectParameter = some objectValue
  pointerCast :
    model.cast objectValue (objectPointerType ids)
        (ctorPointerType ids) memory =
      some ctorValue
  returnCast :
    model.cast ctorValue (ctorPointerType ids)
        (ctorPointerType ids) memory =
      some ctorValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

/--
The concrete field operation at the end of `lean_ctor_obj_cptr`.

The returned flexible-array lvalue is evaluated by reference and then cast to
the helper's `lean_object **` return type, exactly as in Clight.
-/
structure ObjectPointerDataFieldExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (ctorValue fieldValue resultValue : model.Value) : Type where
  ctorBlock : model.Block
  ctorOffset : model.Offset
  fieldDelta : model.Offset
  fieldBitfield : model.Bitfield
  ctorValue_eq :
    ctorValue = model.pointerValue ctorBlock ctorOffset
  structByReference :
    model.dereference (ctorType ids) memory ctorBlock ctorOffset
      model.fullBitfield (model.pointerValue ctorBlock ctorOffset)
  fieldOffset :
    model.structFieldOffset ids.ctorComposite ids.objectsField =
      some (fieldDelta, fieldBitfield)
  fieldLoad :
    model.dereference (objectArrayType ids) memory ctorBlock
      (model.addOffset ctorOffset fieldDelta) fieldBitfield fieldValue
  returnCast :
    model.cast fieldValue (objectArrayType ids)
        (objectPointerPointerType ids) memory =
      some resultValue

theorem ObjectPointerDataFieldExecution.evaluation
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {ctorValue fieldValue resultValue : model.Value}
    (execution :
      ObjectPointerDataFieldExecution model ids locals temps memory
        ctorValue fieldValue resultValue)
    (temporary :
      temps ids.callTemporary = some ctorValue) :
    ClightSemantics.EvalExpr model locals temps memory
      (.field
        (.dereference (toCtorTemporary ids) (ctorType ids))
        ids.objectsField (objectArrayType ids))
      fieldValue := by
  have temporaryEvaluation :
      ClightSemantics.EvalExpr model locals temps memory
        (toCtorTemporary ids)
        (model.pointerValue execution.ctorBlock execution.ctorOffset) := by
    apply ClightSemantics.EvalExpr.temp
    simpa [execution.ctorValue_eq] using temporary
  have ctorEvaluation :
      ClightSemantics.EvalExpr model locals temps memory
        (.dereference (toCtorTemporary ids) (ctorType ids))
        (model.pointerValue execution.ctorBlock execution.ctorOffset) :=
    .lvalue
      (.dereference temporaryEvaluation)
      execution.structByReference
  exact
    .lvalue
      (.structField ctorEvaluation rfl execution.fieldOffset)
      execution.fieldLoad

/--
Execution resources for the exact `lean_ctor_obj_cptr` helper.
-/
structure ObjectPointerDataBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (objectValue ctorValue fieldValue resultValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (objectPointerDataFunction ids) [objectValue] memory
      locals temps memory
  objectParameter :
    temps ids.objectParameter = some objectValue
  argumentCast :
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory =
      some objectValue
  classifyToCtor :
    model.classifyFunction (toCtorFunctionExpression ids).typeOf =
      some
        ([objectPointerType ids], ctorPointerType ids,
          Clight.defaultCallingConvention)
  toCtorResolution :
    InternalFunctionResolution model locals memory ids.toCtor
      (unaryFunctionType (objectPointerType ids) (ctorPointerType ids))
      (toCtorFunction ids)
  toCtorCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (toCtorFunction ids) objectValue ctorValue ids.callTemporary
      locals temps memory memory
  field :
    ObjectPointerDataFieldExecution model ids locals
      (temps.set ids.callTemporary ctorValue) memory ctorValue
      fieldValue resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) memory memory

/--
The common call prefix of every exact projection getter.

The second incoming argument is retained abstractly because object and
`size_t` getters call it an index, while scalar getters call it a byte
offset. The shared prefix passes only the object argument to
`lean_ctor_obj_cptr`.
-/
structure GetterCallExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (function : Clight.Function)
    (objectValue secondValue dataPointerValue : model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry function [objectValue, secondValue] memory
      locals temps memory
  objectParameter :
    temps ids.objectParameter = some objectValue
  argumentCast :
    model.cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory =
      some objectValue
  classifyObjectPointerData :
    model.classifyFunction
        (objectPointerDataFunctionExpression ids).typeOf =
      some
        ([objectPointerType ids], objectPointerPointerType ids,
          Clight.defaultCallingConvention)
  objectPointerDataResolution :
    InternalFunctionResolution model locals memory
      ids.objectPointerData
      (unaryFunctionType
        (objectPointerType ids) (objectPointerPointerType ids))
      (objectPointerDataFunction ids)
  objectPointerDataCallee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (objectPointerDataFunction ids) objectValue dataPointerValue
      ids.callTemporary locals temps memory memory

/-- A common getter prefix followed by one exact return expression. -/
structure GetterBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (function : Clight.Function)
    (returnExpression : Clight.Expr)
    (objectValue secondValue dataPointerValue expressionValue
      resultValue : model.Value)
    (memory : model.Memory) : Type where
  call :
    GetterCallExecution model functionEntry ids function objectValue
      secondValue dataPointerValue memory
  returnEvaluation :
    ClightSemantics.EvalExpr model call.locals
      (call.temps.set ids.callTemporary dataPointerValue) memory
      returnExpression expressionValue
  returnCast :
    model.cast expressionValue returnExpression.typeOf
        function.returnType memory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals call.locals) memory memory

/-- The exact indexed object-pointer read performed by `lean_ctor_get`. -/
structure ObjectReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (dataPointerValue indexValue loadedValue : model.Value) : Type where
  resultBlock : model.Block
  resultOffset : model.Offset
  indexParameter :
    temps ids.indexParameter = some indexValue
  callTemporary_ne_indexParameter :
    ids.callTemporary ≠ ids.indexParameter
  pointerAddition :
    model.binary .add dataPointerValue
        (objectPointerPointerType ids)
        indexValue uint32Type memory =
      some (model.pointerValue resultBlock resultOffset)
  load :
    model.dereference (objectPointerType ids) memory resultBlock
      resultOffset model.fullBitfield loadedValue

/-- The exact typed `size_t` read performed by `lean_ctor_get_usize`. -/
structure USizeReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (dataPointerValue indexValue loadedValue : model.Value) : Type where
  indexedBlock : model.Block
  indexedOffset : model.Offset
  typedBlock : model.Block
  typedOffset : model.Offset
  indexParameter :
    temps ids.indexParameter = some indexValue
  callTemporary_ne_indexParameter :
    ids.callTemporary ≠ ids.indexParameter
  pointerAddition :
    model.binary .add dataPointerValue
        (objectPointerPointerType ids)
        indexValue uint32Type memory =
      some (model.pointerValue indexedBlock indexedOffset)
  typedPointerCast :
    model.cast (model.pointerValue indexedBlock indexedOffset)
        (objectPointerPointerType ids) (pointerType uint64Type) memory =
      some (model.pointerValue typedBlock typedOffset)
  load :
    model.dereference uint64Type memory typedBlock typedOffset
      model.fullBitfield loadedValue

/--
The exact byte-offset and typed read shared by the six scalar projection
helpers.
-/
structure ScalarReadExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (resultType : Clight.CType)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (dataPointerValue offsetValue loadedValue : model.Value) : Type where
  bytePointerValue : model.Value
  byteBlock : model.Block
  byteOffset : model.Offset
  typedBlock : model.Block
  typedOffset : model.Offset
  offsetParameter :
    temps ids.offsetParameter = some offsetValue
  callTemporary_ne_offsetParameter :
    ids.callTemporary ≠ ids.offsetParameter
  bytePointerCast :
    model.cast dataPointerValue (objectPointerPointerType ids)
        bytePointerType memory =
      some bytePointerValue
  byteAddition :
    model.binary .add bytePointerValue bytePointerType offsetValue
        uint32Type memory =
      some (model.pointerValue byteBlock byteOffset)
  typedPointerCast :
    model.cast (model.pointerValue byteBlock byteOffset)
        bytePointerType (pointerType resultType) memory =
      some (model.pointerValue typedBlock typedOffset)
  load :
    model.dereference resultType memory typedBlock typedOffset
      model.fullBitfield loadedValue

end LeanCodegen.EmitC.ProjectionExecution

/-!
## Assembled-program resolution for constructor projection helpers

This module connects the exact projection-helper definitions reconstructed in
`ProjectionHeaderClight` to the shared CompCert global-environment laws.
Every resolution below is derived from membership in one assembled
`Clight.ProgramInput`.
-/

namespace LeanCodegen.EmitC.ProjectionProgram

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

namespace Header

open ProjectionHeaderClight

/--
The assembled projection header and the concrete CompCert global environment
at one memory state.
-/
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

end LeanCodegen.EmitC.ProjectionProgram

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.ProjectionHeaderClight.definitions
