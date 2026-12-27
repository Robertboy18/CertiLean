/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Assemble

/-!
# Constructor projection helpers

The Clight of Lean's constructor getters (`lean_to_ctor`, `lean_ctor_obj_cptr`,
`lean_ctor_get` and the scalar getters) on the pinned target, the certificates that a
header boundary and an assembled program input contain them, and the execution
resources of their bodies.
-/

@[expose] public section

/-!
## Pinned Clight shape of constructor projection helpers

This module records the CompCert 3.18 Clight generated from the release
preprocessed Lean 4.37.0 constructor getters on the pinned x86-64 target:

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

namespace CertiLean.EmitC.ProjectionHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType uint8Type uint16Type uint32Type uint64Type
  float32Type float64Type)

/-- `lean_object **`, the type of the object-field pointer returned by `lean_ctor_obj_cptr`. -/
def objectPointerPointerType (ids : Identifiers) : Clight.CType :=
  .pointer ids.objectPointerType Clight.noAttr

/-- `lean_ctor_object`, the constructor composite `ids.ctorComposite`. -/
def ctorType (ids : Identifiers) : Clight.CType :=
  .struct ids.ctorComposite Clight.noAttr

/-- `lean_ctor_object *`. -/
def ctorPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (ctorType ids) Clight.noAttr

/-- The flexible array member `lean_object * m_objs[]` of `lean_ctor_object`, as the zero-length
array type of `lean_object *`. -/
def objectArrayType (ids : Identifiers) : Clight.CType :=
  .array ids.objectPointerType 0 Clight.noAttr

/-- `uint8_t *`, the byte pointer through which the scalar getters add their byte offset. -/
def bytePointerType : Clight.CType :=
  .pointer uint8Type Clight.noAttr

export CertiLean.EmitC.ToClight (pointerType)

/-- The function type with the one parameter type `argument` and the result type `result`, at the
default calling convention. -/
def unaryFunctionType
    (argument result : Clight.CType) : Clight.CType :=
  .function [argument] result Clight.defaultCallingConvention

/-- The type `result (lean_object *, unsigned)` of a constructor getter: an object and a 32-bit
index or byte offset. -/
def getterFunctionType
    (ids : Identifiers)
    (result : Clight.CType) : Clight.CType :=
  .function [ids.objectPointerType, uint32Type] result
    Clight.defaultCallingConvention

/-- The parameter `i` of `lean_ctor_get` and `lean_ctor_get_usize` as an `unsigned` temporary. -/
def indexArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.indexParameter uint32Type

/-- The parameter `offset` of a typed scalar getter as an `unsigned` temporary. -/
def offsetArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.offsetParameter uint32Type

/-- The designator of `lean_to_ctor`, of type `lean_ctor_object *(lean_object *)`. -/
def toCtorFunctionExpression (ids : Identifiers) : Clight.Expr :=
  .variable ids.toCtor
    (unaryFunctionType ids.objectPointerType (ctorPointerType ids))

/-- The designator of `lean_ctor_obj_cptr`, of type `lean_object **(lean_object *)`. -/
def objectPointerDataFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.objectPointerData
    (unaryFunctionType
      ids.objectPointerType (objectPointerPointerType ids))

/-- The call temporary `$t` (`ids.callTemporary`) at `lean_object **`: the result of
`lean_ctor_obj_cptr` inside a getter. -/
def objectPointerDataTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.callTemporary (objectPointerPointerType ids)

/-- The call temporary `$t` (`ids.callTemporary`) at `lean_ctor_object *`: the result of
`lean_to_ctor` inside `lean_ctor_obj_cptr`. -/
def toCtorTemporary (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.callTemporary (ctorPointerType ids)

/-- The call `$t = lean_to_ctor(o);` of `lean_ctor_obj_cptr`, with `o` a temporary. -/
def toCtorCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary)
    (toCtorFunctionExpression ids) [ids.objectArgument]

/-- The Clight of `lean_to_ctor`: `return (lean_ctor_object *) o;`. `NDEBUG` removes the source
assertion. -/
def toCtorFunction (ids : Identifiers) : Clight.Function where
  returnType := ctorPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
  variables := []
  temporaries := []
  body :=
    .return
      (some (.cast ids.objectArgument (ctorPointerType ids)))

/-- The Clight of `lean_ctor_obj_cptr`: `$t = lean_to_ctor(o); return $t->m_objs;`, with the call
temporary `$t` at `lean_ctor_object *`. `NDEBUG` removes the source assertion. -/
def objectPointerDataFunction (ids : Identifiers) : Clight.Function where
  returnType := objectPointerPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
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

/-- The call `$t = lean_ctor_obj_cptr(o);` that begins every getter, with `o` a temporary. -/
def objectPointerDataCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary)
    (objectPointerDataFunctionExpression ids) [ids.objectArgument]

/-- The pointer `$t + i` to the object field `i`, over the data pointer `$t` returned by
`lean_ctor_obj_cptr`. -/
def indexedObjectPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add (objectPointerDataTemporary ids) (indexArgument ids)
    (objectPointerPointerType ids)

/-- The byte pointer `(uint8_t *) $t + offset` of the typed scalar getters. -/
def byteOffsetPointer (ids : Identifiers) : Clight.Expr :=
  .binary .add
    (.cast (objectPointerDataTemporary ids) bytePointerType)
    (offsetArgument ids) bytePointerType

/-- The read `*((T *) ((uint8_t *) $t + offset))` of a scalar field at the type `type`. -/
def typedScalarRead
    (ids : Identifiers)
    (type : Clight.CType) : Clight.Expr :=
  .dereference
    (.cast (byteOffsetPointer ids) (pointerType type))
    type

/-- The Clight of `lean_ctor_get`: `$t = lean_ctor_obj_cptr(o); return $t[i];`, the index read as
`*($t + i)`. `NDEBUG` removes the source assertion. -/
def objectGetFunction (ids : Identifiers) : Clight.Function where
  returnType := ids.objectPointerType
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.objectParameter, ids.objectPointerType),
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
            ids.objectPointerType)))

/-- The Clight of `lean_ctor_get_usize`:
`$t = lean_ctor_obj_cptr(o); return *((size_t *) ($t + i));`, with `size_t` the 64-bit unsigned
type. `NDEBUG` removes the source assertion. -/
def usizeGetFunction (ids : Identifiers) : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.objectParameter, ids.objectPointerType),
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

/-- The Clight of the typed scalar getter `lean_ctor_get_<T>` at the result type `result`:
`$t = lean_ctor_obj_cptr(o); return *((T *) ((uint8_t *) $t + offset));`. `NDEBUG` removes the
source assertion. -/
def scalarGetFunction
    (ids : Identifiers)
    (result : Clight.CType) : Clight.Function where
  returnType := result
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.objectParameter, ids.objectPointerType),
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

/-- `lean_ctor_get_uint8`: `scalarGetFunction` at `uint8_t`. -/
def uint8GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint8Type

/-- `lean_ctor_get_uint16`: `scalarGetFunction` at `uint16_t`. -/
def uint16GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint16Type

/-- `lean_ctor_get_uint32`: `scalarGetFunction` at `uint32_t`. -/
def uint32GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint32Type

/-- `lean_ctor_get_uint64`: `scalarGetFunction` at `uint64_t`. -/
def uint64GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids uint64Type

/-- `lean_ctor_get_float`: `scalarGetFunction` at `double`. -/
def floatGetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids float64Type

/-- `lean_ctor_get_float32`: `scalarGetFunction` at `float`. -/
def float32GetFunction (ids : Identifiers) : Clight.Function :=
  scalarGetFunction ids float32Type

/-- The `lean_ctor_object` composite: the header `lean_object m_header` and the flexible array
`lean_object * m_objs[]`, kept as a zero-length array. -/
def ctorComposite (ids : Identifiers) :
    Clight.CompositeDefinition where
  name := ids.ctorComposite
  kind := .struct
  members := [
    .plain ids.headerField ids.objectType,
    .plain ids.objectsField (objectArrayType ids)
  ]
  attr := Clight.noAttr

/-- The ten getter helpers as internal functions at their identifiers: `lean_to_ctor`,
`lean_ctor_obj_cptr`, `lean_ctor_get`, `lean_ctor_get_usize` and the six typed scalar getters. -/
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
    context.leanObjectType = ids.objectType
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
    ids.composite ∈ header.compositeTypes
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

/-- The assembled CompCert program input contains the `lean_object` and `lean_ctor_object`
composites and the ten internal getter definitions of `definitions`. -/
structure ProgramInputCertificate
    (program : Clight.ProgramInput)
    (ids : Identifiers) : Prop where
  objectCompositeMember :
    ids.composite ∈ program.compositeTypes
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

end CertiLean.EmitC.ProjectionHeaderClight

/-!
## Execution of the pinned constructor projection helpers

This section states the execution resources of the internal Clight helpers
shared by Lean's generated constructor projections, along the release-header
call chain reconstructed in `ProjectionHeaderClight`:

* `lean_to_ctor`
* `lean_ctor_obj_cptr`
* the object, `size_t`, and typed scalar getters

The semantic premises name individual CompCert operations. No helper call is
treated as an external action.
-/

namespace CertiLean.EmitC.ProjectionExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open ProjectionHeaderClight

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

/-- Given an `ObjectPointerDataFieldExecution` and the call temporary holding `ctorValue`, the
return expression `$t->m_objs` of `lean_ctor_obj_cptr` evaluates to `fieldValue`. -/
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
    model.dereference ids.objectPointerType memory resultBlock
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

end CertiLean.EmitC.ProjectionExecution
/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.ProjectionHeaderClight.definitions
