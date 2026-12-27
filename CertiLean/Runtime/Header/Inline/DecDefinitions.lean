/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.ObjectIdentifiers

/-!
# The internal `lean_dec` below `ToClight.Function`

The Clight1 body of `lean_dec` (`DataRuntimeHeaderClight.decFunction`, the release slice's
`CtorReleaseHeaderClight.decFunction` restored by `Clight1Header.withoutLiftedLocals`) and the
identifier packages that `DataRuntimeHeaderClight.identifiers` resolves it over: those of the
projection, inline, initialization, release and reference-count slices. They only need the
Clight syntax and the frontend context of `Runtime.Lowering.Basic`, so this module sits below
`ToClight.Function`. `OfNatClight.ofBitVecUnit` is a unit with this body.
Each declaration keeps the name and the statement it had in its slice's module
(Runtime/Header/Clight1.lean, Box.lean, Basic.lean, Projection.lean, Main.lean, Release.lean and
Data.lean, which import this module through Box.lean and Projection.lean). The proofs about them
stay in those modules, except the three lemmas of `Clight1.RestoreLiftedBindings`, which move with
its block, and the body equation `Clight1Execution.RefCount.decFunction_body` of the Clight1
`lean_dec`.
-/

@[expose] public section

/-!
## Restore source bindings before `SimplLocals`

CompCert's `clightgen` exporter runs `SimplLocals`, so eligible parameters and
source locals appear as Clight temporaries in exported fixtures. The complete
backend theorem instead begins with Clight1, before that pass: parameters and
non-lifted source locals live in memory and are read through `Evar`.

This module reconstructs that source-stage shape when the caller supplies the
exact list of source locals lifted by `SimplLocals`. It is deliberately not a
general inverse of `SimplLocals`: compiler-created temporaries must be omitted
from `liftedVariables`.
-/

namespace CertiLean.EmitC.Clight1.RestoreLiftedBindings

open CertiLean.CompCert.V318

/-- A source binding: an identifier with its Clight type. -/
abbrev Binding := Clight.Ident × Clight.CType

/-- Look up a source binding by identifier. -/
def bindingType? : List Binding → Clight.Ident → Option Clight.CType
  | [], _ => none
  | (name, type) :: bindings, target =>
      if name = target then
        some type
      else
        bindingType? bindings target

/-- Whether an identifier belongs to the supplied source bindings. -/
def containsIdentifier (bindings : List Binding)
    (target : Clight.Ident) : Bool :=
  bindings.any fun binding => decide (binding.1 = target)

/--
Restore expression reads of known parameters and lifted source locals from
temporary reads to memory-variable reads.
-/
def expression (bindings : List Binding) : Clight.Expr → Clight.Expr
  | .constInt bits type => .constInt bits type
  | .constFloat bits type => .constFloat bits type
  | .constSingle bits type => .constSingle bits type
  | .constLong bits type => .constLong bits type
  | .variable name type => .variable name type
  | .tempVariable name type =>
      match bindingType? bindings name with
      | some sourceType => .variable name sourceType
      | none => .tempVariable name type
  | .dereference pointer type =>
      .dereference (expression bindings pointer) type
  | .addressOf value type =>
      .addressOf (expression bindings value) type
  | .unary operation value type =>
      .unary operation (expression bindings value) type
  | .binary operation left right type =>
      .binary operation
        (expression bindings left)
        (expression bindings right)
        type
  | .cast value type =>
      .cast (expression bindings value) type
  | .field value name type =>
      .field (expression bindings value) name type
  | .sizeOf measuredType resultType =>
      .sizeOf measuredType resultType
  | .alignOf measuredType resultType =>
      .alignOf measuredType resultType

mutual

  /--
  Restore statement occurrences. Assignments to lifted source locals become
  memory assignments; call-result and other compiler temporaries remain
  `Sset` targets.
  -/
  def statement (bindings : List Binding) :
      Clight.Statement → Clight.Statement
    | .skip => .skip
    | .assign left right =>
        .assign (expression bindings left) (expression bindings right)
    | .setTemp name value =>
        match bindingType? bindings name with
        | some sourceType =>
            .assign
              (.variable name sourceType)
              (expression bindings value)
        | none =>
            .setTemp name (expression bindings value)
    | .call result function arguments =>
        .call result
          (expression bindings function)
          (arguments.map (expression bindings))
    | .builtin result function typeArguments arguments =>
        .builtin result function typeArguments
          (arguments.map (expression bindings))
    | .sequence first second =>
        .sequence
          (statement bindings first)
          (statement bindings second)
    | .ifThenElse condition thenBranch elseBranch =>
        .ifThenElse
          (expression bindings condition)
          (statement bindings thenBranch)
          (statement bindings elseBranch)
    | .loop body increment =>
        .loop
          (statement bindings body)
          (statement bindings increment)
    | .break => .break
    | .continue => .continue
    | .return value =>
        .return (value.map (expression bindings))
    | .switch discriminant cases =>
        .switch
          (expression bindings discriminant)
          (labeledStatements bindings cases)
    | .label name body =>
        .label name (statement bindings body)
    | .goto name => .goto name

  /-- Restore every statement nested below a switch label. -/
  def labeledStatements (bindings : List Binding) :
      Clight.LabeledStatements → Clight.LabeledStatements
    | .nil => .nil
    | .cons value body tail =>
        .cons value
          (statement bindings body)
          (labeledStatements bindings tail)

end

/-- Remove exactly the source locals restored to the function variable list. -/
def remainingTemporaries
    (liftedVariables temporaries : List Binding) : List Binding :=
  temporaries.filter fun binding =>
    !containsIdentifier liftedVariables binding.1

/--
Reconstruct a Clight1 function from a post-`SimplLocals` fixture and an exact
list of the source locals that the pass lifted. Parameters are always restored
because Clight1 function entry allocates them in memory.
-/
def function
    (liftedVariables : List Binding)
    (postSimplLocals : Clight.Function) : Clight.Function :=
  let bindings := postSimplLocals.parameters ++ liftedVariables
  {
    postSimplLocals with
    variables := liftedVariables ++ postSimplLocals.variables
    temporaries :=
      remainingTemporaries liftedVariables postSimplLocals.temporaries
    body := statement bindings postSimplLocals.body
  }

/-- Restore an internal function definition and preserve external definitions. -/
def fundef
    (liftedVariables : List Binding) : Clight.Fundef → Clight.Fundef
  | .internal internalFunction =>
      .internal (function liftedVariables internalFunction)
  | .external externalFunction arguments result callingConvention =>
      .external externalFunction arguments result callingConvention

/-- Restore a function global and preserve variable globals. -/
def globDef
    (liftedVariables : List Binding) : Clight.GlobDef → Clight.GlobDef
  | .function definition =>
      .function (fundef liftedVariables definition)
  | .variable globalVariable =>
      .variable globalVariable

/-- Restore one named global definition. -/
def definition
    (liftedVariables : List Binding)
    (entry : Clight.Ident × Clight.GlobDef) :
    Clight.Ident × Clight.GlobDef :=
  (entry.1, globDef liftedVariables entry.2)

/-- Restore a definition list whose internal functions have no lifted locals. -/
def definitionsWithoutLiftedLocals
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    List (Clight.Ident × Clight.GlobDef) :=
  definitions.map (definition [])

/--
Reconstructing a definition list with no lifted source locals preserves the
membership of every definition after applying the same reconstruction.
-/
theorem definition_mem_definitionsWithoutLiftedLocals
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {entry : Clight.Ident × Clight.GlobDef}
    (member : entry ∈ definitions) :
    definition [] entry ∈ definitionsWithoutLiftedLocals definitions :=
  List.mem_map.mpr ⟨entry, member, rfl⟩

/-- The restored function keeps the parameters of the post-`SimplLocals` function. -/
@[simp]
theorem function_parameters
    (liftedVariables : List Binding)
    (postSimplLocals : Clight.Function) :
    (function liftedVariables postSimplLocals).parameters =
      postSimplLocals.parameters := by
  rfl

/-- The restored function's variables are `liftedVariables` followed by the variables of the
post-`SimplLocals` function. -/
@[simp]
theorem function_variables
    (liftedVariables : List Binding)
    (postSimplLocals : Clight.Function) :
    (function liftedVariables postSimplLocals).variables =
      liftedVariables ++ postSimplLocals.variables := by
  rfl

end CertiLean.EmitC.Clight1.RestoreLiftedBindings

namespace CertiLean.EmitC.InitializationHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Identifiers of the initialization slice: `lean_box` and its parameter `n`,
`lean_io_result_mk_ok` with its parameter `a`, its result local `r` and its allocation temporary,
and `lean_alloc_ctor` and `lean_ctor_set`. -/
structure Identifiers where
  box : Clight.Ident
  boxParameter : Clight.Ident
  mkOk : Clight.Ident
  mkOkParameter : Clight.Ident
  mkOkResult : Clight.Ident
  mkOkAllocTemporary : Clight.Ident
  allocCtor : Clight.Ident
  ctorSet : Clight.Ident

end CertiLean.EmitC.InitializationHeaderClight

namespace CertiLean.EmitC.RuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ToClight (Result)

set_option backward.match.sparseCases false in
/-- Resolve the initialization-slice identifiers from the frontend context: the names `lean_box`,
`n`, `lean_io_result_mk_ok`, `a`, `r`, `lean_alloc_ctor` and `lean_ctor_set`, and fresh
identifier 0 as the allocation temporary of `lean_io_result_mk_ok`. Fails with the first missing
name or fresh identifier. -/
def identifiers
    (context : ToClight.Context) :
    Result InitializationHeaderClight.Identifiers := do
  let some box := context.identifier "lean_box"
    | throw (.missingIdentifier "lean_box")
  let some boxParameter := context.identifier "n"
    | throw (.missingIdentifier "n")
  let some mkOk := context.identifier "lean_io_result_mk_ok"
    | throw (.missingIdentifier "lean_io_result_mk_ok")
  let some mkOkParameter := context.identifier "a"
    | throw (.missingIdentifier "a")
  let some mkOkResult := context.identifier "r"
    | throw (.missingIdentifier "r")
  let some mkOkAllocTemporary := context.freshIdentifier 0
    | throw (.missingFreshIdentifier 0)
  let some allocCtor := context.identifier "lean_alloc_ctor"
    | throw (.missingIdentifier "lean_alloc_ctor")
  let some ctorSet := context.identifier "lean_ctor_set"
    | throw (.missingIdentifier "lean_ctor_set")
  pure {
    box
    boxParameter
    mkOk
    mkOkParameter
    mkOkResult
    mkOkAllocTemporary
    allocCtor
    ctorSet
  }

end CertiLean.EmitC.RuntimeHeaderClight

namespace CertiLean.EmitC.ProjectionHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Identifiers of the projection slice: the object-header identifiers, the `lean_ctor_object`
composite with its fields `m_header` and `m_objs`, the parameters `i` and `offset`, one call
temporary, and the helpers `lean_to_ctor`, `lean_ctor_obj_cptr`, `lean_ctor_get` and the scalar
getters `lean_ctor_get_usize` through `lean_ctor_get_float32`. -/
structure Identifiers extends ObjectHeaderIdentifiers where
  ctorComposite : Clight.Ident
  headerField : Clight.Ident
  objectsField : Clight.Ident
  indexParameter : Clight.Ident
  offsetParameter : Clight.Ident
  callTemporary : Clight.Ident
  toCtor : Clight.Ident
  objectPointerData : Clight.Ident
  objectGet : Clight.Ident
  usizeGet : Clight.Ident
  uint8Get : Clight.Ident
  uint16Get : Clight.Ident
  uint32Get : Clight.Ident
  uint64Get : Clight.Ident
  floatGet : Clight.Ident
  float32Get : Clight.Ident

end CertiLean.EmitC.ProjectionHeaderClight

namespace CertiLean.EmitC.GeneratedMain.InlineHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ToClight (Result)

/--
One identifier package for the object-tag helpers, projection helpers, and
the three generated-main inline functions. The object and field atoms occur
only in `projection`, and `objectTagIdentifiers` reuses them definitionally.
`inlineCallTemporary` (`_t'1`) receives the call result of each inline
function; in `lean_unbox_uint32` that is the 32-bit branch, and the LP64
`lean_unbox` result lands in `secondCallTemporary` (`_t'2`).
-/
structure Identifiers where
  projection : ProjectionHeaderClight.Identifiers
  isScalar : Clight.Ident
  unbox : Clight.Ident
  pointerTag : Clight.Ident
  objectTag : Clight.Ident
  unboxTemporary : Clight.Ident
  pointerTagTemporary : Clight.Ident
  isScalarTemporary : Clight.Ident
  resultParameter : Clight.Ident
  inlineCallTemporary : Clight.Ident
  secondCallTemporary : Clight.Ident
  unboxUInt32 : Clight.Ident
  resultIsOk : Clight.Ident
  resultGetValue : Clight.Ident

set_option backward.match.sparseCases false in
/-- The identifier the frontend context assigns to the C name `name`, or the error
`missingIdentifier name`. -/
def resolveIdentifier
    (context : ToClight.Context)
    (name : String) : Result Clight.Ident := do
  let some identifier := context.identifier name
    | throw (.missingIdentifier name)
  pure identifier

set_option backward.match.sparseCases false in
/-- The fresh identifier number `index` of the frontend context, or the error
`missingFreshIdentifier index`. -/
def resolveFreshIdentifier
    (context : ToClight.Context)
    (index : Nat) : Result Clight.Ident := do
  let some identifier := context.freshIdentifier index
    | throw (.missingFreshIdentifier index)
  pure identifier

/--
Resolve the shared header package from the frontend context.
Local CompCert temporaries may reuse an atom across different functions;
three distinct atoms are retained for the multi-temporary `lean_obj_tag`, and
the first two for `lean_unbox_uint32`.
-/
def identifiers
    (context : ToClight.Context) : Result Identifiers := do
  let objectComposite ← resolveIdentifier context "lean_object"
  let ctorComposite ← resolveIdentifier context "lean_ctor_object"
  let referenceCountField ← resolveIdentifier context "m_rc"
  let scalarSizeField ← resolveIdentifier context "m_cs_sz"
  let otherField ← resolveIdentifier context "m_other"
  let tagField ← resolveIdentifier context "m_tag"
  let headerField ← resolveIdentifier context "m_header"
  let objectsField ← resolveIdentifier context "m_objs"
  let objectParameter ← resolveIdentifier context "o"
  let indexParameter ← resolveIdentifier context "i"
  let offsetParameter ← resolveIdentifier context "offset"
  let resultParameter ← resolveIdentifier context "r"
  let toCtor ← resolveIdentifier context "lean_to_ctor"
  let objectPointerData ←
    resolveIdentifier context "lean_ctor_obj_cptr"
  let objectGet ← resolveIdentifier context "lean_ctor_get"
  let usizeGet ← resolveIdentifier context "lean_ctor_get_usize"
  let uint8Get ← resolveIdentifier context "lean_ctor_get_uint8"
  let uint16Get ← resolveIdentifier context "lean_ctor_get_uint16"
  let uint32Get ← resolveIdentifier context "lean_ctor_get_uint32"
  let uint64Get ← resolveIdentifier context "lean_ctor_get_uint64"
  let floatGet ← resolveIdentifier context "lean_ctor_get_float"
  let float32Get ← resolveIdentifier context "lean_ctor_get_float32"
  let isScalar ← resolveIdentifier context "lean_is_scalar"
  let unbox ← resolveIdentifier context "lean_unbox"
  let pointerTag ← resolveIdentifier context "lean_ptr_tag"
  let objectTag ← resolveIdentifier context "lean_obj_tag"
  let unboxUInt32 ← resolveIdentifier context "lean_unbox_uint32"
  let resultIsOk ← resolveIdentifier context "lean_io_result_is_ok"
  let resultGetValue ←
    resolveIdentifier context "lean_io_result_get_value"
  let firstTemporary ← resolveFreshIdentifier context 0
  let secondTemporary ← resolveFreshIdentifier context 1
  let thirdTemporary ← resolveFreshIdentifier context 2
  pure {
    projection := {
      objectComposite
      ctorComposite
      referenceCountField
      scalarSizeField
      otherField
      tagField
      headerField
      objectsField
      objectParameter
      indexParameter
      offsetParameter
      callTemporary := firstTemporary
      toCtor
      objectPointerData
      objectGet
      usizeGet
      uint8Get
      uint16Get
      uint32Get
      uint64Get
      floatGet
      float32Get
    }
    isScalar
    unbox
    pointerTag
    objectTag
    unboxTemporary := firstTemporary
    pointerTagTemporary := secondTemporary
    isScalarTemporary := thirdTemporary
    resultParameter
    inlineCallTemporary := firstTemporary
    secondCallTemporary := secondTemporary
    unboxUInt32
    resultIsOk
    resultGetValue
  }

end CertiLean.EmitC.GeneratedMain.InlineHeaderClight

namespace CertiLean.EmitC.GeneratedMain.Clight1Header

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Restore a post-`SimplLocals` function with no lifted source locals. -/
def withoutLiftedLocals (function : Clight.Function) : Clight.Function :=
  Clight1.RestoreLiftedBindings.function [] function

end CertiLean.EmitC.GeneratedMain.Clight1Header

namespace CertiLean.EmitC.CtorReleaseHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType uint8Type)

/--
Identifiers of the release slice. In `lean_dec_ref`,
`projection.callTemporary` (`_t'1`) receives the count tested against zero and
`secondCallTemporary` (`_t'2`) the count tested against one.
-/
structure Identifiers where
  projection : ProjectionHeaderClight.Identifiers
  box : InitializationHeaderClight.Identifiers
  isScalar : Clight.Ident
  getRc : Clight.Ident
  subRc : Clight.Ident
  subParameter : Clight.Ident
  decRefCold : Clight.Ident
  decRef : Clight.Ident
  dec : Clight.Ident
  release : Clight.Ident
  objectsLocal : Clight.Ident
  secondCallTemporary : Clight.Ident

/-- The Clight expression naming `lean_is_scalar` at its type `uint8_t (lean_object *)`. -/
def isScalarFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.isScalar (ids.projection.unaryFunctionType uint8Type)

/-- The post-`SimplLocals` call `_t'1 = lean_is_scalar(o)` of `lean_dec`, with `o` read as a
temporary and the result stored in `projection.callTemporary`. -/
def isScalarCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.projection.callTemporary)
    (isScalarFunctionExpression ids) [ids.projection.objectArgument]

/-- The read of the `lean_is_scalar` result `projection.callTemporary` at type `uint8_t`. -/
def scalarCondition (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.projection.callTemporary uint8Type

/-- The Clight expression naming `lean_dec_ref` at its type `void (lean_object *)`. -/
def decRefFunctionExpression
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.decRef (ids.projection.unaryFunctionType .void)

/-- The post-`SimplLocals` call `lean_dec_ref(o)` of `lean_dec`, with `o` read as a temporary and
no result. -/
def decRefCall (ids : Identifiers) : Clight.Statement :=
  .call none (decRefFunctionExpression ids) [ids.projection.objectArgument]

/-- The post-`SimplLocals` Clight body of `lean_dec`, of type `void (lean_object *)` with one
`uint8_t` temporary: it calls `lean_is_scalar(o)` and calls `lean_dec_ref(o)` when the result is
zero, transcribing the `lean.h` definition
```c
static inline void LEAN_ALWAYS_INLINE lean_dec(lean_object * o) { if (!lean_is_scalar(o)) lean_dec_ref(o); }
```
-/
def decFunction (ids : Identifiers) : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := [
    (ids.projection.objectParameter, ids.projection.objectPointerType)
  ]
  variables := []
  temporaries := [
    (ids.projection.callTemporary, uint8Type)
  ]
  body :=
    .sequence
      (isScalarCall ids)
      (.ifThenElse
        (.unary .notBool (scalarCondition ids) signedIntType)
        (decRefCall ids)
        .skip)

end CertiLean.EmitC.CtorReleaseHeaderClight

namespace CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.ToClight (Result)

/--
Identifiers of the reference-count bodies: those of the release slice of
`CtorReleaseHeaderClight` and the two exclusivity helpers.
-/
structure Identifiers where
  release : CtorReleaseHeaderClight.Identifiers
  isSt : Clight.Ident
  isExclusive : Clight.Ident

/--
Resolve the identifiers of the reference-count bodies. The layout, the object
parameter, `lean_is_scalar` and the two call temporaries are those of the
inline slice, and `box` is the initialization slice; the other names are
resolved from the frontend context.
-/
def identifiers
    (context : ToClight.Context)
    (inlineIds : InlineHeaderClight.Identifiers)
    (initializationIds : InitializationHeaderClight.Identifiers) :
    Result Identifiers := do
  let getRc ←
    InlineHeaderClight.resolveIdentifier context "lean_internal_get_rc"
  let subRc ←
    InlineHeaderClight.resolveIdentifier context "lean_internal_sub_rc"
  let subParameter ← InlineHeaderClight.resolveIdentifier context "sub"
  let decRefCold ←
    InlineHeaderClight.resolveIdentifier context "lean_dec_ref_cold"
  let decRef ← InlineHeaderClight.resolveIdentifier context "lean_dec_ref"
  let dec ← InlineHeaderClight.resolveIdentifier context "lean_dec"
  let ctorRelease ←
    InlineHeaderClight.resolveIdentifier context "lean_ctor_release"
  let objectsLocal ← InlineHeaderClight.resolveIdentifier context "objs"
  let isSt ← InlineHeaderClight.resolveIdentifier context "lean_is_st"
  let isExclusive ←
    InlineHeaderClight.resolveIdentifier context "lean_is_exclusive"
  pure {
    release := {
      projection := inlineIds.projection
      box := initializationIds
      isScalar := inlineIds.isScalar
      getRc
      subRc
      subParameter
      decRefCold
      decRef
      dec
      release := ctorRelease
      objectsLocal
      secondCallTemporary := inlineIds.secondCallTemporary }
    isSt
    isExclusive }

/-- Clight1 `lean_dec`. -/
def decFunction
    (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals (CtorReleaseHeaderClight.decFunction ids)

/-- Resolve the Clight1 `lean_dec` definition with the same identifier tables as the runtime header. -/
def decEntry (context : ToClight.Context) : Result (Clight.Ident × Clight.Function) := do
  let inlineIds ← InlineHeaderClight.identifiers context
  let initializationIds ← RuntimeHeaderClight.identifiers context
  let ids ← identifiers context inlineIds initializationIds
  pure (ids.release.dec, decFunction ids.release)

end CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

open CertiLean.CompCert.V318

/-- The Clight1 read of the parameter `o`. -/
def objectArgument (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Expr :=
  .variable ids.projection.objectParameter ids.projection.objectPointerType

/-- The Clight1 call `t = lean_is_scalar(o)` of `lean_dec`. -/
def isScalarCall (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Statement :=
  .call (some ids.projection.callTemporary)
    (CtorReleaseHeaderClight.isScalarFunctionExpression ids) [objectArgument ids]

/-- The Clight1 call `lean_dec_ref(o)` of `lean_dec`. -/
def decRefCall (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Statement :=
  .call none (CtorReleaseHeaderClight.decRefFunctionExpression ids) [objectArgument ids]

/-- The Clight1 body of `lean_dec`, when its call temporary is not the parameter `o`. -/
theorem decFunction_body (ids : CtorReleaseHeaderClight.Identifiers)
    (callDistinct :
      ids.projection.callTemporary ≠ ids.projection.objectParameter) :
    (DataRuntimeHeaderClight.decFunction ids).body =
      .sequence (isScalarCall ids)
        (.ifThenElse
          (.unary .notBool (CtorReleaseHeaderClight.scalarCondition ids)
            ScalarClight.signedIntType)
          (decRefCall ids) .skip) := by
  simp [DataRuntimeHeaderClight.decFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    CtorReleaseHeaderClight.decFunction,
    CtorReleaseHeaderClight.isScalarCall,
    CtorReleaseHeaderClight.decRefCall,
    CtorReleaseHeaderClight.scalarCondition,
    CtorReleaseHeaderClight.isScalarFunctionExpression,
    CtorReleaseHeaderClight.decRefFunctionExpression,
    ObjectHeaderIdentifiers.objectArgument,
    isScalarCall, decRefCall, objectArgument, Ne.symm callDistinct]

end CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.Clight1.RestoreLiftedBindings.containsIdentifier
  CertiLean.EmitC.Clight1.RestoreLiftedBindings.definition CertiLean.EmitC.Clight1.RestoreLiftedBindings.globDef
  CertiLean.EmitC.Clight1.RestoreLiftedBindings.remainingTemporaries
