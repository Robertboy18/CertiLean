/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.ListEntries
public import CertiLean.Runtime.Header.Nat

import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.ToString.Basic
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The runtime header boundary

The reconstructed `lean.h` as part of the complete generated program: the internal
`lean_box` helper, and the boundary that closes module initialization and the
process entry point over the runtime names they use.
-/

@[expose] public section

/-!
## Lean runtime boundary for complete generated Clight programs

This module closes the generated program over the Lean 4.37.0 runtime names
used by module initialization and the process entry point. `lean_box`,
`lean_io_result_mk_ok`, `lean_usize_to_nat` and `lean_unsigned_to_nat` use their
independently reconstructed header bodies. The remaining operations are named
external semantic boundaries with the exact types used by the generated calls.
-/

namespace CertiLean.EmitC.RuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ToClight (Result)

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint16Type uint64Type
  float32Type float64Type)
export CertiLean.EmitC.InitializationHeaderClight (uint32Type objectPointerType
  objectSetParameters)

/-- The Clight type `void *`. -/
def voidPointerType : Clight.CType :=
  .pointer .void Clight.noAttr

/-- The Clight type of C `char`: an 8-bit integer with the signedness of `char` on the
context's target. -/
def charType (context : ToClight.Context) : Clight.CType :=
  .int .i8 context.target.charSignedness
    Clight.noAttr

/-- The Clight type `char *` (of `charType context`); the header also gives it to the string
parameters that `lean.h` declares `char const *`. -/
def charPointerType (context : ToClight.Context) : Clight.CType :=
  .pointer (charType context) Clight.noAttr

/-- The Clight type `char **` of `argv`. -/
def argumentVectorType (context : ToClight.Context) : Clight.CType :=
  .pointer (charPointerType context) Clight.noAttr

/-- The Clight function type `lean_object *(int, char **)` of the `main_fn` callback that
`lean_run_main` receives. -/
def runMainFunctionType (context : ToClight.Context) : Clight.CType :=
  .function [signedIntType, argumentVectorType context]
    (objectPointerType context) Clight.defaultCallingConvention

/-- The Clight type of a pointer to `runMainFunctionType context`, the first parameter type of
`lean_run_main`. -/
def runMainPointerType (context : ToClight.Context) : Clight.CType :=
  .pointer (runMainFunctionType context) Clight.noAttr

/-- A runtime function that a header declares as a Clight external function: its C name, its
Clight parameter types and its Clight result type. `externalFundef` gives its external fundef. -/
structure ExternalSpec where
  name : String
  arguments : List Clight.CType
  result : Clight.CType

/--
The pinned Lean 4.37.0 runtime header exposes fixed closure-application
entry points for arities one through sixteen.
-/
def closureMaxArgs : Nat :=
  16

/-- External declaration of one fixed-arity closure application. -/
def closureApplySmallSpec
    (context : ToClight.Context)
    (arity : Nat) : ExternalSpec :=
  {
    name := "lean_apply_" ++ toString arity
    arguments :=
      List.replicate (arity + 1) (objectPointerType context)
    result := objectPointerType context
  }

/--
The sixteen fixed-arity declarations in pinned-header order: `closureApplySmallSpec context arity`
for the arities `1` to `closureMaxArgs`. The list is the literal that `entries%` generates from that
map when this definition is elaborated, with the names `"lean_apply_1"` to `"lean_apply_16"` as
string literals and the argument lists as list literals, so evaluating it builds no name.
`closureApplySmallSpecs_eq_map` is the equation with the map, by `rfl`.
-/
def closureApplySmallSpecs
    (context : ToClight.Context) : List ExternalSpec :=
  entries% ((List.range closureMaxArgs).map fun offset =>
    closureApplySmallSpec context (offset + 1))

/-- `closureApplySmallSpecs` is `closureApplySmallSpec` mapped over the arities `1` to
`closureMaxArgs`. -/
theorem closureApplySmallSpecs_eq_map
    (context : ToClight.Context) :
    closureApplySmallSpecs context =
      (List.range closureMaxArgs).map fun offset =>
        closureApplySmallSpec context (offset + 1) :=
  -- Reduce the generated names privately. Their string conversions are opaque to importers.
  by rfl

/-- External declaration of the array-taking closure application. -/
def closureApplyManySpec
    (context : ToClight.Context) : ExternalSpec :=
  {
    name := "lean_apply_m"
    arguments := [
      objectPointerType context,
      uint32Type,
      .pointer (objectPointerType context) Clight.noAttr
    ]
    result := objectPointerType context
  }

/--
Semantic-boundary declaration used for the pinned static-inline
`lean_alloc_closure` helper.
-/
def closureAllocationSpec
    (context : ToClight.Context) : ExternalSpec :=
  {
    name := "lean_alloc_closure"
    arguments := [voidPointerType, uint32Type, uint32Type]
    result := objectPointerType context
  }

/--
Semantic-boundary declaration used for the pinned static-inline
`lean_closure_set` helper.
-/
def closureSetSpec
    (context : ToClight.Context) : ExternalSpec :=
  {
    name := "lean_closure_set"
    arguments := [objectPointerType context, uint32Type,
      objectPointerType context]
    result := .void
  }

/--
`lean_once_cell_t`: the structure of the composite the context names `lean_once_cell_t`
(`OnceCellClight.type`), or `void` for a context that names none, on which every header build
fails at `OnceCellClight.identifiers`.
-/
def onceCellType (context : ToClight.Context) : Clight.CType :=
  match context.identifier OnceCellClight.typeName with
  | some composite => .struct composite Clight.noAttr
  | none => .void

/--
`lean_object *lean_obj_once_cold(lean_object **loc, lean_once_cell_t *tok,
lean_object *(*init)(void))` (lean.h:3819), the cold path of the header body `lean_obj_once`
(lean.h:3821-3826), defined in `object.cpp` of the runtime library. `lean_obj_once` calls it only
when the state of `tok` is not 1, so a read of a warm once cell never calls it.
-/
def onceColdSpec (context : ToClight.Context) : ExternalSpec where
  name := "lean_obj_once_cold"
  arguments := [.pointer (objectPointerType context) Clight.noAttr,
    .pointer (onceCellType context) Clight.noAttr,
    .pointer (.function [] (objectPointerType context) Clight.defaultCallingConvention)
      Clight.noAttr]
  result := objectPointerType context

/-- The Clight type of the slot of the scalar once read `kind` (`lean.h` lines 3828-3889):
`uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`, `size_t` of the context, `float` and `double`. -/
def scalarOnceSlotType (context : ToClight.Context) :
    OnceHeaderClight.ScalarOnceKind → Clight.CType
  | .uint8 => uint8Type
  | .uint16 => uint16Type
  | .uint32 => uint32Type
  | .uint64 => uint64Type
  | .usize => InitializationHeaderClight.sizeType context
  | .float32 => float32Type
  | .float => float64Type

/--
The cold path of the scalar once read `kind` (`lean.h` lines 3828-3889), defined in `object.cpp`
of the runtime library: for `kind = .uint8`, `uint8_t lean_uint8_once_cold(uint8_t *loc,
lean_once_cell_t *tok, uint8_t (*init)(void))` (lean.h:3828), and likewise for `uint16_t`,
`uint32_t`, `uint64_t`, `size_t`, `float` and `double` (`scalarOnceSlotType`; the cold paths
`lean_float32_once_cold` and `lean_float_once_cold` of the `float` and `double` slots are at
lean.h:3873 and lean.h:3882). The read `lean_uint8_once` and the others call it only when the
state of `tok` is not 1, as `lean_obj_once` calls `onceColdSpec`.
-/
def scalarOnceColdSpec (context : ToClight.Context)
    (kind : OnceHeaderClight.ScalarOnceKind) : ExternalSpec where
  name := kind.onceColdName
  arguments := [.pointer (scalarOnceSlotType context kind) Clight.noAttr,
    .pointer (onceCellType context) Clight.noAttr,
    .pointer (.function [] (scalarOnceSlotType context kind) Clight.defaultCallingConvention)
      Clight.noAttr]
  result := scalarOnceSlotType context kind

/-- The fixed table of runtime functions that `build` declares as Clight external functions,
besides `lean_alloc_ctor` and `lean_ctor_set` (which `build` declares on its own) and before the
imported initialization functions: the 41 rows listed here (from
`lean_internal_panic_unreachable` to `lean_io_result_show_error`), the sixteen `lean_apply_<n>`
(`closureApplySmallSpecs`), `lean_apply_m`, `lean_alloc_closure`, `lean_closure_set`,
`lean_obj_once_cold`, and the cold paths of the seven scalar once reads. `lean.h` defines several
of them `static inline` (among them `lean_inc`, `lean_dec`, the constructor setters and the scalar
box and unbox helpers). -/
def externalSpecs (context : ToClight.Context) :
    List ExternalSpec :=
  let object := objectPointerType context
  let size := InitializationHeaderClight.sizeType context
  [
    ⟨"lean_internal_panic_unreachable", [], .void⟩,
    ⟨"lean_io_result_is_error", [object], boolType⟩,
    ⟨"lean_inc", [object], .void⟩,
    ⟨"lean_inc_ref", [object], .void⟩,
    ⟨"lean_inc_n", [object, size], .void⟩,
    ⟨"lean_inc_ref_n", [object, size], .void⟩,
    ⟨"lean_dec", [object], .void⟩,
    ⟨"lean_dec_ref", [object], .void⟩,
    ⟨"lean_dec_ref_known", [object, uint32Type], .void⟩,
    ⟨"lean_del_object", [object], .void⟩,
    ⟨"lean_ctor_set_tag", [object, uint8Type], .void⟩,
    ⟨"lean_ctor_set_usize", [object, uint32Type, size], .void⟩,
    ⟨"lean_ctor_set_float", [object, uint32Type, float64Type], .void⟩,
    ⟨"lean_ctor_set_float32", [object, uint32Type, float32Type], .void⟩,
    ⟨"lean_ctor_set_uint8", [object, uint32Type, uint8Type], .void⟩,
    ⟨"lean_ctor_set_uint16", [object, uint32Type, uint16Type], .void⟩,
    ⟨"lean_ctor_set_uint32", [object, uint32Type, uint32Type], .void⟩,
    ⟨"lean_ctor_set_uint64", [object, uint32Type, uint64Type], .void⟩,
    ⟨"lean_box_uint32", [uint32Type], object⟩,
    ⟨"lean_box_uint64", [uint64Type], object⟩,
    ⟨"lean_box_usize", [size], object⟩,
    ⟨"lean_box_float", [float64Type], object⟩,
    ⟨"lean_box_float32", [float32Type], object⟩,
    ⟨"lean_unbox", [object], size⟩,
    ⟨"lean_unbox_uint32", [object], uint32Type⟩,
    ⟨"lean_unbox_uint64", [object], uint64Type⟩,
    ⟨"lean_unbox_usize", [object], size⟩,
    ⟨"lean_unbox_float", [object], float64Type⟩,
    ⟨"lean_unbox_float32", [object], float32Type⟩,
    ⟨"lean_mark_persistent", [object], .void⟩,
    ⟨"lean_mk_string_unchecked",
      [charPointerType context, size, size], object⟩,
    ⟨"lean_mk_string", [charPointerType context], object⟩,
    ⟨"lean_cstr_to_nat", [charPointerType context], object⟩,
    ⟨"lean_big_usize_to_nat", [size], object⟩,
    ⟨"lean_io_mark_end_initialization", [], .void⟩,
    ⟨"lean_io_result_is_ok", [object], boolType⟩,
    ⟨"lean_init_task_manager", [], .void⟩,
    ⟨"lean_run_main",
      [runMainPointerType context, signedIntType,
        argumentVectorType context],
      object⟩,
    ⟨"lean_finalize_task_manager", [], .void⟩,
    ⟨"lean_io_result_get_value", [object], object⟩,
    ⟨"lean_io_result_show_error", [object], .void⟩
  ] ++ closureApplySmallSpecs context ++
    [closureApplyManySpec context, closureAllocationSpec context,
      closureSetSpec context, onceColdSpec context] ++
    OnceHeaderClight.ScalarOnceKind.all.map (scalarOnceColdSpec context)

/-- The external declaration of the imported module initialization function `name`: one
`uint8_t` parameter and result `lean_object *`. -/
def importedInitializationSpec
    (context : ToClight.Context)
    (name : String) : ExternalSpec :=
  {
    name
    arguments := [uint8Type]
    result := objectPointerType context
  }

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/--
The external declarations of the imported initialization functions, each name once, in the order of its first
occurrence, the duplicates found by comparing the bytes of the names. Every runtime header appends it to its own
external declarations (`withInitializers`); `importedInitializationSpecs_eq` is its form with the
default string equality.
-/
def importedInitializationSpecs
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    List ExternalSpec :=
  importedInitializationFunctions.eraseDups.map (importedInitializationSpec context)

end ByteComparisons

/-- `importedInitializationSpecs` with the default string equality: its duplicate removal by bytes is
`List.eraseDups`. -/
theorem importedInitializationSpecs_eq
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    importedInitializationSpecs context importedInitializationFunctions =
      importedInitializationFunctions.eraseDups.map (importedInitializationSpec context) := by
  rw [importedInitializationSpecs, Utf8.beq_eq]

/-- The external declarations `specifications` of a runtime header followed by the imported initialization
functions (`importedInitializationSpecs`). Every runtime header declares `withInitializers` of its own
`externalSpecs`. -/
def withInitializers
    (specifications : List ExternalSpec)
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    List ExternalSpec :=
  specifications ++ importedInitializationSpecs context importedInitializationFunctions

/-- `withInitializers` with the default string equality: its duplicate removal by bytes is
`List.eraseDups`. -/
theorem withInitializers_eq
    (specifications : List ExternalSpec)
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    withInitializers specifications context importedInitializationFunctions =
      specifications ++
        importedInitializationFunctions.eraseDups.map
          (importedInitializationSpec context) := by
  rw [withInitializers, importedInitializationSpecs_eq]

/-- The Clight external fundef of the declaration `specification`: `ToClight.externalFunction`
of its name at its signature, with its parameter and result types, under the default calling
convention. -/
def externalFundef
    (context : ToClight.Context)
    (specification : ExternalSpec) : Clight.Fundef :=
  let convention := Clight.defaultCallingConvention
  let signature :=
    ToClight.externalSignature specification.arguments
      specification.result convention
  .external
    (ToClight.externalFunction context specification.name signature)
    specification.arguments specification.result convention

set_option backward.match.sparseCases false in
/-- The header entry of the declaration `specification`: the identifier that the context assigns
to its name, paired with `externalFundef context specification`. Fails with `missingIdentifier`
when the context assigns none. -/
def lowerExternal
    (context : ToClight.Context)
    (specification : ExternalSpec) :
    Result (Clight.Ident × Clight.GlobDef) := do
  let some identifier := context.identifier specification.name
    | throw (.missingIdentifier specification.name)
  pure (identifier,
    .function (externalFundef context specification))

/--
One successful `mapM` retains the exact lowered declaration of every member
of its input specification list.
-/
theorem lowerExternal_mem_of_mapM
    (context : ToClight.Context)
    {specifications : List ExternalSpec}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {specification : ExternalSpec}
    (member : specification ∈ specifications)
    (lowered :
      specifications.mapM (lowerExternal context) =
        .ok definitions) :
    ∃ identifier,
      context.identifier specification.name = some identifier ∧
        (identifier, .function (externalFundef context specification)) ∈
          definitions := by
  obtain ⟨definition, definitionMember, hheadDefinition⟩ :=
    EmitC.Readiness.mapM_ok_exists_output lowered member
  lowering_cases hheadDefinition [lowerExternal] with identifier
  subst hheadDefinition
  exact ⟨identifier, hidentifier, definitionMember⟩

/-- The reconstructed runtime header for the imported initialization functions
`importedInitializationFunctions`: the `lean_once_cell_t` composite; as definitions, the internal
bodies of `lean_box`, `lean_io_result_mk_ok`, `lean_usize_to_nat` and `lean_unsigned_to_nat`, the
external fundefs of `lean_alloc_ctor` and `lean_ctor_set`, then the lowered external declarations
of `withInitializers (externalSpecs context)`; as public names, `lean_alloc_ctor`, `lean_ctor_set`
and the external declarations, in that order. Fails when the context lacks one of the identifiers
it resolves. -/
def build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    Result Program.HeaderBoundary := do
  let onceCellIds ← OnceCellClight.identifiers context
  let ids ← identifiers context
  let literalIds ← LiteralInlineClight.identifiers context
  let externalDefinitions ←
    (withInitializers (externalSpecs context)
      context importedInitializationFunctions).mapM
        (lowerExternal context)
  let definitions := [
    (ids.box,
      .function (.internal
        (InitializationHeaderClight.boxFunction context ids))),
    (ids.mkOk,
      .function (.internal
        (InitializationHeaderClight.mkOkFunction context ids))),
    (literalIds.usizeToNat,
      .function (.internal
        (LiteralInlineClight.usizeToNatFunction context ids literalIds))),
    (literalIds.unsignedToNat,
      .function (.internal
        (LiteralInlineClight.unsignedToNatFunction context literalIds))),
    (ids.allocCtor,
      .function
        (InitializationHeaderClight.allocCtorFundef context)),
    (ids.ctorSet,
      .function
        (InitializationHeaderClight.ctorSetFundef context))
  ] ++ externalDefinitions
  pure {
    compositeTypes := [OnceCellClight.composite onceCellIds]
    definitions
    publicInDefinitionOrder :=
      [ids.allocCtor, ids.ctorSet] ++
        externalDefinitions.map Prod.fst
  }

/--
Name resolution and header membership for one runtime external
declaration.
-/
structure ExternalBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (specification : ExternalSpec) where
  identifier : Clight.Ident
  identifier_eq :
    context.identifier specification.name = some identifier
  member :
    (identifier, .function (externalFundef context specification)) ∈
      header.definitions

/--
Successful construction of the reconstructed runtime header supplies an
exact certificate for every fixed external specification.
-/
theorem externalBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (specification : ExternalSpec)
    (specificationMember :
      specification ∈ externalSpecs context)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (ExternalBoundaryCertificate context header specification) := by
  lowering_cases built [build] with _ _ _ externalDefinitions
  subst built
  have allMember :
      specification ∈
        withInitializers (externalSpecs context)
          context importedInitializationFunctions := by
    unfold withInitializers
    exact List.mem_append_left _ specificationMember
  obtain ⟨identifier, identifier_eq, definitionMember⟩ :=
    lowerExternal_mem_of_mapM
      context allMember hexternalDefinitions
  exact ⟨{
    identifier
    identifier_eq
    member := List.mem_append_right _ definitionMember
  }⟩

end CertiLean.EmitC.RuntimeHeaderClight

/-!
## Internal boxing helper in the reconstructed Lean runtime header

The reconstructed runtime header defines `lean_box` (`static inline` in `lean.h`)
as an internal Clight function. This module isolates that exact program boundary
from any instruction that happens to call it:

* the resolved runtime-header identifier;
* membership of the exact internal fundef;
* agreement of the fundef and generated-call types.

Lowering and execution are handled by `Box` and `BoxExecution`.
-/

namespace CertiLean.EmitC.BoxHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_box`. -/
def boxName : String :=
  "lean_box"

/-- The identifiers of `InitializationHeaderClight.Identifiers`, which include `lean_box` and its
parameter `n`. -/
abbrev Identifiers :=
  InitializationHeaderClight.Identifiers

/-- The Clight function type `lean_object *(size_t)` of `lean_box`. -/
def boxFunctionType
    (context : ToClight.Context) : Clight.CType :=
  InitializationHeaderClight.boxFunctionType context

/-- The internal Clight body of `lean_box` (`InitializationHeaderClight.boxFunction`): it returns
its `size_t` parameter shifted left by one with the low bit set, cast to `lean_object *`. -/
def boxFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function :=
  InitializationHeaderClight.boxFunction context ids

/-- Box-only view of the reconstructed runtime header. -/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  ids : Identifiers
  initialization :
    InitializationHeaderClight.HeaderBoundaryCertificate
      context header ids

namespace HeaderBoundaryCertificate

/-- The identifier of `lean_box` recorded by the certificate. -/
def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.ids.box

/-- The context assigns `certificate.boxIdentifier` to the name `lean_box`. -/
theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier boxName = some certificate.boxIdentifier := by
  simpa [boxName, boxIdentifier] using
    certificate.initialization.boxIdentifier_eq

/-- `header.definitions` contains the internal body `boxFunction` of `lean_box` at
`certificate.boxIdentifier`. -/
theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.boxIdentifier,
      .function (.internal (boxFunction context certificate.ids))) ∈
        header.definitions := by
  simpa [boxIdentifier, boxFunction] using
    certificate.initialization.boxMember

end HeaderBoundaryCertificate

/-- The Clight type of the internal body of `lean_box` is `boxFunctionType context`,
`lean_object *(size_t)`. -/
theorem boxFunction_type
    (context : ToClight.Context)
    (ids : Identifiers) :
    ClightSemantics.functionType (boxFunction context ids) =
      boxFunctionType context := by
  rfl

end CertiLean.EmitC.BoxHeaderClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.RuntimeHeaderClight.externalFundef
