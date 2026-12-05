/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Basic

/-!
# External runtime helpers

One row per external `lean.h` function called by generated code: closure
application, deletion, generated-main operations, literals, object-field and scalar
setters, ownership increments and decrements, partial applications, `lean_run_main`,
scalar boxing, the constructor-tag and machine-word setters, and the unreachable
panic. Each row records the CompCert-facing declaration and its membership in the
complete reconstructed header.
-/

/-!
## Closure application in the reconstructed Lean runtime header

The pinned Lean 4.35.0 runtime header declares `lean_apply_1` through
`lean_apply_16` and the array-taking `lean_apply_m`. This module isolates
their exact CompCert-facing declarations and proves that every fixed arity in
the supported interval selects a declaration retained by the reconstructed
header.

The emitter uses a fixed helper only for a nonempty argument list
whose length is at most sixteen. Larger applications use `lean_apply_m`, whose
pinned runtime precondition is that the supplied count is greater than
sixteen. Later execution modules carry that branch fact explicitly.
-/

namespace LeanCodegen.EmitC.ClosureApplicationHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- A nonzero arity covered by the pinned fixed-application table. -/
structure FixedArity where
  value : Nat
  positive : 0 < value
  bounded : value ≤ RuntimeHeaderClight.closureMaxArgs

/-- Reconstructed-header specification of one fixed application. -/
def fixedSpec
    (context : ToClight.Context)
    (arity : FixedArity) :
    RuntimeHeaderClight.ExternalSpec :=
  RuntimeHeaderClight.closureApplySmallSpec context arity.value

/-- Clight function type of one fixed application. -/
def fixedFunctionType
    (context : ToClight.Context)
    (arity : FixedArity) : Clight.CType :=
  .function
    (List.replicate (arity.value + 1)
      (RuntimeHeaderClight.objectPointerType context))
    (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

/-- External fundef of one fixed application. -/
def fixedFundef
    (context : ToClight.Context)
    (arity : FixedArity) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (fixedSpec context arity)

theorem fixedFundef_type
    (context : ToClight.Context)
    (arity : FixedArity) :
    ClightSemantics.fundefType (fixedFundef context arity) =
      fixedFunctionType context arity := by
  rfl

/--
Every supported fixed arity occurs in the finite pinned declaration table.
-/
theorem fixedSpec_mem_smallSpecs
    (context : ToClight.Context)
    (arity : FixedArity) :
    fixedSpec context arity ∈
      RuntimeHeaderClight.closureApplySmallSpecs context := by
  rw [RuntimeHeaderClight.closureApplySmallSpecs_eq_map]
  unfold fixedSpec
  apply List.mem_map.mpr
  have positive := arity.positive
  have bounded : arity.value ≤ 16 := by
    simpa [RuntimeHeaderClight.closureMaxArgs] using arity.bounded
  refine ⟨arity.value - 1, List.mem_range.mpr ?_, ?_⟩
  · simpa [RuntimeHeaderClight.closureMaxArgs] using
      (show arity.value - 1 < 16 by omega)
  · exact congrArg
      (RuntimeHeaderClight.closureApplySmallSpec context)
      (by omega)

theorem fixedSpec_mem_externalSpecs
    (context : ToClight.Context)
    (arity : FixedArity) :
    fixedSpec context arity ∈
      RuntimeHeaderClight.externalSpecs context := by
  have member := fixedSpec_mem_smallSpecs context arity
  simp [RuntimeHeaderClight.externalSpecs, member]

/-- Reconstructed-header specification of `lean_apply_m`. -/
def manySpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  RuntimeHeaderClight.closureApplyManySpec context

/-- External fundef of `lean_apply_m`. -/
def manyFundef
    (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (manySpec context)

abbrev FixedHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (arity : FixedArity) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (fixedSpec context arity)

abbrev ManyHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (manySpec context)

end LeanCodegen.EmitC.ClosureApplicationHeaderClight

/-!
## Direct deletion in the reconstructed Lean runtime header

The LCNF emitter calls `lean_del_object` with the pinned
`lean.h` prototype `void (lean_object *)`. This module isolates the exact
CompCert-facing declaration retained by the reconstructed header.
-/

namespace LeanCodegen.EmitC.DeleteHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def name : String :=
  "lean_del_object"

def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [RuntimeHeaderClight.objectPointerType context], .void⟩

def fundef (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context)

theorem fundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (fundef context) =
      .function [RuntimeHeaderClight.objectPointerType context] .void
        Clight.defaultCallingConvention := by
  rfl

abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (spec context)

end LeanCodegen.EmitC.DeleteHeaderClight

/-!
## Generated-main runtime operations in the reconstructed header

The generated process entry uses a small fixed family of runtime operations
besides `lean_run_main` and ownership decrement, which have dedicated modules.
This module indexes that family once and exposes its exact CompCert-facing
declarations and reconstructed-header membership certificates.
-/

namespace LeanCodegen.EmitC.GeneratedMainRuntimeHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Fixed runtime operations used by generated-main control flow. -/
inductive Operation where
  | markEndInitialization
  | resultIsOk
  | initializeTaskManager
  | finalizeTaskManager
  | resultGetValue
  | unboxUInt32
  | resultShowError
  deriving Repr

/-- Pinned C name of a generated-main runtime operation. -/
def Operation.name : Operation → String
  | .markEndInitialization => "lean_io_mark_end_initialization"
  | .resultIsOk => "lean_io_result_is_ok"
  | .initializeTaskManager => "lean_init_task_manager"
  | .finalizeTaskManager => "lean_finalize_task_manager"
  | .resultGetValue => "lean_io_result_get_value"
  | .unboxUInt32 => "lean_unbox_uint32"
  | .resultShowError => "lean_io_result_show_error"

/-- Clight argument types of a generated-main runtime operation. -/
def Operation.arguments
    (context : ToClight.Context) : Operation → List Clight.CType
  | .markEndInitialization
  | .initializeTaskManager
  | .finalizeTaskManager =>
      []
  | .resultIsOk
  | .resultGetValue
  | .unboxUInt32
  | .resultShowError =>
      [RuntimeHeaderClight.objectPointerType context]

/-- Clight result type of a generated-main runtime operation. -/
def Operation.result
    (context : ToClight.Context) : Operation → Clight.CType
  | .markEndInitialization
  | .initializeTaskManager
  | .finalizeTaskManager
  | .resultShowError =>
      .void
  | .resultIsOk =>
      RuntimeHeaderClight.boolType
  | .resultGetValue =>
      RuntimeHeaderClight.objectPointerType context
  | .unboxUInt32 =>
      RuntimeHeaderClight.uint32Type

/-- Reconstructed runtime-header declaration of one indexed operation. -/
def Operation.spec
    (context : ToClight.Context)
    (operation : Operation) : RuntimeHeaderClight.ExternalSpec :=
  ⟨operation.name, operation.arguments context, operation.result context⟩

/-- Clight function type of one indexed operation. -/
def Operation.functionType
    (context : ToClight.Context)
    (operation : Operation) : Clight.CType :=
  .function (operation.arguments context) (operation.result context)
    Clight.defaultCallingConvention

/-- External function descriptor of one indexed operation. -/
def Operation.external
    (context : ToClight.Context)
    (operation : Operation) : Clight.ExternalFunction :=
  ToClight.externalFunction context operation.name
    (ToClight.externalSignature
      (operation.arguments context) (operation.result context)
      Clight.defaultCallingConvention)

/-- Reconstructed fundef of one indexed operation. -/
def Operation.fundef
    (context : ToClight.Context)
    (operation : Operation) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (operation.spec context)

theorem Operation.fundef_eq_external
    (context : ToClight.Context)
    (operation : Operation) :
    operation.fundef context =
      .external (operation.external context)
        (operation.arguments context) (operation.result context)
        Clight.defaultCallingConvention := by
  rfl

theorem Operation.fundef_type
    (context : ToClight.Context)
    (operation : Operation) :
    ClightSemantics.fundefType (operation.fundef context) =
      operation.functionType context := by
  rfl

/-- Every indexed operation occurs in the fixed runtime-header table. -/
theorem Operation.spec_mem_externalSpecs
    (context : ToClight.Context)
    (operation : Operation) :
    operation.spec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  cases operation <;>
    simp [Operation.spec, Operation.name, Operation.arguments,
      Operation.result, RuntimeHeaderClight.externalSpecs]

/-- Reconstructed-header boundary selected by one operation. -/
abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (operation : Operation) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (operation.spec context)

end LeanCodegen.EmitC.GeneratedMainRuntimeHeaderClight

/-!
## Literal operations in the reconstructed Lean runtime header

The emitter reaches three runtime operations while constructing
natural and string literals. Two are exported functions:

* `lean_cstr_to_nat(char const *)`;
* `lean_mk_string_unchecked(char const *, size_t, size_t)`.

The small-natural path first calls the pinned static-inline
`lean_unsigned_to_nat`. That helper delegates to static-inline
`lean_usize_to_nat`, whose large branch calls the exported
`lean_big_usize_to_nat(size_t)`. This module combines the exact inline bodies,
their internal `lean_box` dependency, and all exported declarations into one
runtime-header certificate.
-/

namespace LeanCodegen.EmitC.LiteralHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def cstrToNatName : String :=
  "lean_cstr_to_nat"

def mkStringUncheckedName : String :=
  "lean_mk_string_unchecked"

export LeanCodegen.EmitC.LiteralInlineClight (bigUSizeToNatName)

def cstrToNatSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨cstrToNatName,
    [RuntimeHeaderClight.charPointerType context],
    RuntimeHeaderClight.objectPointerType context⟩

def mkStringUncheckedSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨mkStringUncheckedName,
    [RuntimeHeaderClight.charPointerType context,
      InitializationHeaderClight.sizeType context,
      InitializationHeaderClight.sizeType context],
    RuntimeHeaderClight.objectPointerType context⟩

def bigUSizeToNatSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨bigUSizeToNatName,
    [InitializationHeaderClight.sizeType context],
    RuntimeHeaderClight.objectPointerType context⟩

def cstrToNatFundef
    (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (cstrToNatSpec context)

def mkStringUncheckedFundef
    (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context
    (mkStringUncheckedSpec context)

/-- The declaration `cstrToNatSpec context` is an entry of the fixed runtime-header
table, found by its position (`mem_by_index`): the proof compares none of the
entries' names. -/
theorem cstrToNatSpec_mem_externalSpecs
    (context : ToClight.Context) :
    cstrToNatSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  mem_by_index

/-- The declaration `mkStringUncheckedSpec context` is an entry of the fixed runtime-header
table, found by its position (`mem_by_index`): the proof compares none of the
entries' names. -/
theorem mkStringUncheckedSpec_mem_externalSpecs
    (context : ToClight.Context) :
    mkStringUncheckedSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  mem_by_index

/-- The declaration `bigUSizeToNatSpec context` is an entry of the fixed runtime-header
table, found by its position (`mem_by_index`): the proof compares none of the
entries' names. -/
theorem bigUSizeToNatSpec_mem_externalSpecs
    (context : ToClight.Context) :
    bigUSizeToNatSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  mem_by_index

abbrev CstrToNatBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (cstrToNatSpec context)

abbrev MkStringUncheckedBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (mkStringUncheckedSpec context)

abbrev BigUSizeToNatBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (bigUSizeToNatSpec context)

/--
Successful runtime-header construction retains all exported operations needed
by exact literal execution and the large branch of the inline natural helper.
-/
structure ExternalBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  cstrToNat : CstrToNatBoundaryCertificate context header
  mkStringUnchecked :
    MkStringUncheckedBoundaryCertificate context header
  bigUSizeToNat :
    BigUSizeToNatBoundaryCertificate context header

/--
The complete runtime-header boundary needed by emitted natural and string
literals. The inline certificate includes the exact `lean_box` definition
reached by the small-natural branch.
-/
structure BoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  initialization : InitializationHeaderClight.Identifiers
  inlineIds : LiteralInlineClight.Identifiers
  inline :
    LiteralInlineClight.HeaderBoundaryCertificate
      context header initialization inlineIds
  external : ExternalBoundaryCertificate context header

end LeanCodegen.EmitC.LiteralHeaderClight

/-!
## Object-field mutation in the reconstructed Lean runtime header

An erased argument of the LCNF object-field instruction is emitted
as `lean_box(0)` before the enclosing `lean_ctor_set` call. This module keeps
the two declarations together:

* the exact internal Clight body of `lean_box`;
* the exact external Clight declaration of `lean_ctor_set`;
* their shared identifier assignment and membership in the reconstructed
  runtime header.

Later modules handle deterministic lowering and execution. Keeping this
boundary independent prevents those proofs from replacing either declaration
with an approximate prototype or body.
-/

namespace LeanCodegen.EmitC.ObjectSetHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def boxName : String :=
  BoxHeaderClight.boxName

def setterName : String :=
  "lean_ctor_set"

abbrev Identifiers :=
  BoxHeaderClight.Identifiers

def boxFunctionType
    (context : ToClight.Context) : Clight.CType :=
  BoxHeaderClight.boxFunctionType context

def boxFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function :=
  BoxHeaderClight.boxFunction context ids

def setterFundef
    (context : ToClight.Context) : Clight.Fundef :=
  InitializationHeaderClight.ctorSetFundef context

/--
The exact shared runtime-header boundary needed by both generated object-set
argument forms.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  ids : Identifiers
  initialization :
    InitializationHeaderClight.HeaderBoundaryCertificate
      context header ids

namespace HeaderBoundaryCertificate

/-- Forget the setter-specific fields and retain the exact box boundary. -/
def toBoxHeader
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    BoxHeaderClight.HeaderBoundaryCertificate context header where
  ids := certificate.ids
  initialization := certificate.initialization

def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.toBoxHeader.boxIdentifier

def setterIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.ids.ctorSet

theorem setterIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier setterName = some certificate.setterIdentifier := by
  simpa [setterName, setterIdentifier] using
    certificate.initialization.ctorSetIdentifier_eq

theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.boxIdentifier,
      .function (.internal (boxFunction context certificate.ids))) ∈
        header.definitions := by
  simpa [boxIdentifier, boxFunction, toBoxHeader] using
    certificate.toBoxHeader.boxMember

theorem setterMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.setterIdentifier,
      .function (setterFundef context)) ∈ header.definitions := by
  simpa [setterIdentifier, setterFundef] using
    certificate.initialization.ctorSetMember

end HeaderBoundaryCertificate

end LeanCodegen.EmitC.ObjectSetHeaderClight

/-!
## Ownership decrement operations in the reconstructed Lean runtime header

The LCNF C emitter selects one of three decrement entry points
from the pinned `lean/lean.h`:

* `lean_dec(lean_object *)`;
* `lean_dec_ref(lean_object *)`;
* `lean_dec_ref_known(lean_object *, unsigned)`.

This module records the exact CompCert-facing declarations retained by the
reconstructed runtime header. Dynamic ownership behavior is specified
separately.
-/

namespace LeanCodegen.EmitC.OwnershipDecrementHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def oneArgumentSpec
    (context : ToClight.Context)
    (name : String) : RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [RuntimeHeaderClight.objectPointerType context], .void⟩

def knownLayoutSpec
    (context : ToClight.Context) : RuntimeHeaderClight.ExternalSpec :=
  ⟨"lean_dec_ref_known",
    [RuntimeHeaderClight.objectPointerType context,
      RuntimeHeaderClight.uint32Type],
    .void⟩

def decSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_dec"

def decRefSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_dec_ref"

def fundef
    (context : ToClight.Context)
    (specification : RuntimeHeaderClight.ExternalSpec) :
    Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context specification

def decFundef (context : ToClight.Context) : Clight.Fundef :=
  fundef context (decSpec context)

def decRefFundef (context : ToClight.Context) : Clight.Fundef :=
  fundef context (decRefSpec context)

def knownLayoutFundef (context : ToClight.Context) : Clight.Fundef :=
  fundef context (knownLayoutSpec context)

theorem decFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (decFundef context) =
      .function [RuntimeHeaderClight.objectPointerType context] .void
        Clight.defaultCallingConvention := by
  rfl

theorem decRefFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (decRefFundef context) =
      .function [RuntimeHeaderClight.objectPointerType context] .void
        Clight.defaultCallingConvention := by
  rfl

theorem knownLayoutFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (knownLayoutFundef context) =
      .function
        [RuntimeHeaderClight.objectPointerType context,
          RuntimeHeaderClight.uint32Type]
        .void Clight.defaultCallingConvention := by
  rfl

theorem decSpec_mem_externalSpecs
    (context : ToClight.Context) :
    decSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold decSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
  simp

theorem decRefSpec_mem_externalSpecs
    (context : ToClight.Context) :
    decRefSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold decRefSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
  simp

theorem knownLayoutSpec_mem_externalSpecs
    (context : ToClight.Context) :
    knownLayoutSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold knownLayoutSpec RuntimeHeaderClight.externalSpecs
  simp

abbrev DecCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (decSpec context)

abbrev DecRefCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (decRefSpec context)

abbrev KnownLayoutCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (knownLayoutSpec context)

/-- Decrement declarations retained by one reconstructed header. -/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) where
  dec : DecCertificate context header
  decRef : DecRefCertificate context header
  knownLayout : KnownLayoutCertificate context header

end LeanCodegen.EmitC.OwnershipDecrementHeaderClight

/-!
## Ownership operations in the reconstructed Lean runtime header

The LCNF C emitter selects four increment entry points from
`lean/lean.h`. This module records their exact CompCert-facing signatures and
proves that successful construction of the complete reconstructed header
retains each declaration.

The functions are represented as named external semantic boundaries. Their
state transition is specified separately by the runtime
refinement; this module establishes only names, types, and header membership.
-/

namespace LeanCodegen.EmitC.OwnershipHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ToClight (Result)

def objectPointerType (context : ToClight.Context) : Clight.CType :=
  RuntimeHeaderClight.objectPointerType context

def oneArgumentSpec
    (context : ToClight.Context)
    (name : String) : RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [objectPointerType context], .void⟩

def countedSpec
    (context : ToClight.Context)
    (name : String) : RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [objectPointerType context, InitializationHeaderClight.sizeType context], .void⟩

def incSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_inc"

def incRefSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_inc_ref"

def incNSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  countedSpec context "lean_inc_n"

def incRefNSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  countedSpec context "lean_inc_ref_n"

def incFundef (context : ToClight.Context) : Clight.Fundef :=
  OwnershipDecrementHeaderClight.fundef context (incSpec context)

def incRefFundef (context : ToClight.Context) : Clight.Fundef :=
  OwnershipDecrementHeaderClight.fundef context (incRefSpec context)

def incNFundef (context : ToClight.Context) : Clight.Fundef :=
  OwnershipDecrementHeaderClight.fundef context (incNSpec context)

def incRefNFundef (context : ToClight.Context) : Clight.Fundef :=
  OwnershipDecrementHeaderClight.fundef context (incRefNSpec context)

theorem incFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (incFundef context) =
      .function [objectPointerType context] .void
        Clight.defaultCallingConvention := by
  rfl

theorem incRefFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (incRefFundef context) =
      .function [objectPointerType context] .void
        Clight.defaultCallingConvention := by
  rfl

theorem incNFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (incNFundef context) =
      .function [objectPointerType context, InitializationHeaderClight.sizeType context] .void
        Clight.defaultCallingConvention := by
  rfl

theorem incRefNFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (incRefNFundef context) =
      .function [objectPointerType context, InitializationHeaderClight.sizeType context] .void
        Clight.defaultCallingConvention := by
  rfl

/-- The unchecked increment specification occurs at its exact header slot. -/
theorem incSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/-- The checked increment specification occurs at its exact header slot. -/
theorem incRefSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incRefSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incRefSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/-- The counted unchecked increment occurs at its exact header slot. -/
theorem incNSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incNSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incNSpec countedSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/-- The counted checked increment occurs at its exact header slot. -/
theorem incRefNSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incRefNSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incRefNSpec countedSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/--
Ownership declarations retained by one reconstructed header.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) where
  incIdentifier : Clight.Ident
  incRefIdentifier : Clight.Ident
  incNIdentifier : Clight.Ident
  incRefNIdentifier : Clight.Ident
  incIdentifier_eq :
    context.identifier "lean_inc" = some incIdentifier
  incRefIdentifier_eq :
    context.identifier "lean_inc_ref" = some incRefIdentifier
  incNIdentifier_eq :
    context.identifier "lean_inc_n" = some incNIdentifier
  incRefNIdentifier_eq :
    context.identifier "lean_inc_ref_n" = some incRefNIdentifier
  incMember :
    (incIdentifier, .function (incFundef context)) ∈ header.definitions
  incRefMember :
    (incRefIdentifier, .function (incRefFundef context)) ∈
      header.definitions
  incNMember :
    (incNIdentifier, .function (incNFundef context)) ∈ header.definitions
  incRefNMember :
    (incRefNIdentifier, .function (incRefNFundef context)) ∈
      header.definitions

/--
A header has the four increment declarations once it declares each of `lean_inc`,
`lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n` as an external function.
-/
theorem HeaderBoundaryCertificate.nonempty_of_externals
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (inc :
      Nonempty
        (RuntimeHeaderClight.ExternalBoundaryCertificate context header (incSpec context)))
    (incRef :
      Nonempty
        (RuntimeHeaderClight.ExternalBoundaryCertificate context header (incRefSpec context)))
    (incN :
      Nonempty
        (RuntimeHeaderClight.ExternalBoundaryCertificate context header (incNSpec context)))
    (incRefN :
      Nonempty
        (RuntimeHeaderClight.ExternalBoundaryCertificate context header
          (incRefNSpec context))) :
    Nonempty (HeaderBoundaryCertificate context header) := by
  obtain ⟨inc⟩ := inc
  obtain ⟨incRef⟩ := incRef
  obtain ⟨incN⟩ := incN
  obtain ⟨incRefN⟩ := incRefN
  exact ⟨{
    incIdentifier := inc.identifier
    incRefIdentifier := incRef.identifier
    incNIdentifier := incN.identifier
    incRefNIdentifier := incRefN.identifier
    incIdentifier_eq := inc.identifier_eq
    incRefIdentifier_eq := incRef.identifier_eq
    incNIdentifier_eq := incN.identifier_eq
    incRefNIdentifier_eq := incRefN.identifier_eq
    incMember := inc.member
    incRefMember := incRef.member
    incNMember := incN.member
    incRefNMember := incRefN.member }⟩

/--
Successful construction of the full reconstructed runtime header supplies the
four exact increment declarations.
-/
theorem certificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      RuntimeHeaderClight.build context importedInitializationFunctions =
        .ok header) :
    Nonempty (HeaderBoundaryCertificate context header) := by
  have external :=
    RuntimeHeaderClight.externalBoundaryCertificate_of_build
      context importedInitializationFunctions header
  exact
    HeaderBoundaryCertificate.nonempty_of_externals
      (external _ (incSpec_mem_externalSpecs context) built)
      (external _ (incRefSpec_mem_externalSpecs context) built)
      (external _ (incNSpec_mem_externalSpecs context) built)
      (external _ (incRefNSpec_mem_externalSpecs context) built)

end LeanCodegen.EmitC.OwnershipHeaderClight

/-!
## Partial-application helpers in the reconstructed Lean runtime header

The LCNF emitter constructs a closure with
`lean_alloc_closure(void *, unsigned, unsigned)` and initializes every fixed
argument with `lean_closure_set(lean_object *, unsigned, lean_object *)`.

Pinned `lean/lean.h` defines both helpers as `static inline`. At the current
runtime-semantic boundary, this module records their exact C-facing Clight
types and their retained header declarations. Reconstructing the inline
bodies themselves remains part of the full preprocessed translation-unit
correspondence theorem.
-/

namespace LeanCodegen.EmitC.PartialApplicationHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def allocationName : String :=
  "lean_alloc_closure"

def setterName : String :=
  "lean_closure_set"

def allocationParameters : List Clight.CType :=
  [RuntimeHeaderClight.voidPointerType,
    RuntimeHeaderClight.uint32Type,
    RuntimeHeaderClight.uint32Type]

def allocationSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  RuntimeHeaderClight.closureAllocationSpec context

def setterSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  RuntimeHeaderClight.closureSetSpec context

def allocationFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function allocationParameters
    (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

def setterFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function (RuntimeHeaderClight.objectSetParameters context) .void
    Clight.defaultCallingConvention

def allocationFundef
    (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (allocationSpec context)

def setterFundef
    (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (setterSpec context)

theorem allocationFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (allocationFundef context) =
      allocationFunctionType context := by
  rfl

theorem setterFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (setterFundef context) =
      setterFunctionType context := by
  rfl

theorem allocationSpec_mem_externalSpecs
    (context : ToClight.Context) :
    allocationSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  simp [allocationSpec, RuntimeHeaderClight.externalSpecs]

theorem setterSpec_mem_externalSpecs
    (context : ToClight.Context) :
    setterSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  simp [setterSpec, RuntimeHeaderClight.externalSpecs]

structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  allocation :
    RuntimeHeaderClight.ExternalBoundaryCertificate
      context header (allocationSpec context)
  setter :
    RuntimeHeaderClight.ExternalBoundaryCertificate
      context header (setterSpec context)

namespace HeaderBoundaryCertificate

def allocationIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.allocation.identifier

def setterIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.setter.identifier

theorem allocationIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier allocationName =
      some certificate.allocationIdentifier := by
  simpa [allocationName, allocationSpec,
    RuntimeHeaderClight.closureAllocationSpec,
    allocationIdentifier] using
      certificate.allocation.identifier_eq

theorem setterIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier setterName =
      some certificate.setterIdentifier := by
  simpa [setterName, setterSpec,
    RuntimeHeaderClight.closureSetSpec,
    setterIdentifier] using certificate.setter.identifier_eq

theorem allocationMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.allocationIdentifier,
      .function (allocationFundef context)) ∈
        header.definitions := by
  simpa [allocationIdentifier, allocationFundef] using
    certificate.allocation.member

theorem setterMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.setterIdentifier,
      .function (setterFundef context)) ∈
        header.definitions := by
  simpa [setterIdentifier, setterFundef] using
    certificate.setter.member

end HeaderBoundaryCertificate

end LeanCodegen.EmitC.PartialApplicationHeaderClight

set_option hygiene false in
/-- The two facts of a row of fixed signature (no index argument) whose namespace defines `name`
and `spec`, stated in the current namespace: `spec_mem_externalSpecs`, the declaration
`spec context` occurs in `RuntimeHeaderClight.externalSpecs context`, and
`HeaderBoundaryCertificate`, its reconstructed-header boundary certificate. Used by the rows
`lean_run_main`, `lean_ctor_set_usize` and `lean_internal_panic_unreachable`. -/
local macro "extern_row_facts" : command => `(
/-- The declaration `spec context` of this row occurs in the fixed runtime-header table,
found by its position (`mem_by_index`): the proof compares none of the entries' names. -/
theorem spec_mem_externalSpecs
    (context : ToClight.Context) :
    spec context ∈ RuntimeHeaderClight.externalSpecs context := by
  mem_by_index

/-- The reconstructed-header boundary certificate of the declaration `spec context`. -/
abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (spec context))

/-!
## Process-entry callback in the reconstructed Lean runtime header

Lean's generated C entry passes the address of its internal `run_main`
function, together with `argc` and `argv`, to `lean_run_main`. This module
isolates the exact CompCert-facing declaration retained by the reconstructed
runtime header. The dynamic relation between this external call and execution
of the selected internal callback is specified separately.
-/

namespace LeanCodegen.EmitC.RunMainHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def name : String :=
  "lean_run_main"

def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name,
    [RuntimeHeaderClight.runMainPointerType context,
      RuntimeHeaderClight.signedIntType,
      RuntimeHeaderClight.argumentVectorType context],
    RuntimeHeaderClight.objectPointerType context⟩

def external (context : ToClight.Context) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature
      (spec context).arguments (spec context).result
      Clight.defaultCallingConvention)

def fundef (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context)

theorem fundef_eq_external
    (context : ToClight.Context) :
    fundef context =
      .external (external context)
        (spec context).arguments (spec context).result
        Clight.defaultCallingConvention := by
  rfl

extern_row_facts

end LeanCodegen.EmitC.RunMainHeaderClight

/-!
## Scalar boxing boundaries in the reconstructed Lean runtime header

Explicit boxing and unboxing select a helper from a finite table.
This module connects every table entry to its exact CompCert-facing type and
to the corresponding reconstructed runtime-header declaration.

`UInt8` and `UInt16` boxing use the internal `lean_box` definition certified
by `BoxHeaderClight`. The remaining box helpers and every unbox helper are
named external semantic boundaries with their exact pinned declarations.
-/

namespace LeanCodegen.EmitC.ScalarBoxingHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

abbrev ScalarBoxingType :=
  Correspondence.ScalarBoxingType

/-- Clight formal parameters of the selected boxing helper. -/
def boxParameters
    (context : ToClight.Context) :
    ScalarBoxingType → List Clight.CType
  | .uint8 | .uint16 | .usize =>
      [InitializationHeaderClight.sizeType context]
  | .uint32 =>
      [RuntimeHeaderClight.uint32Type]
  | .uint64 =>
      [RuntimeHeaderClight.uint64Type]
  | .float =>
      [RuntimeHeaderClight.float64Type]
  | .float32 =>
      [RuntimeHeaderClight.float32Type]

/-- Every selected boxing helper returns `lean_object *`. -/
def boxResult
    (context : ToClight.Context)
    (_ : ScalarBoxingType) : Clight.CType :=
  RuntimeHeaderClight.objectPointerType context

/-- Clight function type of the selected boxing helper. -/
def boxFunctionType
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.CType :=
  .function (boxParameters context type) (boxResult context type)
    Clight.defaultCallingConvention

/-- Reconstructed-header specification of one boxing helper. -/
def boxSpec
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨type.boxOperation,
    boxParameters context type,
    boxResult context type⟩

/-- External fundef shape used by each specialized boxing helper. -/
def boxExternalFundef
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (boxSpec context type)

theorem boxExternalFundef_type
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    ClightSemantics.fundefType (boxExternalFundef context type) =
      boxFunctionType context type := by
  rfl

/--
Every non-generic boxing helper occurs in the fixed external runtime table.
The two generic cases are represented by the internal `lean_box` definition
instead. Each other case is an entry found by its position (`mem_by_index`):
the proof compares none of the entries' names.
-/
theorem boxSpec_mem_externalSpecs
    (context : ToClight.Context)
    (type : ScalarBoxingType)
    (notUInt8 : type ≠ .uint8)
    (notUInt16 : type ≠ .uint16) :
    boxSpec context type ∈
      RuntimeHeaderClight.externalSpecs context := by
  cases type <;> first
    | exact absurd rfl notUInt8
    | exact absurd rfl notUInt16
    | mem_by_index

/--
Header certificate selected by one finite boxing case. Generic boxing
uses the internal helper certificate; specialized boxing uses an external
declaration certificate.
-/
def BoxHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :
    ScalarBoxingType → Type
  | .uint8 =>
      BoxHeaderClight.HeaderBoundaryCertificate context header
  | .uint16 =>
      BoxHeaderClight.HeaderBoundaryCertificate context header
  | .uint32 =>
      RuntimeHeaderClight.ExternalBoundaryCertificate
        context header (boxSpec context .uint32)
  | .uint64 =>
      RuntimeHeaderClight.ExternalBoundaryCertificate
        context header (boxSpec context .uint64)
  | .usize =>
      RuntimeHeaderClight.ExternalBoundaryCertificate
        context header (boxSpec context .usize)
  | .float =>
      RuntimeHeaderClight.ExternalBoundaryCertificate
        context header (boxSpec context .float)
  | .float32 =>
      RuntimeHeaderClight.ExternalBoundaryCertificate
        context header (boxSpec context .float32)

/-- Every selected unboxing helper receives one `lean_object *`. -/
def unboxParameters
    (context : ToClight.Context)
    (_ : ScalarBoxingType) : List Clight.CType :=
  [RuntimeHeaderClight.objectPointerType context]

/--
Helper result before assignment conversion. Generic `UInt8` and
`UInt16` unboxing returns `size_t`; their scalar destination is narrower.
-/
def unboxResult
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

/-- Reconstructed-header specification of one unboxing helper. -/
def unboxSpec
    (context : ToClight.Context)
    (type : ScalarBoxingType) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨type.unboxOperation,
    unboxParameters context type,
    unboxResult context type⟩

def unboxFundef
    (context : ToClight.Context)
    (type : ScalarBoxingType) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (unboxSpec context type)

abbrev UnboxHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (type : ScalarBoxingType) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (unboxSpec context type)

end LeanCodegen.EmitC.ScalarBoxingHeaderClight

/-!
## Scalar field mutation in the reconstructed Lean runtime header

The LCNF emitter selects one of six scalar constructor setters.
This module ties that finite source type to the exact Surface-C prototype and
the exact CompCert-facing declaration reconstructed from pinned
`lean/lean.h`.
-/

namespace LeanCodegen.EmitC.ScalarSetHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Surface-C value type selected by one supported scalar field type. -/
def surfaceValueType
    (type : Correspondence.ScalarFieldType) : Surface.CType :=
  type.supported.surface

/-- Surface-C prototype emitted for one scalar setter. -/
def surfaceParameters
    (type : Correspondence.ScalarFieldType) : List Surface.CType :=
  [.leanObjectPointer, .int .unsigned, surfaceValueType type]

/-- The finite prototype table agrees with the scalar type. -/
@[simp] theorem scalarUpdateParameterTypes_eq
    (type : Correspondence.ScalarFieldType) :
    Direct.scalarUpdateParameterTypes type.supported.expr =
      surfaceParameters type := by
  cases type <;>
    rfl

/-- Checked Clight value type from the pinned runtime declaration. -/
def clightValueType :
    Correspondence.ScalarFieldType → Clight.CType
  | .float => RuntimeHeaderClight.float64Type
  | .float32 => RuntimeHeaderClight.float32Type
  | .uint8 => RuntimeHeaderClight.uint8Type
  | .uint16 => RuntimeHeaderClight.uint16Type
  | .uint32 => RuntimeHeaderClight.uint32Type
  | .uint64 => RuntimeHeaderClight.uint64Type

/-- Checked Clight parameters of one scalar setter. -/
def clightParameters
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) : List Clight.CType :=
  [RuntimeHeaderClight.objectPointerType context,
    RuntimeHeaderClight.uint32Type,
    clightValueType type]

/-- Reconstructed-header specification of one scalar setter. -/
def spec
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨type.update, clightParameters context type, .void⟩

def fundef
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context type)

theorem fundef_type
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    ClightSemantics.fundefType (fundef context type) =
      .function (clightParameters context type) .void
        Clight.defaultCallingConvention := by
  rfl

/-- Every scalar setter's declaration is an entry of the fixed runtime-header table,
found by its position (`mem_by_index`) in each case: the proof compares none of the
entries' names. -/
theorem spec_mem_externalSpecs
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) :
    spec context type ∈ RuntimeHeaderClight.externalSpecs context := by
  cases type <;> mem_by_index

abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (type : Correspondence.ScalarFieldType) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (spec context type)

end LeanCodegen.EmitC.ScalarSetHeaderClight

/-!
## Constructor-tag mutation in the reconstructed Lean runtime header

The LCNF emitter calls `lean_ctor_set_tag` with the pinned
`lean.h` prototype `void (lean_object *, uint8_t)`. This module isolates the
exact CompCert-facing declaration retained by the reconstructed header.
Its dynamic state transition is specified separately.
-/

namespace LeanCodegen.EmitC.SetTagHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def name : String :=
  "lean_ctor_set_tag"

def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name,
    [RuntimeHeaderClight.objectPointerType context,
      RuntimeHeaderClight.uint8Type],
    .void⟩

def fundef (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context)

theorem fundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (fundef context) =
      .function
        [RuntimeHeaderClight.objectPointerType context,
          RuntimeHeaderClight.uint8Type]
        .void Clight.defaultCallingConvention := by
  rfl

abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (spec context)

end LeanCodegen.EmitC.SetTagHeaderClight

/-!
## Machine-word field mutation in the reconstructed Lean runtime header

The LCNF emitter calls `lean_ctor_set_usize` with the pinned
`lean.h` prototype
`void (lean_object *, unsigned, size_t)`. This module isolates the exact
CompCert-facing declaration retained by the reconstructed header.
-/

namespace LeanCodegen.EmitC.USizeSetHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def name : String :=
  "lean_ctor_set_usize"

def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name,
    [RuntimeHeaderClight.objectPointerType context,
      RuntimeHeaderClight.uint32Type,
      InitializationHeaderClight.sizeType context],
    .void⟩

def fundef (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context)

theorem fundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (fundef context) =
      .function
        [RuntimeHeaderClight.objectPointerType context,
          RuntimeHeaderClight.uint32Type,
          InitializationHeaderClight.sizeType context]
        .void Clight.defaultCallingConvention := by
  rfl

extern_row_facts

end LeanCodegen.EmitC.USizeSetHeaderClight

/-!
## Unreachable-path declaration in the reconstructed Lean runtime header

The LCNF emitter lowers an unreachable terminator to a call of
`lean_internal_panic_unreachable`. This module isolates the exact
CompCert-facing declaration retained by the reconstructed `lean.h` boundary.
The function is external and noreturn (`lean.h` declares it
`LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_unreachable(void)`), so it
has no dynamic specification here: the terminal simulations only claim that
the Clight execution reaches the call.
-/

namespace LeanCodegen.EmitC.UnreachableHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

def name : String :=
  "lean_internal_panic_unreachable"

def spec (_context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [], .void⟩

def fundef (context : ToClight.Context) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context)

theorem fundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (fundef context) =
      .function [] .void Clight.defaultCallingConvention := by
  rfl

extern_row_facts

end LeanCodegen.EmitC.UnreachableHeaderClight
