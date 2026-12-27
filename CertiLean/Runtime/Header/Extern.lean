/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Basic

/-!
# External runtime helpers

The `lean.h` functions called by generated code that the reconstructed header declares
as Clight external functions (`lean.h` defines many of them `static inline`): closure
application, deletion, generated-main operations, literals, object-field and scalar
setters, ownership increments and decrements, partial applications, `lean_run_main`,
scalar boxing, the constructor-tag and machine-word setters, and the unreachable
panic. Each section other than the object-field one records the CompCert-facing
declarations, for most of them a proof that they are entries of
`RuntimeHeaderClight.externalSpecs`, and the certificate type of their declaration in a
header. The object-field section only names `lean_ctor_set` and restates the internal
`lean_box`, which the scalar boxing section also uses.
-/

@[expose] public section

/-!
## Closure application in the reconstructed Lean runtime header

The pinned Lean 4.37.0 runtime header declares `lean_apply_1` through
`lean_apply_16` and the array-taking `lean_apply_m`. This module isolates
their exact CompCert-facing declarations and proves that every fixed arity in
the supported interval selects a declaration retained by the reconstructed
header.

The emitter uses a fixed helper only for a nonempty argument list
whose length is at most sixteen. Larger applications use `lean_apply_m`, whose
pinned runtime precondition is that the supplied count is greater than
sixteen. Later execution modules carry that branch fact explicitly.
-/

namespace CertiLean.EmitC.RuntimeHeaderClight

open CertiLean.CompCert.V318

/-- The Clight type of the external definition of every declaration `specification`: its
parameter and result types under the default calling convention. -/
theorem externalFundef_type
    (context : ToClight.Context)
    (specification : ExternalSpec) :
    ClightSemantics.fundefType (externalFundef context specification) =
      .function specification.arguments specification.result
        Clight.defaultCallingConvention := by
  rfl

end CertiLean.EmitC.RuntimeHeaderClight

set_option hygiene false in
/-- `HeaderBoundaryCertificate`, the reconstructed-header boundary certificate of the declaration
`spec context` of a row of fixed signature (no index argument) whose namespace defines `spec`,
stated in the current namespace. Used by the rows `lean_del_object` and `lean_ctor_set_tag`,
and through `extern_row_facts` by `lean_run_main`, `lean_ctor_set_usize` and
`lean_internal_panic_unreachable`. -/
local macro "extern_row_certificate" : command => `(
/-- The reconstructed-header boundary certificate of the declaration `spec context`. -/
abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (spec context))

namespace CertiLean.EmitC.ClosureApplicationHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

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

/-- The declaration `fixedSpec context arity` of every supported fixed arity is an entry of the
fixed runtime-header table `RuntimeHeaderClight.externalSpecs context`. -/
theorem fixedSpec_mem_externalSpecs
    (context : ToClight.Context)
    (arity : FixedArity) :
    fixedSpec context arity ∈
      RuntimeHeaderClight.externalSpecs context := by
  have member := fixedSpec_mem_smallSpecs context arity
  simp [RuntimeHeaderClight.externalSpecs, member]

abbrev FixedHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (arity : FixedArity) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (fixedSpec context arity)

end CertiLean.EmitC.ClosureApplicationHeaderClight

/-!
## Direct deletion in the reconstructed Lean runtime header

The LCNF emitter calls `lean_del_object` with the pinned
`lean.h` prototype `void (lean_object *)`. This module isolates the exact
CompCert-facing declaration retained by the reconstructed header.
-/

namespace CertiLean.EmitC.DeleteHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_del_object`. -/
def name : String :=
  "lean_del_object"

/-- The external declaration of `lean_del_object`: one `lean_object *` parameter and result
`void`. `lean.h` defines it `static inline` (it frees a non-scalar object with
`lean_free_object`); the header declares it as a named external function. -/
def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [RuntimeHeaderClight.objectPointerType context], .void⟩

extern_row_certificate

end CertiLean.EmitC.DeleteHeaderClight

/-!
## Generated-main runtime operations in the reconstructed header

The generated process entry uses a small fixed family of runtime operations
besides `lean_run_main` and ownership decrement, which have dedicated modules.
This module indexes that family once and exposes its exact CompCert-facing
declarations and reconstructed-header membership certificates.
-/

namespace CertiLean.EmitC.GeneratedMainRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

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

/-- The fundef of an operation is the external function `operation.external context` with the
operation's parameter and result types under the default calling convention. -/
theorem Operation.fundef_eq_external
    (context : ToClight.Context)
    (operation : Operation) :
    operation.fundef context =
      .external (operation.external context)
        (operation.arguments context) (operation.result context)
        Clight.defaultCallingConvention := by
  rfl

/-- The Clight type of the fundef of an operation is `operation.functionType context`. -/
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

end CertiLean.EmitC.GeneratedMainRuntimeHeaderClight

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

namespace CertiLean.EmitC.LiteralHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_cstr_to_nat`. -/
def cstrToNatName : String :=
  "lean_cstr_to_nat"

/-- The C name `lean_mk_string_unchecked`. -/
def mkStringUncheckedName : String :=
  "lean_mk_string_unchecked"

export CertiLean.EmitC.LiteralInlineClight (bigUSizeToNatName)

/-- The external declaration of `lean_cstr_to_nat`: one parameter of the Clight type `char *`
(`char const *` in `lean.h`) and result `lean_object *`. -/
def cstrToNatSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨cstrToNatName,
    [RuntimeHeaderClight.charPointerType context],
    RuntimeHeaderClight.objectPointerType context⟩

/-- The external declaration of `lean_mk_string_unchecked`: parameters of the Clight types
`char *`, `size_t` and `size_t` (`char const * s, size_t sz, size_t len` in `lean.h`) and result
`lean_object *`. -/
def mkStringUncheckedSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨mkStringUncheckedName,
    [RuntimeHeaderClight.charPointerType context,
      InitializationHeaderClight.sizeType context,
      InitializationHeaderClight.sizeType context],
    RuntimeHeaderClight.objectPointerType context⟩

/-- The external declaration of `lean_big_usize_to_nat`: one `size_t` parameter and result
`lean_object *`. -/
def bigUSizeToNatSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨bigUSizeToNatName,
    [InitializationHeaderClight.sizeType context],
    RuntimeHeaderClight.objectPointerType context⟩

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

/-- The certificate that `header` declares `lean_cstr_to_nat` (`cstrToNatSpec`). -/
abbrev CstrToNatBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (cstrToNatSpec context)

/-- The certificate that `header` declares `lean_mk_string_unchecked` (`mkStringUncheckedSpec`). -/
abbrev MkStringUncheckedBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (mkStringUncheckedSpec context)

/-- The certificate that `header` declares `lean_big_usize_to_nat` (`bigUSizeToNatSpec`). -/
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

end CertiLean.EmitC.LiteralHeaderClight

/-!
## Object-field mutation in the reconstructed Lean runtime header

An erased argument of the LCNF object-field instruction is emitted
as `lean_box(0)` before the enclosing `lean_ctor_set` call. This section names
the two functions and restates, in this namespace, the identifiers, Clight type and
internal Clight body of `lean_box` from `BoxHeaderClight`. The external declaration
of `lean_ctor_set` in the header is `InitializationHeaderClight.ctorSetFundef`.

Later modules handle deterministic lowering and execution.
-/

namespace CertiLean.EmitC.ObjectSetHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_box` (`BoxHeaderClight.boxName`). -/
def boxName : String :=
  BoxHeaderClight.boxName

/-- The C name `lean_ctor_set`. -/
def setterName : String :=
  "lean_ctor_set"

/-- The identifiers of `BoxHeaderClight.Identifiers`, which include `lean_box` and its
parameter. -/
abbrev Identifiers :=
  BoxHeaderClight.Identifiers

/-- The Clight function type `lean_object *(size_t)` of `lean_box`
(`BoxHeaderClight.boxFunctionType`). -/
def boxFunctionType
    (context : ToClight.Context) : Clight.CType :=
  BoxHeaderClight.boxFunctionType context

/-- The internal Clight body of `lean_box` (`BoxHeaderClight.boxFunction`). -/
def boxFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function :=
  BoxHeaderClight.boxFunction context ids

end CertiLean.EmitC.ObjectSetHeaderClight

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

namespace CertiLean.EmitC.OwnershipDecrementHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The external declaration of the function `name` with one `lean_object *` parameter and
result `void`. -/
def oneArgumentSpec
    (context : ToClight.Context)
    (name : String) : RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [RuntimeHeaderClight.objectPointerType context], .void⟩

/-- The external declaration of `lean_dec_ref_known`: parameters `lean_object *` and `unsigned`
(`objs` in `lean.h`, the number of object fields released when the object is exclusive) and
result `void`. -/
def knownLayoutSpec
    (context : ToClight.Context) : RuntimeHeaderClight.ExternalSpec :=
  ⟨"lean_dec_ref_known",
    [RuntimeHeaderClight.objectPointerType context,
      RuntimeHeaderClight.uint32Type],
    .void⟩

/-- The external declaration of `lean_dec`, the decrement that skips scalars
(`lean_object *` to `void`). -/
def decSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_dec"

/-- The external declaration of `lean_dec_ref`, the decrement of a non-scalar object
(`lean_object *` to `void`). -/
def decRefSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_dec_ref"

/-- `decSpec context` (`lean_dec`) is an entry of `RuntimeHeaderClight.externalSpecs context`. -/
theorem decSpec_mem_externalSpecs
    (context : ToClight.Context) :
    decSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold decSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
  simp

/-- `decRefSpec context` (`lean_dec_ref`) is an entry of
`RuntimeHeaderClight.externalSpecs context`. -/
theorem decRefSpec_mem_externalSpecs
    (context : ToClight.Context) :
    decRefSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold decRefSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
  simp

/-- `knownLayoutSpec context` (`lean_dec_ref_known`) is an entry of
`RuntimeHeaderClight.externalSpecs context`. -/
theorem knownLayoutSpec_mem_externalSpecs
    (context : ToClight.Context) :
    knownLayoutSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold knownLayoutSpec RuntimeHeaderClight.externalSpecs
  simp

/-- The certificate that `header` declares `lean_dec` (`decSpec`). -/
abbrev DecCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (decSpec context)

/-- The certificate that `header` declares `lean_dec_ref` (`decRefSpec`). -/
abbrev DecRefCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (decRefSpec context)

/-- The certificate that `header` declares `lean_dec_ref_known` (`knownLayoutSpec`). -/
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

end CertiLean.EmitC.OwnershipDecrementHeaderClight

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

namespace CertiLean.EmitC.OwnershipHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ToClight (Result)

/-- The Clight type `lean_object *` of the context (`RuntimeHeaderClight.objectPointerType`). -/
def objectPointerType (context : ToClight.Context) : Clight.CType :=
  RuntimeHeaderClight.objectPointerType context

/-- The external declaration of the function `name` with one `lean_object *` parameter and
result `void`. -/
def oneArgumentSpec
    (context : ToClight.Context)
    (name : String) : RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [objectPointerType context], .void⟩

/-- The external declaration of the function `name` with parameters `lean_object *` and
`size_t` and result `void`, the shape of `lean_inc_n` and `lean_inc_ref_n`. -/
def countedSpec
    (context : ToClight.Context)
    (name : String) : RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [objectPointerType context, InitializationHeaderClight.sizeType context], .void⟩

/-- The external declaration of `lean_inc`, the increment by one that skips scalars. -/
def incSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_inc"

/-- The external declaration of `lean_inc_ref`, the increment by one of a non-scalar object. -/
def incRefSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  oneArgumentSpec context "lean_inc_ref"

/-- The external declaration of `lean_inc_n`, the increment by `n` that skips scalars. -/
def incNSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  countedSpec context "lean_inc_n"

/-- The external declaration of `lean_inc_ref_n`, the increment by `n` of a non-scalar
object. -/
def incRefNSpec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  countedSpec context "lean_inc_ref_n"

/-- `incSpec context` (`lean_inc`, the checked increment that skips scalars) is an entry of
`RuntimeHeaderClight.externalSpecs context`. -/
theorem incSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/-- `incRefSpec context` (`lean_inc_ref`, the unchecked increment of a non-scalar object) is an
entry of `RuntimeHeaderClight.externalSpecs context`. -/
theorem incRefSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incRefSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incRefSpec oneArgumentSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/-- `incNSpec context` (`lean_inc_n`, the checked increment by `n`) is an entry of
`RuntimeHeaderClight.externalSpecs context`. -/
theorem incNSpec_mem_externalSpecs
    (context : ToClight.Context) :
    incNSpec context ∈ RuntimeHeaderClight.externalSpecs context := by
  unfold incNSpec countedSpec RuntimeHeaderClight.externalSpecs
    objectPointerType
  simp

/-- `incRefNSpec context` (`lean_inc_ref_n`, the unchecked increment by `n` of a non-scalar
object) is an entry of `RuntimeHeaderClight.externalSpecs context`. -/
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
    (incIdentifier, .function (RuntimeHeaderClight.externalFundef context (incSpec context))) ∈
      header.definitions
  incRefMember :
    (incRefIdentifier, .function (RuntimeHeaderClight.externalFundef context (incRefSpec context))) ∈
      header.definitions
  incNMember :
    (incNIdentifier, .function (RuntimeHeaderClight.externalFundef context (incNSpec context))) ∈
      header.definitions
  incRefNMember :
    (incRefNIdentifier, .function (RuntimeHeaderClight.externalFundef context (incRefNSpec context))) ∈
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

end CertiLean.EmitC.OwnershipHeaderClight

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

namespace CertiLean.EmitC.PartialApplicationHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_alloc_closure`. -/
def allocationName : String :=
  "lean_alloc_closure"

/-- The C name `lean_closure_set`. -/
def setterName : String :=
  "lean_closure_set"

/-- The Clight parameter types `void *`, `unsigned`, `unsigned` of `lean_alloc_closure` (`fun`,
`arity` and `num_fixed` in `lean.h`). -/
def allocationParameters : List Clight.CType :=
  [RuntimeHeaderClight.voidPointerType,
    RuntimeHeaderClight.uint32Type,
    RuntimeHeaderClight.uint32Type]

/-- The external declaration of `lean_alloc_closure`
(`RuntimeHeaderClight.closureAllocationSpec`). -/
def allocationSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  RuntimeHeaderClight.closureAllocationSpec context

/-- The external declaration of `lean_closure_set` (`RuntimeHeaderClight.closureSetSpec`). -/
def setterSpec
    (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  RuntimeHeaderClight.closureSetSpec context

/-- The Clight function type `lean_object *(void *, unsigned, unsigned)` of
`lean_alloc_closure`. -/
def allocationFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function allocationParameters
    (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

/-- The Clight function type `void (lean_object *, unsigned, lean_object *)` of
`lean_closure_set`. -/
def setterFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function (RuntimeHeaderClight.objectSetParameters context) .void
    Clight.defaultCallingConvention

/-- `allocationSpec context` (`lean_alloc_closure`) is an entry of
`RuntimeHeaderClight.externalSpecs context`. -/
theorem allocationSpec_mem_externalSpecs
    (context : ToClight.Context) :
    allocationSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  simp [allocationSpec, RuntimeHeaderClight.externalSpecs]

/-- `setterSpec context` (`lean_closure_set`) is an entry of
`RuntimeHeaderClight.externalSpecs context`. -/
theorem setterSpec_mem_externalSpecs
    (context : ToClight.Context) :
    setterSpec context ∈
      RuntimeHeaderClight.externalSpecs context := by
  simp [setterSpec, RuntimeHeaderClight.externalSpecs]

/-- The declarations of `lean_alloc_closure` and `lean_closure_set` in `header`: an
`ExternalBoundaryCertificate` for each. -/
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

/-- The identifier of `lean_alloc_closure` recorded by the certificate. -/
def allocationIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.allocation.identifier

/-- The identifier of `lean_closure_set` recorded by the certificate. -/
def setterIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.setter.identifier

/-- The context assigns `certificate.allocationIdentifier` to the name `lean_alloc_closure`. -/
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

/-- The context assigns `certificate.setterIdentifier` to the name `lean_closure_set`. -/
theorem setterIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier setterName =
      some certificate.setterIdentifier := by
  simpa [setterName, setterSpec,
    RuntimeHeaderClight.closureSetSpec,
    setterIdentifier] using certificate.setter.identifier_eq

/-- `header.definitions` contains the external fundef of `allocationSpec context` at
`certificate.allocationIdentifier`. -/
theorem allocationMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.allocationIdentifier,
      .function (RuntimeHeaderClight.externalFundef context (allocationSpec context))) ∈
        header.definitions := by
  simpa [allocationIdentifier] using
    certificate.allocation.member

/-- `header.definitions` contains the external fundef of `setterSpec context` at
`certificate.setterIdentifier`. -/
theorem setterMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.setterIdentifier,
      .function (RuntimeHeaderClight.externalFundef context (setterSpec context))) ∈
        header.definitions := by
  simpa [setterIdentifier] using
    certificate.setter.member

end HeaderBoundaryCertificate

end CertiLean.EmitC.PartialApplicationHeaderClight

set_option hygiene false in
/-- The membership fact of a row of fixed signature (no index argument) whose namespace defines
`spec`, stated in the current namespace, followed by its boundary certificate
(`extern_row_certificate`): `spec_mem_externalSpecs`, the declaration `spec context` occurs in
`RuntimeHeaderClight.externalSpecs context`. Used by the rows `lean_run_main`,
`lean_ctor_set_usize` and `lean_internal_panic_unreachable`. -/
local macro "extern_row_facts" : command => `(
/-- The declaration `spec context` of this row occurs in the fixed runtime-header table,
found by its position (`mem_by_index`): the proof compares none of the entries' names. -/
theorem spec_mem_externalSpecs
    (context : ToClight.Context) :
    spec context ∈ RuntimeHeaderClight.externalSpecs context := by
  mem_by_index

extern_row_certificate)

/-!
## Process-entry callback in the reconstructed Lean runtime header

Lean's generated C entry passes the address of its internal `run_main`
function, together with `argc` and `argv`, to `lean_run_main`. This module
isolates the exact CompCert-facing declaration retained by the reconstructed
runtime header. The dynamic relation between this external call and execution
of the selected internal callback is specified separately.
-/

namespace CertiLean.EmitC.RunMainHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_run_main`. -/
def name : String :=
  "lean_run_main"

/-- The external declaration of `lean_run_main`, as `lean.h` declares it: parameters of the Clight
types `lean_object *(*)(int, char **)` (`main_fn`), `int` (`argc`) and `char **` (`argv`), and
result `lean_object *`. -/
def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name,
    [RuntimeHeaderClight.runMainPointerType context,
      RuntimeHeaderClight.signedIntType,
      RuntimeHeaderClight.argumentVectorType context],
    RuntimeHeaderClight.objectPointerType context⟩

/-- The Clight external function of `lean_run_main`: `ToClight.externalFunction` of its name at
the signature of `spec context` under the default calling convention. -/
def external (context : ToClight.Context) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature
      (spec context).arguments (spec context).result
      Clight.defaultCallingConvention)

/-- The external fundef of `spec context` is `external context` with the parameter and result
types of `spec context` under the default calling convention. -/
theorem fundef_eq_external
    (context : ToClight.Context) :
    RuntimeHeaderClight.externalFundef context (spec context) =
      .external (external context)
        (spec context).arguments (spec context).result
        Clight.defaultCallingConvention := by
  rfl

extern_row_facts

end CertiLean.EmitC.RunMainHeaderClight

/-!
## Scalar boxing boundaries in the reconstructed Lean runtime header

Explicit boxing and unboxing select a helper from a finite table.
This module connects every table entry to its exact CompCert-facing type and
to the corresponding reconstructed runtime-header declaration.

`UInt8` and `UInt16` boxing use the internal `lean_box` definition certified
by `BoxHeaderClight`. The remaining box helpers and every unbox helper are
named external semantic boundaries with their exact pinned declarations.
-/

namespace CertiLean.EmitC.ScalarBoxingHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

open CertiLean.EmitC.Correspondence (ScalarBoxingType)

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
Helper result before assignment conversion, and the single formal type of the boxing helper of the same type.
Generic `UInt8` and `UInt16` unboxing returns `size_t`; their scalar destination is narrower.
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

/-- The certificate that `header` declares the unboxing helper of `type` (`unboxSpec`). -/
abbrev UnboxHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (type : ScalarBoxingType) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (unboxSpec context type)

end CertiLean.EmitC.ScalarBoxingHeaderClight

/-!
## Scalar field mutation in the reconstructed Lean runtime header

The LCNF emitter selects one of six scalar constructor setters.
This module ties that finite source type to the exact Surface-C prototype and
the exact CompCert-facing declaration reconstructed from pinned
`lean/lean.h`.
-/

namespace CertiLean.EmitC.ScalarSetHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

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

/-- The Clight external fundef of the scalar setter of `type`. -/
def fundef
    (context : ToClight.Context)
    (type : Correspondence.ScalarFieldType) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef context (spec context type)

/-- The Clight type of `fundef context type` is `void (lean_object *, unsigned, T)` for the value
type `T = clightValueType type`, under the default calling convention. -/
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

/-- The certificate that `header` declares the scalar setter of `type` (`spec`). -/
abbrev HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (type : Correspondence.ScalarFieldType) :=
  RuntimeHeaderClight.ExternalBoundaryCertificate
    context header (spec context type)

end CertiLean.EmitC.ScalarSetHeaderClight

/-!
## Constructor-tag mutation in the reconstructed Lean runtime header

The LCNF emitter calls `lean_ctor_set_tag` with the pinned
`lean.h` prototype `void (lean_object *, uint8_t)`. This module isolates the
exact CompCert-facing declaration retained by the reconstructed header.
Its dynamic state transition is specified separately.
-/

namespace CertiLean.EmitC.SetTagHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_ctor_set_tag`. -/
def name : String :=
  "lean_ctor_set_tag"

/-- The external declaration of `lean_ctor_set_tag`: parameters `lean_object *` and `uint8_t`
and result `void`. -/
def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name,
    [RuntimeHeaderClight.objectPointerType context,
      RuntimeHeaderClight.uint8Type],
    .void⟩

extern_row_certificate

end CertiLean.EmitC.SetTagHeaderClight

/-!
## Machine-word field mutation in the reconstructed Lean runtime header

The LCNF emitter calls `lean_ctor_set_usize` with the pinned
`lean.h` prototype
`void (lean_object *, unsigned, size_t)`. This module isolates the exact
CompCert-facing declaration retained by the reconstructed header.
-/

namespace CertiLean.EmitC.USizeSetHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_ctor_set_usize`. -/
def name : String :=
  "lean_ctor_set_usize"

/-- The external declaration of `lean_ctor_set_usize`: parameters `lean_object *`, `unsigned`
and `size_t` and result `void`. -/
def spec (context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name,
    [RuntimeHeaderClight.objectPointerType context,
      RuntimeHeaderClight.uint32Type,
      InitializationHeaderClight.sizeType context],
    .void⟩

extern_row_facts

end CertiLean.EmitC.USizeSetHeaderClight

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

namespace CertiLean.EmitC.UnreachableHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name `lean_internal_panic_unreachable`. -/
def name : String :=
  "lean_internal_panic_unreachable"

/-- The external declaration of `lean_internal_panic_unreachable`: no parameters and result
`void`; it does not depend on the context. -/
def spec (_context : ToClight.Context) :
    RuntimeHeaderClight.ExternalSpec :=
  ⟨name, [], .void⟩

extern_row_facts

end CertiLean.EmitC.UnreachableHeaderClight
