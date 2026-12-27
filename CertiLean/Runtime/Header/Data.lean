/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Runtime.Header.Main
public meta import CertiLean.Runtime.Lowering.LP64

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Runtime.Header.IsShared
public import CertiLean.Runtime.Header.MainBoundary
public import CertiLean.Runtime.Header.Release

import all Init.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The runtime header with the reference-count bodies

`DataRuntimeHeaderClight.build` is `InlineRuntimeHeaderClight.build` with six
more static-inline helpers of Lean 4.37's `lean.h` supplied by their pinned
bodies:

* `lean_internal_get_rc`, `lean_internal_sub_rc`, `lean_dec_ref` and
  `lean_dec`, pinned in `CtorReleaseHeaderClight`;
* `lean_is_st` and `lean_is_exclusive`, pinned in `IsSharedHeaderClight`.

Both modules pin `lean_internal_get_rc`. At the identifiers of this header
(`exclusiveIdentifiers`) the two bodies are the same function by definition
(`exclusiveGetRcFunction_eq`), and the header contains it once. The exclusivity
fixture's `lean_object` is an anonymous `typedef struct`; here its bodies use the
header's `lean_object` composite, whose members are those of the fixture
(`isSharedObjectComposite_eq`).

The fixtures are post-`SimplLocals` Clight2. As in `InlineRuntimeHeaderClight`,
the header carries the Clight1 forms (`Clight1Header.withoutLiftedLocals`:
parameters are read from memory; none of the six helpers has a source local).

The external declarations of the six names are dropped the way
`InlineRuntimeHeaderClight.externalSpecs` drops its transparent names: `externalSpecs`
is the list literal of the other entries, generated when it is elaborated, and
`externalSpecs_eq_filter` is its equation with the filter by `isInternalName`, so no
declaration of `externalSpecs` has one of the six names.
`lean_dec_ref` calls the out-of-line `lean_dec_ref_cold`, which is not among
the runtime declarations of `RuntimeHeaderClight.externalSpecs`; it is added as
an external declaration (`decRefColdSpec`). `lean_dec` calls the adapted
external `lean_is_scalar` already declared by the inline slice. The increment
entry points `lean_inc`, `lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n`
remain external declarations.

`build` is the instance of the general `buildWith specs extra` at `externalSpecs` and no extra
definition: `buildWith` declares the externals of `specs` and places the definitions that `extra`
gives at the inline identifiers after the six `definitions`. `DataSetterRuntimeHeaderClight.build`
is its instance with the setter bodies, so one build witness (`BuildWitness`,
`buildWitness_nonempty`, over every `specs` and `extra`) serves both headers.

From one successful build (`buildWitness_nonempty`) the header supplies:

* `boxCertificate_of_build` and `literalCertificate_of_build`, the source-stage
  `lean_box` and literal boundaries;
* `inlineBoundaryCertificate_of_build`, the generated-main inline slice;
* `ownershipCertificate_of_build`, the four increment declarations;
* `releaseBoundaryCertificate_of_build`, the Clight1 `lean_dec` /
  `lean_dec_ref` chain with `lean_is_scalar` and `lean_dec_ref_cold`;
* `exclusiveBoundaryCertificate_of_build`, the Clight1 `lean_is_exclusive`
  chain.

The exclusivity certificate holds at every header that contains the three
`exclusiveDefinitions` and the `lean_object` composite at identifiers that
`identifiers` resolves (`ExclusiveBoundaryCertificate.of_members`). The
inline-closure header `InlineRuntimeHeaderClight.build` defines these three
bodies as well, so it has the certificate too
(`InlineRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build`).

`lp64Header` is the header built for `LP64ClightContext.context`, evaluated by
the kernel.

The initialization, box, external and inline certificates and `lp64Header`
with `lp64Header_eq` are declared by the commands `data_header_certificates`
and `data_header_lp64`, which `DataSetterRuntimeHeaderClight` runs as well;
`build_compositeTypes_eq` comes from the command `header_compositeTypes_eq` of
`InlineRuntimeHeaderClight`.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

-- The result monad of header construction.
export CertiLean.EmitC.ToClight (Result)

/-! ## Names and external declarations -/

/-- Header names supplied here by internal bodies. -/
def internalNames : List String := [
  "lean_internal_get_rc",
  "lean_internal_sub_rc",
  "lean_dec_ref",
  "lean_dec",
  "lean_is_st",
  "lean_is_exclusive"
]

/-- Whether `name` is one of the six `internalNames`. -/
def isInternalName (name : String) : Bool :=
  internalNames.contains name

/-- The out-of-line `void lean_dec_ref_cold(lean_object *)` called by `lean_dec_ref`. -/
def decRefColdSpec
    (context : ToClight.Context) : RuntimeHeaderClight.ExternalSpec :=
  ⟨"lean_dec_ref_cold", [RuntimeHeaderClight.objectPointerType context], .void⟩

/--
The external declarations of `InlineRuntimeHeaderClight` whose names are not
supplied here by internal bodies, followed by `lean_dec_ref_cold`: the entries of
`InlineRuntimeHeaderClight.externalSpecs context`, in their order, whose names are not in
`internalNames`, as the list literal that `entries_except%` generates when this definition is
elaborated, marking an entry by `isInternalName` of its name at `LP64ClightContext.context` (no
name depends on the context). Evaluating it unfolds the kept entries only and compares no names;
`externalSpecs_eq_filter` is the equation with the filter by `isInternalName`, at every context.
-/
def externalSpecs
    (context : ToClight.Context) :
    List RuntimeHeaderClight.ExternalSpec :=
  entries_except%
      ((InlineRuntimeHeaderClight.externalSpecs LP64ClightContext.context).map fun specification =>
        isInternalName specification.name)
      (InlineRuntimeHeaderClight.externalSpecs context) ++
    [decRefColdSpec context]

/--
`externalSpecs` is `InlineRuntimeHeaderClight.externalSpecs` without the entries whose names are
internal, followed by `lean_dec_ref_cold`.
-/
theorem externalSpecs_eq_filter
    (context : ToClight.Context) :
    externalSpecs context =
      (InlineRuntimeHeaderClight.externalSpecs context).filter
          (fun specification => !isInternalName specification.name) ++
        [decRefColdSpec context] :=
  by rfl

/--
A member of `RuntimeHeaderClight.externalSpecs` whose name is in neither
`InlineRuntimeHeaderClight.transparentNames` nor `internalNames` is a member of
`externalSpecs`.
-/
theorem mem_externalSpecs
    {context : ToClight.Context}
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member : specification ∈ RuntimeHeaderClight.externalSpecs context)
    (transparent :
      InlineRuntimeHeaderClight.isTransparentName specification.name = false)
    (internal : isInternalName specification.name = false) :
    specification ∈ externalSpecs context := by
  rw [externalSpecs_eq_filter]
  exact List.mem_append_left _ <|
    List.mem_filter.mpr
      ⟨InlineRuntimeHeaderClight.mem_externalSpecs member transparent, by simp [internal]⟩

/-- `lean_dec_ref_cold` is a member of `externalSpecs`. -/
theorem decRefColdSpec_mem_externalSpecs
    (context : ToClight.Context) :
    decRefColdSpec context ∈ externalSpecs context :=
  List.mem_append_right _ (List.mem_singleton_self _)

/-! ## Identifiers -/

/-- A successful `resolveIdentifier` returns the context's identifier of the name. -/
theorem identifier_eq_of_resolveIdentifier
    {context : ToClight.Context}
    {name : String}
    {identifier : Clight.Ident}
    (resolved :
      InlineHeaderClight.resolveIdentifier context name = .ok identifier) :
    context.identifier name = some identifier := by
  unfold InlineHeaderClight.resolveIdentifier at resolved
  revert resolved
  cases context.identifier name with
  | none => intro resolved; cases resolved
  | some found => intro resolved; cases resolved; rfl

/-- A successful `resolveFreshIdentifier` returns the context's fresh identifier. -/
theorem freshIdentifier_eq_of_resolveFreshIdentifier
    {context : ToClight.Context}
    {index : Nat}
    {identifier : Clight.Ident}
    (resolved :
      InlineHeaderClight.resolveFreshIdentifier context index =
        .ok identifier) :
    context.freshIdentifier index = some identifier := by
  unfold InlineHeaderClight.resolveFreshIdentifier at resolved
  revert resolved
  cases context.freshIdentifier index with
  | none => intro resolved; cases resolved
  | some found => intro resolved; cases resolved; rfl

/-- The frontend names of the identifiers used by the reference-count bodies. -/
structure IdentifierCertificate
    (context : ToClight.Context)
    (inlineIds : InlineHeaderClight.Identifiers)
    (ids : Identifiers) : Prop where
  projection_eq : ids.release.projection = inlineIds.projection
  isScalar_eq : ids.release.isScalar = inlineIds.isScalar
  objectCompositeIdentifier_eq :
    context.identifier "lean_object" =
      some ids.release.projection.objectComposite
  referenceCountFieldIdentifier_eq :
    context.identifier "m_rc" =
      some ids.release.projection.referenceCountField
  scalarSizeFieldIdentifier_eq :
    context.identifier "m_cs_sz" =
      some ids.release.projection.scalarSizeField
  otherFieldIdentifier_eq :
    context.identifier "m_other" = some ids.release.projection.otherField
  tagFieldIdentifier_eq :
    context.identifier "m_tag" = some ids.release.projection.tagField
  objectParameterIdentifier_eq :
    context.identifier "o" = some ids.release.projection.objectParameter
  callTemporaryIdentifier_eq :
    context.freshIdentifier 0 = some ids.release.projection.callTemporary
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.release.secondCallTemporary
  isScalarIdentifier_eq :
    context.identifier "lean_is_scalar" = some ids.release.isScalar
  getRcIdentifier_eq :
    context.identifier "lean_internal_get_rc" = some ids.release.getRc
  subRcIdentifier_eq :
    context.identifier "lean_internal_sub_rc" = some ids.release.subRc
  subParameterIdentifier_eq :
    context.identifier "sub" = some ids.release.subParameter
  decRefColdIdentifier_eq :
    context.identifier "lean_dec_ref_cold" = some ids.release.decRefCold
  decRefIdentifier_eq :
    context.identifier "lean_dec_ref" = some ids.release.decRef
  decIdentifier_eq :
    context.identifier "lean_dec" = some ids.release.dec
  releaseIdentifier_eq :
    context.identifier "lean_ctor_release" = some ids.release.release
  objectsLocalIdentifier_eq :
    context.identifier "objs" = some ids.release.objectsLocal
  isStIdentifier_eq :
    context.identifier "lean_is_st" = some ids.isSt
  isExclusiveIdentifier_eq :
    context.identifier "lean_is_exclusive" = some ids.isExclusive

/--
The identifiers resolved by `identifiers` from a successful
`InlineHeaderClight.identifiers` satisfy `IdentifierCertificate`.
-/
theorem identifierCertificate_of_identifiers
    {context : ToClight.Context}
    {inlineIds : InlineHeaderClight.Identifiers}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {ids : Identifiers}
    (inlineResolved :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (resolved :
      identifiers context inlineIds initializationIds = .ok ids) :
    IdentifierCertificate context inlineIds ids := by
  lowering_cases resolved [identifiers]
    with getRc subRc subParameter decRefCold decRef dec ctorRelease
      objectsLocal isSt isExclusive
  subst resolved
  lowering_cases inlineResolved [InlineHeaderClight.identifiers]
    with objectComposite ctorComposite referenceCountField scalarSizeField
      otherField tagField headerField objectsField objectParameter
      indexParameter offsetParameter resultParameter toCtor
      objectPointerData objectGet usizeGet uint8Get uint16Get uint32Get
      uint64Get floatGet float32Get isScalar unbox pointerTag objectTag
      unboxUInt32 resultIsOk resultGetValue firstTemporary secondTemporary
      thirdTemporary
  subst inlineResolved
  exact {
    projection_eq := rfl
    isScalar_eq := rfl
    objectCompositeIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hobjectComposite
    referenceCountFieldIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hreferenceCountField
    scalarSizeFieldIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hscalarSizeField
    otherFieldIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hotherField
    tagFieldIdentifier_eq := identifier_eq_of_resolveIdentifier htagField
    objectParameterIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hobjectParameter
    callTemporaryIdentifier_eq :=
      freshIdentifier_eq_of_resolveFreshIdentifier hfirstTemporary
    secondCallTemporaryIdentifier_eq :=
      freshIdentifier_eq_of_resolveFreshIdentifier hsecondTemporary
    isScalarIdentifier_eq := identifier_eq_of_resolveIdentifier hisScalar
    getRcIdentifier_eq := identifier_eq_of_resolveIdentifier hgetRc
    subRcIdentifier_eq := identifier_eq_of_resolveIdentifier hsubRc
    subParameterIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hsubParameter
    decRefColdIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hdecRefCold
    decRefIdentifier_eq := identifier_eq_of_resolveIdentifier hdecRef
    decIdentifier_eq := identifier_eq_of_resolveIdentifier hdec
    releaseIdentifier_eq := identifier_eq_of_resolveIdentifier hctorRelease
    objectsLocalIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hobjectsLocal
    isStIdentifier_eq := identifier_eq_of_resolveIdentifier hisSt
    isExclusiveIdentifier_eq :=
      identifier_eq_of_resolveIdentifier hisExclusive }

/-! ## Clight1 bodies -/

/-- Clight1 `lean_internal_get_rc`. -/
def getRcFunction
    (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals (CtorReleaseHeaderClight.getRcFunction ids)

/-- Clight1 `lean_internal_sub_rc`. -/
def subRcFunction
    (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals (CtorReleaseHeaderClight.subRcFunction ids)

/-- Clight1 `lean_dec_ref`. -/
def decRefFunction
    (ids : CtorReleaseHeaderClight.Identifiers) : Clight.Function :=
  Clight1Header.withoutLiftedLocals
    (CtorReleaseHeaderClight.decRefFunction ids)

/--
The Clight1 forms of the two `lean_internal_get_rc` bodies are equal at
`exclusiveIdentifiers`.
-/
theorem exclusiveGetRcFunction_eq (ids : Identifiers) :
    exclusiveGetRcFunction (exclusiveIdentifiers ids) =
      getRcFunction ids.release :=
  rfl

/--
The exclusivity fixture's `lean_object` layout at `exclusiveIdentifiers` is the
header's `lean_object` composite.
-/
theorem isSharedObjectComposite_eq (ids : Identifiers) :
    (exclusiveIdentifiers ids).composite =
      ids.release.projection.composite :=
  rfl

/--
The header's `lean_dec_ref_cold` declaration is the release slice's when
`lean_object` is the release slice's object type.
-/
theorem externalFundef_decRefColdSpec
    {context : ToClight.Context}
    {ids : CtorReleaseHeaderClight.Identifiers}
    (leanObjectType :
      context.leanObjectType = ids.projection.objectType) :
    RuntimeHeaderClight.externalFundef context (decRefColdSpec context) =
      CtorReleaseHeaderClight.decRefColdFundef context ids := by
  have pointer :
      RuntimeHeaderClight.objectPointerType context =
        ids.projection.objectPointerType := by
    change ToClight.pointerType context.leanObjectType = _
    rw [leanObjectType]
    rfl
  simp only [RuntimeHeaderClight.externalFundef,
    CtorReleaseHeaderClight.decRefColdFundef, decRefColdSpec, pointer]

/--
The six internal definitions: `lean_internal_get_rc`, `lean_internal_sub_rc`,
`lean_dec_ref`, `lean_dec`, `lean_is_st` and `lean_is_exclusive`.
-/
def definitions (ids : Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.release.getRc, .function (.internal (getRcFunction ids.release))),
  (ids.release.subRc, .function (.internal (subRcFunction ids.release))),
  (ids.release.decRef, .function (.internal (decRefFunction ids.release))),
  (ids.release.dec, .function (.internal (decFunction ids.release))),
  (ids.isSt, .function (.internal (isStFunction (exclusiveIdentifiers ids)))),
  (ids.isExclusive,
    .function (.internal (isExclusiveFunction (exclusiveIdentifiers ids))))
]

/-- The six definitions contain the three of `exclusiveDefinitions` at `exclusiveIdentifiers`. -/
theorem exclusiveDefinitions_mem_definitions (ids : Identifiers) :
    ∀ definition ∈ exclusiveDefinitions (exclusiveIdentifiers ids),
      definition ∈ definitions ids := by
  intro definition member
  simp only [exclusiveDefinitions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rw [exclusiveGetRcFunction_eq]
    simp [definitions, exclusiveIdentifiers]
  all_goals simp [definitions, exclusiveIdentifiers]

/-- The Clight1 inline definitions contain the adapted external `lean_is_scalar`. -/
theorem isScalar_mem_inlineDefinitions
    (ids : InlineHeaderClight.Identifiers) :
    (ids.isScalar,
      .function
        (LeanObjectTagClight.isScalarFundef
          (InlineHeaderClight.objectTagIdentifiers ids))) ∈
        Clight1Header.inlineDefinitions ids := by
  have member :
      (ids.isScalar,
        .function
          (LeanObjectTagClight.isScalarFundef
            (InlineHeaderClight.objectTagIdentifiers ids))) ∈
        InlineHeaderClight.definitions ids := by
    simp [InlineHeaderClight.definitions,
      InlineHeaderClight.objectTagIdentifiers,
      LeanObjectTagClight.definitions]
  simpa [Clight1Header.inlineDefinitions,
    Clight1.RestoreLiftedBindings.definition,
    Clight1.RestoreLiftedBindings.globDef,
    Clight1.RestoreLiftedBindings.fundef,
    LeanObjectTagClight.isScalarFundef,
    AdaptedHeader.isScalarFundef] using
    Clight1.RestoreLiftedBindings.definition_mem_definitionsWithoutLiftedLocals
      member

/-! ## The header -/

/--
`InlineRuntimeHeaderClight.build` with the six `definitions` after the inline slice in place of
its three `exclusiveDefinitions` (which `definitions` contains), followed by the definitions that
`extra` gives at the inline identifiers, and the external declarations of
`RuntimeHeaderClight.withInitializers` of `specs` in place of those over
`InlineRuntimeHeaderClight.externalSpecs`. The composites and the public
names are built as there. `build` is the header at `externalSpecs` with no extra definition,
`DataSetterRuntimeHeaderClight.build` the one with the setter bodies.
-/
def buildWith
    (specs : ToClight.Context → List RuntimeHeaderClight.ExternalSpec)
    (extra : ToClight.Context → InlineHeaderClight.Identifiers →
      Result (List (Clight.Ident × Clight.GlobDef)))
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    Result Program.HeaderBoundary := do
  let onceCellIds ← OnceCellClight.identifiers context
  let initializationIds ← RuntimeHeaderClight.identifiers context
  let literalIds ← LiteralInlineClight.identifiers context
  let inlineIds ← InlineHeaderClight.identifiers context
  let dataIds ← identifiers context inlineIds initializationIds
  let extraDefinitions ← extra context inlineIds
  let externalDefinitions ←
    (RuntimeHeaderClight.withInitializers (specs context)
      context importedInitializationFunctions).mapM
        (RuntimeHeaderClight.lowerExternal context)
  let headerDefinitions := [
    (initializationIds.box,
      .function (.internal
        (Clight1Header.boxFunction context initializationIds))),
    (initializationIds.mkOk,
      .function (.internal
        (Clight1Header.mkOkFunction
          context initializationIds))),
    (literalIds.usizeToNat,
      .function (.internal
        (Clight1Header.usizeToNatFunction
          context initializationIds literalIds))),
    (literalIds.unsignedToNat,
      .function (.internal
        (Clight1Header.unsignedToNatFunction context literalIds))),
    (initializationIds.allocCtor,
      .function
        (InitializationHeaderClight.allocCtorFundef context)),
    (initializationIds.ctorSet,
      .function
        (InitializationHeaderClight.ctorSetFundef context))
  ] ++ Clight1Header.inlineDefinitions inlineIds ++
    definitions dataIds ++ extraDefinitions ++ externalDefinitions
  pure {
    compositeTypes :=
      Clight1Header.compositeTypes inlineIds ++
        [OnceCellClight.composite onceCellIds]
    definitions := headerDefinitions
    publicInDefinitionOrder :=
      [initializationIds.allocCtor, initializationIds.ctorSet,
        inlineIds.isScalar] ++
        externalDefinitions.map Prod.fst
  }

/-- `buildWith` at `externalSpecs` with no extra definition. -/
def build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    Result Program.HeaderBoundary :=
  buildWith externalSpecs (fun _ _ => pure []) context importedInitializationFunctions

/--
The data of one successful `buildWith specs extra`: the resolved identifiers, the lowered
external definitions, the extra definitions, the two `lean_object` composites, and the
membership of each internal definition in the header.
-/
structure BuildWitness
    (specs : ToClight.Context → List RuntimeHeaderClight.ExternalSpec)
    (extra : ToClight.Context → InlineHeaderClight.Identifiers →
      Result (List (Clight.Ident × Clight.GlobDef)))
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary) : Type
    extends SourceStageWitness context
      (RuntimeHeaderClight.withInitializers (specs context) context importedInitializationFunctions)
      header where
  inlineIds : InlineHeaderClight.Identifiers
  dataIds : Identifiers
  extraDefinitions : List (Clight.Ident × Clight.GlobDef)
  inlineIdentifiers_eq :
    InlineHeaderClight.identifiers context = .ok inlineIds
  identifiers_eq :
    identifiers context inlineIds initializationIds = .ok dataIds
  extraDefinitions_eq :
    extra context inlineIds = .ok extraDefinitions
  objectCompositeMember :
    inlineIds.projection.composite ∈
      header.compositeTypes
  ctorCompositeMember :
    ProjectionHeaderClight.ctorComposite inlineIds.projection ∈
      header.compositeTypes
  inlineMember :
    ∀ definition ∈ Clight1Header.inlineDefinitions inlineIds,
      definition ∈ header.definitions
  dataMember :
    ∀ definition ∈ definitions dataIds,
      definition ∈ header.definitions
  extraMember :
    ∀ definition ∈ extraDefinitions,
      definition ∈ header.definitions

/-! ## The certificates every data header shares -/

set_option hygiene false in
/--
`data_header_certificates` declares, in the current namespace whose `build` is an instance of
the general `buildWith`, the six certificates that a successful `build` gives through the witness
`DataRuntimeHeaderClight.buildWitness_nonempty` (it extends `SourceStageWitness` with the
inline-slice fields `inlineIds`, `inlineIdentifiers_eq`, `objectCompositeMember`,
`ctorCompositeMember` and `inlineMember`):
`initializationBoundaryCertificate_of_build`, `boxCertificate_of_build`,
`externalBoundaryCertificate_of_build` (for every member of the namespace's
`externalSpecs`), `inlineBoundaryCertificate_of_build`,
`literalCertificate_of_build` (the namespace's `externalSpecs` contain the three
literal externals) and `ownershipCertificate_of_build` (they contain the four
increment externals). This header and `DataSetterRuntimeHeaderClight` run it.
-/
macro "data_header_certificates" : command => `(
  /--
  Successful construction retains the source-stage initialization slice:
  `lean_box`, `lean_io_result_mk_ok`, `lean_alloc_ctor` and `lean_ctor_set`
  with their resolved identifiers.
  -/
  theorem initializationBoundaryCertificate_of_build
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (built :
        build context importedInitializationFunctions = .ok header) :
      ∃ ids,
        Clight1.RuntimeHeader.InitializationBoundaryCertificate
          context header ids :=
    (DataRuntimeHeaderClight.buildWitness_nonempty _ _
      context importedInitializationFunctions header built).elim
      fun witness => ⟨_, witness.toSourceStageWitness.initializationBoundaryCertificate⟩

  /-- Successful construction exposes the source-stage `lean_box`. -/
  theorem boxCertificate_of_build
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (built :
        build context importedInitializationFunctions = .ok header) :
      Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate context header) :=
    (DataRuntimeHeaderClight.buildWitness_nonempty _ _
      context importedInitializationFunctions header built).elim
      fun witness => witness.toSourceStageWitness.boxCertificate

  /-- Successful construction declares every member of `externalSpecs`. -/
  theorem externalBoundaryCertificate_of_build
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (specification : RuntimeHeaderClight.ExternalSpec)
      (specificationMember : specification ∈ externalSpecs context)
      (built :
        build context importedInitializationFunctions = .ok header) :
      Nonempty
        (RuntimeHeaderClight.ExternalBoundaryCertificate
          context header specification) :=
    (DataRuntimeHeaderClight.buildWitness_nonempty _ _
      context importedInitializationFunctions header built).elim
      fun witness =>
        witness.toSourceStageWitness.externalBoundaryCertificate
          (List.mem_append_left _ specificationMember)

  /-- Successful construction retains the transparent generated-main inline slice. -/
  theorem inlineBoundaryCertificate_of_build
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (ids : InlineHeaderClight.Identifiers)
      (identifiers_eq :
        InlineHeaderClight.identifiers context = .ok ids)
      (pointerBits : context.target.pointerBits = 64)
      (leanObjectType :
        context.leanObjectType = InlineHeaderClight.objectType ids)
      (built :
        build context importedInitializationFunctions = .ok header) :
      Clight1Header.HeaderBoundaryCertificate context header ids := by
    obtain ⟨witness⟩ :=
      DataRuntimeHeaderClight.buildWitness_nonempty _ _
        context importedInitializationFunctions header built
    obtain rfl : witness.inlineIds = ids :=
      Except.ok.inj (witness.inlineIdentifiers_eq.symm.trans identifiers_eq)
    exact {
      identifiers_eq
      pointerBits
      leanObjectType
      objectCompositeMember := witness.objectCompositeMember
      ctorCompositeMember := witness.ctorCompositeMember
      definitionsMember := witness.inlineMember }

  /-- Successful construction exposes the complete source-stage literal slice. -/
  theorem literalCertificate_of_build
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (built :
        build context importedInitializationFunctions = .ok header) :
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate context header) :=
    (DataRuntimeHeaderClight.buildWitness_nonempty _ _
      context importedInitializationFunctions header built).elim
      fun witness =>
        witness.toSourceStageWitness.literalCertificate
          (by mem_by_index) (by mem_by_index) (by mem_by_index)

  /--
  Successful construction declares `lean_inc`, `lean_inc_ref`, `lean_inc_n` and
  `lean_inc_ref_n` as external functions.
  -/
  theorem ownershipCertificate_of_build
      (context : ToClight.Context)
      (importedInitializationFunctions : List String)
      (header : Program.HeaderBoundary)
      (built :
        build context importedInitializationFunctions = .ok header) :
      Nonempty (OwnershipHeaderClight.HeaderBoundaryCertificate context header) :=
    OwnershipHeaderClight.HeaderBoundaryCertificate.nonempty_of_externals
      (externalBoundaryCertificate_of_build context importedInitializationFunctions header _
        (by mem_by_index) built)
      (externalBoundaryCertificate_of_build context importedInitializationFunctions header _
        (by mem_by_index) built)
      (externalBoundaryCertificate_of_build context importedInitializationFunctions header _
        (by mem_by_index) built)
      (externalBoundaryCertificate_of_build context importedInitializationFunctions header _
        (by mem_by_index) built))

set_option hygiene false in
/--
`data_header_lp64` declares, in the current namespace, `lp64Header`, the
header that the namespace's `build` gives for `LP64ClightContext.context`
(evaluated by the kernel), and `lp64Header_eq`, the equation of that build.
-/
macro "data_header_lp64" : command => `(
  /-- The header built for `LP64ClightContext.context`, evaluated by the kernel. -/
  def lp64Header : Program.HeaderBoundary :=
    CertiLean.EndToEnd.okValue (build LP64ClightContext.context [])
      (by decide +kernel)

  /-- `build` succeeds on `LP64ClightContext.context` with `lp64Header`. -/
  theorem lp64Header_eq :
      build LP64ClightContext.context [] = .ok lp64Header :=
    CertiLean.EndToEnd.eq_okValue _ _)

/-- Extract the build witness from a successful build, at every `specs` and `extra`. -/
theorem buildWitness_nonempty
    (specs : ToClight.Context → List RuntimeHeaderClight.ExternalSpec)
    (extra : ToClight.Context → InlineHeaderClight.Identifiers →
      Result (List (Clight.Ident × Clight.GlobDef)))
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      buildWith specs extra context importedInitializationFunctions = .ok header) :
    Nonempty
      (BuildWitness specs extra context importedInitializationFunctions header) := by
  lowering_cases built [buildWith]
    with onceCellIds initializationIds literalIds inlineIds dataIds
      extraDefinitions externalDefinitions
  subst built
  exact ⟨{
    initializationIds
    literalIds
    inlineIds
    dataIds
    extraDefinitions
    externalDefinitions
    initializationIdentifiers_eq := hinitializationIds
    literalIdentifiers_eq := hliteralIds
    inlineIdentifiers_eq := hinlineIds
    identifiers_eq := hdataIds
    extraDefinitions_eq := hextraDefinitions
    externalDefinitions_eq := hexternalDefinitions
    boxMember := by simp [Clight1Header.boxFunction]
    mkOkMember := by simp [Clight1Header.mkOkFunction]
    usizeToNatMember := by simp [Clight1Header.usizeToNatFunction]
    unsignedToNatMember := by simp [Clight1Header.unsignedToNatFunction]
    allocCtorMember := by simp
    ctorSetMember := by simp
    objectCompositeMember := by
      simp [Clight1Header.compositeTypes,
        InlineHeaderClight.compositeTypes]
    ctorCompositeMember := by
      simp [Clight1Header.compositeTypes,
        InlineHeaderClight.compositeTypes]
    inlineMember := by
      intro definition member
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr member)))
    dataMember := by
      intro definition member
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr member))
    extraMember := by
      intro definition member
      simp only [List.mem_append]
      exact Or.inl (Or.inr member)
    externalMember := by
      intro definition member
      simp [member] }⟩

header_compositeTypes_eq buildWith

/-! ## Source-stage and inline boundaries -/

data_header_certificates

/-! ## Reference-count boundaries -/

/--
The Clight1 `lean_dec` / `lean_dec_ref` chain of a header: the frontend names
of the release identifiers it uses, the `lean_object` layout, the adapted
external `lean_is_scalar`, the Clight1 bodies of `lean_internal_get_rc`,
`lean_internal_sub_rc`, `lean_dec_ref` and `lean_dec`, and the external
`lean_dec_ref_cold`.
-/
structure ReleaseBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : CtorReleaseHeaderClight.Identifiers) : Prop where
  pointerBits : context.target.pointerBits = 64
  leanObjectType :
    context.leanObjectType = ids.projection.objectType
  objectCompositeMember :
    ids.projection.composite ∈
      header.compositeTypes
  objectCompositeIdentifier_eq :
    context.identifier "lean_object" = some ids.projection.objectComposite
  referenceCountFieldIdentifier_eq :
    context.identifier "m_rc" = some ids.projection.referenceCountField
  scalarSizeFieldIdentifier_eq :
    context.identifier "m_cs_sz" = some ids.projection.scalarSizeField
  otherFieldIdentifier_eq :
    context.identifier "m_other" = some ids.projection.otherField
  tagFieldIdentifier_eq :
    context.identifier "m_tag" = some ids.projection.tagField
  objectParameterIdentifier_eq :
    context.identifier "o" = some ids.projection.objectParameter
  callTemporaryIdentifier_eq :
    context.freshIdentifier 0 = some ids.projection.callTemporary
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.secondCallTemporary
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
  isScalarMember :
    (ids.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef ids)) ∈
      header.definitions
  getRcMember :
    (ids.getRc, .function (.internal (getRcFunction ids))) ∈
      header.definitions
  subRcMember :
    (ids.subRc, .function (.internal (subRcFunction ids))) ∈
      header.definitions
  decRefColdMember :
    (ids.decRefCold,
      .function (CtorReleaseHeaderClight.decRefColdFundef context ids)) ∈
      header.definitions
  decRefMember :
    (ids.decRef, .function (.internal (decRefFunction ids))) ∈
      header.definitions
  decMember :
    (ids.dec, .function (.internal (decFunction ids))) ∈
      header.definitions

/--
The Clight1 `lean_is_exclusive` chain of a header: the frontend names of the
exclusivity identifiers, the `lean_object` layout, and the Clight1 bodies of
`lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive`.
-/
structure ExclusiveBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : IsSharedHeaderClight.Identifiers) : Prop where
  pointerBits : context.target.pointerBits = 64
  leanObjectType :
    context.leanObjectType = ids.objectType
  objectCompositeMember :
    ids.composite ∈ header.compositeTypes
  objectCompositeIdentifier_eq :
    context.identifier "lean_object" = some ids.objectComposite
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
  callTemporaryIdentifier_eq :
    context.freshIdentifier 0 = some ids.callTemporary
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.secondCallTemporary
  getRcIdentifier_eq :
    context.identifier "lean_internal_get_rc" = some ids.getRc
  isStIdentifier_eq :
    context.identifier "lean_is_st" = some ids.isSt
  isExclusiveIdentifier_eq :
    context.identifier "lean_is_exclusive" = some ids.isExclusive
  getRcMember :
    (ids.getRc, .function (.internal (exclusiveGetRcFunction ids))) ∈
      header.definitions
  isStMember :
    (ids.isSt, .function (.internal (isStFunction ids))) ∈
      header.definitions
  isExclusiveMember :
    (ids.isExclusive, .function (.internal (isExclusiveFunction ids))) ∈
      header.definitions

/--
Successful construction by `buildWith specs extra` retains the Clight1 `lean_dec` /
`lean_dec_ref` chain, at identifiers whose projection identifiers are those of `inlineIds`,
whenever `specs` declares `lean_dec_ref_cold`.
-/
theorem releaseBoundaryCertificate_of_buildWith
    (specs : ToClight.Context → List RuntimeHeaderClight.ExternalSpec)
    (extra : ToClight.Context → InlineHeaderClight.Identifiers →
      Result (List (Clight.Ident × Clight.GlobDef)))
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType inlineIds)
    (decRefColdMember : decRefColdSpec context ∈ specs context)
    (built :
      buildWith specs extra context importedInitializationFunctions = .ok header) :
    ∃ ids, ReleaseBoundaryCertificate context header ids ∧
      ids.projection = inlineIds.projection := by
  obtain ⟨witness⟩ :=
    DataRuntimeHeaderClight.buildWitness_nonempty _ _
      context importedInitializationFunctions header built
  obtain rfl : witness.inlineIds = inlineIds :=
    Except.ok.inj
      (witness.inlineIdentifiers_eq.symm.trans inlineIdentifiers_eq)
  have names :=
    identifierCertificate_of_identifiers
      witness.inlineIdentifiers_eq witness.identifiers_eq
  have objectType :
      context.leanObjectType =
        witness.dataIds.release.projection.objectType := by
    rw [leanObjectType]
    show witness.inlineIds.projection.objectType =
      witness.dataIds.release.projection.objectType
    rw [names.projection_eq]
  obtain ⟨decRefCold⟩ :=
    witness.toSourceStageWitness.externalBoundaryCertificate
      (List.mem_append_left _ decRefColdMember)
  have decRefColdIdentifier :
      decRefCold.identifier = witness.dataIds.release.decRefCold :=
    Option.some.inj
      (decRefCold.identifier_eq.symm.trans names.decRefColdIdentifier_eq)
  refine ⟨witness.dataIds.release, {
    pointerBits
    leanObjectType := objectType
    objectCompositeMember := by
      rw [names.projection_eq]
      exact witness.objectCompositeMember
    objectCompositeIdentifier_eq := names.objectCompositeIdentifier_eq
    referenceCountFieldIdentifier_eq :=
      names.referenceCountFieldIdentifier_eq
    scalarSizeFieldIdentifier_eq := names.scalarSizeFieldIdentifier_eq
    otherFieldIdentifier_eq := names.otherFieldIdentifier_eq
    tagFieldIdentifier_eq := names.tagFieldIdentifier_eq
    objectParameterIdentifier_eq := names.objectParameterIdentifier_eq
    callTemporaryIdentifier_eq := names.callTemporaryIdentifier_eq
    secondCallTemporaryIdentifier_eq :=
      names.secondCallTemporaryIdentifier_eq
    isScalarIdentifier_eq := names.isScalarIdentifier_eq
    getRcIdentifier_eq := names.getRcIdentifier_eq
    subRcIdentifier_eq := names.subRcIdentifier_eq
    subParameterIdentifier_eq := names.subParameterIdentifier_eq
    decRefColdIdentifier_eq := names.decRefColdIdentifier_eq
    decRefIdentifier_eq := names.decRefIdentifier_eq
    decIdentifier_eq := names.decIdentifier_eq
    isScalarMember := ?_
    getRcMember := witness.dataMember _ (by simp [definitions])
    subRcMember := witness.dataMember _ (by simp [definitions])
    decRefColdMember := ?_
    decRefMember := witness.dataMember _ (by simp [definitions])
    decMember := witness.dataMember _ (by simp [definitions]) },
    names.projection_eq⟩
  · have member :=
      witness.inlineMember _ (isScalar_mem_inlineDefinitions witness.inlineIds)
    rw [names.isScalar_eq]
    unfold CtorReleaseHeaderClight.isScalarFundef
    rw [names.projection_eq]
    exact member
  · rw [← decRefColdIdentifier, ← externalFundef_decRefColdSpec objectType]
    exact decRefCold.member

/--
Successful construction retains the Clight1 `lean_dec` / `lean_dec_ref` chain, at identifiers
whose projection identifiers are those of `inlineIds`.
-/
theorem releaseBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType inlineIds)
    (built :
      build context importedInitializationFunctions = .ok header) :
    ∃ ids, ReleaseBoundaryCertificate context header ids ∧
      ids.projection = inlineIds.projection :=
  releaseBoundaryCertificate_of_buildWith _ _ context importedInitializationFunctions header
    inlineIds inlineIdentifiers_eq pointerBits leanObjectType
    (decRefColdSpec_mem_externalSpecs context) built

/--
A header with the `lean_object` composite of the inline slice and the three definitions of
`exclusiveDefinitions` at `exclusiveIdentifiers ids`, where `identifiers` resolves `ids` from the
inline slice's identifiers, has the Clight1 `lean_is_exclusive` chain at `exclusiveIdentifiers ids`,
and the projection identifiers of `ids` are those of the inline slice.
-/
theorem ExclusiveBoundaryCertificate.of_members
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {inlineIds : InlineHeaderClight.Identifiers}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {ids : Identifiers}
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (identifiers_eq :
      identifiers context inlineIds initializationIds = .ok ids)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType inlineIds)
    (objectCompositeMember :
      inlineIds.projection.composite ∈
        header.compositeTypes)
    (members :
      ∀ definition ∈ exclusiveDefinitions (exclusiveIdentifiers ids),
        definition ∈ header.definitions) :
    ExclusiveBoundaryCertificate context header (exclusiveIdentifiers ids) ∧
      ids.release.projection = inlineIds.projection := by
  have names :=
    identifierCertificate_of_identifiers inlineIdentifiers_eq identifiers_eq
  refine ⟨{
    pointerBits
    leanObjectType := ?_
    objectCompositeMember := ?_
    objectCompositeIdentifier_eq := names.objectCompositeIdentifier_eq
    referenceCountFieldIdentifier_eq :=
      names.referenceCountFieldIdentifier_eq
    scalarSizeFieldIdentifier_eq := names.scalarSizeFieldIdentifier_eq
    otherFieldIdentifier_eq := names.otherFieldIdentifier_eq
    tagFieldIdentifier_eq := names.tagFieldIdentifier_eq
    objectParameterIdentifier_eq := names.objectParameterIdentifier_eq
    callTemporaryIdentifier_eq := names.callTemporaryIdentifier_eq
    secondCallTemporaryIdentifier_eq :=
      names.secondCallTemporaryIdentifier_eq
    getRcIdentifier_eq := names.getRcIdentifier_eq
    isStIdentifier_eq := names.isStIdentifier_eq
    isExclusiveIdentifier_eq := names.isExclusiveIdentifier_eq
    getRcMember := members _ (by simp [exclusiveDefinitions])
    isStMember := members _ (by simp [exclusiveDefinitions])
    isExclusiveMember := members _ (by simp [exclusiveDefinitions]) },
    names.projection_eq⟩
  · rw [leanObjectType]
    show inlineIds.projection.objectType =
      .struct ids.release.projection.objectComposite Clight.noAttr
    rw [names.projection_eq]
    rfl
  · rw [isSharedObjectComposite_eq, names.projection_eq]
    exact objectCompositeMember

/--
Successful construction by `buildWith specs extra` retains the Clight1 `lean_is_exclusive`
chain, at the exclusivity identifiers of data identifiers whose projection identifiers are those
of `inlineIds`.
-/
theorem exclusiveBoundaryCertificate_of_buildWith
    (specs : ToClight.Context → List RuntimeHeaderClight.ExternalSpec)
    (extra : ToClight.Context → InlineHeaderClight.Identifiers →
      Result (List (Clight.Ident × Clight.GlobDef)))
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType inlineIds)
    (built :
      buildWith specs extra context importedInitializationFunctions = .ok header) :
    ∃ ids : Identifiers,
      ExclusiveBoundaryCertificate context header (exclusiveIdentifiers ids) ∧
        ids.release.projection = inlineIds.projection := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty _ _ context importedInitializationFunctions header built
  obtain rfl : witness.inlineIds = inlineIds :=
    Except.ok.inj
      (witness.inlineIdentifiers_eq.symm.trans inlineIdentifiers_eq)
  exact ⟨witness.dataIds, ExclusiveBoundaryCertificate.of_members witness.inlineIdentifiers_eq
    witness.identifiers_eq pointerBits leanObjectType witness.objectCompositeMember
    fun _ member =>
      witness.dataMember _ (exclusiveDefinitions_mem_definitions _ _ member)⟩

/-- Successful construction retains the Clight1 `lean_is_exclusive` chain. -/
theorem exclusiveBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType inlineIds)
    (built :
      build context importedInitializationFunctions = .ok header) :
    ∃ ids, ExclusiveBoundaryCertificate context header ids :=
  (exclusiveBoundaryCertificate_of_buildWith _ _ context importedInitializationFunctions header
    inlineIds inlineIdentifiers_eq pointerBits leanObjectType built).elim
      fun _ certificate => ⟨_, certificate.1⟩

/-! ## The LP64 header -/

data_header_lp64

end CertiLean.EmitC.GeneratedMain.DataRuntimeHeaderClight

namespace CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/--
Successful construction retains the Clight1 `lean_is_exclusive` chain of
`DataRuntimeHeaderClight.exclusiveDefinitions`, at the exclusivity identifiers of data identifiers
whose projection identifiers are those of `inlineIds`.
-/
theorem exclusiveBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (pointerBits : context.target.pointerBits = 64)
    (leanObjectType :
      context.leanObjectType = InlineHeaderClight.objectType inlineIds)
    (built :
      InlineRuntimeHeaderClight.build context importedInitializationFunctions = .ok header) :
    ∃ ids : DataRuntimeHeaderClight.Identifiers,
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate context header
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids) ∧
        ids.release.projection = inlineIds.projection := by
  lowering_cases built [build, inlineIdentifiers_eq]
    with _ initializationIds _ _ dataIds
  subst built
  exact ⟨dataIds, DataRuntimeHeaderClight.ExclusiveBoundaryCertificate.of_members
    inlineIdentifiers_eq hdataIds pointerBits leanObjectType
    (by simp [Clight1Header.compositeTypes, InlineHeaderClight.compositeTypes])
    fun definition member => by
      simp only [List.mem_append]
      exact Or.inl (Or.inr member)⟩

end CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight
