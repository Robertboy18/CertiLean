/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Data
import LeanCodegen.Runtime.Header.Setter

/-!
# The runtime header with the integer and `size_t` setter bodies

`DataSetterRuntimeHeaderClight.build` is `DataRuntimeHeaderClight.build` with
five more static-inline helpers of Lean 4.35's `lean.h` supplied by their
Clight1 bodies (`Clight1Header.scalarSetFunction` and
`Clight1Header.usizeSetFunction` of `LeanCodegen.Runtime.Header.Setter`):

* `lean_ctor_set_usize`;
* `lean_ctor_set_uint8`, `lean_ctor_set_uint16`, `lean_ctor_set_uint32` and
  `lean_ctor_set_uint64`.

Their external declarations are dropped from
`DataRuntimeHeaderClight.externalSpecs`: `externalSpecs` is the list literal of
the other entries, generated when it is elaborated, and `externalSpecs_eq_filter`
is its equation with the filter by `isSetterName`, so no declaration of
`externalSpecs` has one of the five names.
The bodies call `lean_ctor_obj_cptr` of the inline slice and use the slice's
object parameter `o`, offset parameter `offset`, index parameter `i` and first
call temporary; the value parameter `v` and the five function names are
resolved here (`identifiers`). The float setters `lean_ctor_set_float` and
`lean_ctor_set_float32` remain external declarations
(`floatSetSpec_mem_externalSpecs`), as does `lean_ctor_set_tag`.

From one successful build (`buildWitness_nonempty`) the header supplies the
certificates of `DataRuntimeHeaderClight` (`initializationBoundaryCertificate_of_build`,
`boxCertificate_of_build`, `externalBoundaryCertificate_of_build`,
`literalCertificate_of_build`, `scalarBoxCertificate_of_build`,
`inlineBoundaryCertificate_of_build`,
`ownershipCertificate_of_build`, `releaseBoundaryCertificate_of_build` and
`exclusiveBoundaryCertificate_of_build`) and
`setterBoundaryCertificate_of_build`, the five setter bodies with the
frontend names of their identifiers.

`lp64Header` is the header built for `LP64ClightContext.context`, evaluated by
the kernel.

The initialization, box, external and inline certificates and `lp64Header`
with `lp64Header_eq` come from the commands `data_header_certificates` and
`data_header_lp64` of `DataRuntimeHeaderClight`, and `build_compositeTypes_eq` from the
command `header_compositeTypes_eq` of `InlineRuntimeHeaderClight`.
-/

namespace LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

-- The result monad of header construction.
export LeanCodegen.EmitC.ToClight (Result)

/-! ## Names and external declarations -/

/-- Header names supplied here by internal setter bodies. -/
def setterNames : List String := [
  "lean_ctor_set_usize",
  "lean_ctor_set_uint8",
  "lean_ctor_set_uint16",
  "lean_ctor_set_uint32",
  "lean_ctor_set_uint64"
]

/-- Whether `name` is one of `setterNames`. -/
def isSetterName (name : String) : Bool :=
  setterNames.contains name

/--
The external declarations of `DataRuntimeHeaderClight` without the five setters: the entries of
`DataRuntimeHeaderClight.externalSpecs context`, in their order, whose names are not in
`setterNames`, as the list literal that `entries_except%` generates when this definition is
elaborated, marking an entry by `isSetterName` of its name at `LP64ClightContext.context` (no name
depends on the context). Evaluating it unfolds the kept entries only and compares no names;
`externalSpecs_eq_filter` is the equation with the filter by `isSetterName`, at every context.
-/
def externalSpecs
    (context : ToClight.Context) :
    List RuntimeHeaderClight.ExternalSpec :=
  entries_except%
    ((DataRuntimeHeaderClight.externalSpecs LP64ClightContext.context).map fun specification =>
      isSetterName specification.name)
    (DataRuntimeHeaderClight.externalSpecs context)

/-- `externalSpecs` is `DataRuntimeHeaderClight.externalSpecs` without the entries whose names are setters. -/
theorem externalSpecs_eq_filter
    (context : ToClight.Context) :
    externalSpecs context =
      (DataRuntimeHeaderClight.externalSpecs context).filter fun specification =>
        !isSetterName specification.name :=
  rfl

/-- `externalSpecs` followed by the imported initialization functions
(`RuntimeHeaderClight.importedInitializationSpecs`). -/
def externalSpecsWithInitializers
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    List RuntimeHeaderClight.ExternalSpec :=
  externalSpecs context ++
    RuntimeHeaderClight.importedInitializationSpecs context importedInitializationFunctions

/--
A member of `DataRuntimeHeaderClight.externalSpecs` whose name is not in
`setterNames` is a member of `externalSpecs`.
-/
theorem mem_externalSpecs
    {context : ToClight.Context}
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member : specification ∈ DataRuntimeHeaderClight.externalSpecs context)
    (setter : isSetterName specification.name = false) :
    specification ∈ externalSpecs context := by
  rw [externalSpecs_eq_filter]
  exact List.mem_filter.mpr ⟨member, by simp [setter]⟩

/--
A member of `RuntimeHeaderClight.externalSpecs` whose name is in none of
`InlineRuntimeHeaderClight.transparentNames`, `DataRuntimeHeaderClight.internalNames`
and `setterNames` is a member of `externalSpecs`.
-/
theorem mem_externalSpecs_of_mem_runtime
    {context : ToClight.Context}
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member : specification ∈ RuntimeHeaderClight.externalSpecs context)
    (transparent :
      InlineRuntimeHeaderClight.isTransparentName specification.name = false)
    (internal :
      DataRuntimeHeaderClight.isInternalName specification.name = false)
    (setter : isSetterName specification.name = false) :
    specification ∈ externalSpecs context :=
  mem_externalSpecs
    (DataRuntimeHeaderClight.mem_externalSpecs member transparent internal)
    setter

/--
The external `lean_ctor_set_float` and `lean_ctor_set_float32` are members of
`externalSpecs`.
-/
theorem floatSetSpec_mem_externalSpecs
    (context : ToClight.Context)
    {type : Correspondence.ScalarFieldType}
    (float : type = .float ∨ type = .float32) :
    ScalarSetHeaderClight.spec context type ∈ externalSpecs context := by
  rcases float with rfl | rfl
  · exact mem_externalSpecs_of_mem_runtime
      (ScalarSetHeaderClight.spec_mem_externalSpecs context .float) rfl rfl rfl
  · exact mem_externalSpecs_of_mem_runtime
      (ScalarSetHeaderClight.spec_mem_externalSpecs context .float32) rfl rfl rfl

/-! ## Identifiers and bodies -/

/--
Resolve the setter identifiers: the getter identifiers `projection` of the
inline slice, the value parameter `v` and the five setter names.
-/
def identifiers
    (context : ToClight.Context)
    (projection : ProjectionHeaderClight.Identifiers) :
    Result ConstructorSetterClight.Identifiers := do
  let valueParameter ← InlineHeaderClight.resolveIdentifier context "v"
  let usizeSet ←
    InlineHeaderClight.resolveIdentifier context "lean_ctor_set_usize"
  let uint8Set ←
    InlineHeaderClight.resolveIdentifier context "lean_ctor_set_uint8"
  let uint16Set ←
    InlineHeaderClight.resolveIdentifier context "lean_ctor_set_uint16"
  let uint32Set ←
    InlineHeaderClight.resolveIdentifier context "lean_ctor_set_uint32"
  let uint64Set ←
    InlineHeaderClight.resolveIdentifier context "lean_ctor_set_uint64"
  pure {
    projection
    valueParameter
    usizeSet
    uint8Set
    uint16Set
    uint32Set
    uint64Set }

/--
The five Clight1 setter definitions: `lean_ctor_set_usize` and
`lean_ctor_set_uint8/16/32/64` at the value types of
`ScalarSetHeaderClight.clightValueType`.
-/
def definitions (ids : ConstructorSetterClight.Identifiers) :
    List (Clight.Ident × Clight.GlobDef) := [
  (ids.usizeSet, .function (.internal (Clight1Header.usizeSetFunction ids))),
  (ids.uint8Set,
    .function (.internal (Clight1Header.scalarSetFunction ids
      (ScalarSetHeaderClight.clightValueType .uint8)))),
  (ids.uint16Set,
    .function (.internal (Clight1Header.scalarSetFunction ids
      (ScalarSetHeaderClight.clightValueType .uint16)))),
  (ids.uint32Set,
    .function (.internal (Clight1Header.scalarSetFunction ids
      (ScalarSetHeaderClight.clightValueType .uint32)))),
  (ids.uint64Set,
    .function (.internal (Clight1Header.scalarSetFunction ids
      (ScalarSetHeaderClight.clightValueType .uint64))))
]

/--
The identifier of the internal setter of `type`: `some` of the
`lean_ctor_set_<T>` identifier for the four integer types, `none` for `float`
and `float32`, whose setters stay external.
-/
def scalarSetIdentifier? (ids : ConstructorSetterClight.Identifiers) :
    Correspondence.ScalarFieldType → Option Clight.Ident
  | .uint8 => some ids.uint8Set
  | .uint16 => some ids.uint16Set
  | .uint32 => some ids.uint32Set
  | .uint64 => some ids.uint64Set
  | .float => none
  | .float32 => none

/-! ## The header -/

/--
`DataRuntimeHeaderClight.build` with `definitions` after the reference-count
bodies and the external declarations of `externalSpecsWithInitializers` in place of
those of `DataRuntimeHeaderClight.externalSpecsWithInitializers`. The composites and
the public names are built as there.
-/
def build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    Result Program.HeaderBoundary := do
  let onceCellIds ← OnceCellClight.identifiers context
  let initializationIds ← RuntimeHeaderClight.identifiers context
  let literalIds ← LiteralInlineClight.identifiers context
  let inlineIds ← InlineHeaderClight.identifiers context
  let dataIds ←
    DataRuntimeHeaderClight.identifiers context inlineIds initializationIds
  let setterIds ← identifiers context inlineIds.projection
  let externalDefinitions ←
    (externalSpecsWithInitializers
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
    DataRuntimeHeaderClight.definitions dataIds ++ definitions setterIds ++
    externalDefinitions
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

/--
The data of one successful build: the resolved identifiers, the lowered
external definitions, the two `lean_object` composites, and the membership of
each internal definition in the header.
-/
structure BuildWitness
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary) : Type
    extends SourceStageWitness context
      (externalSpecsWithInitializers context importedInitializationFunctions) header where
  inlineIds : InlineHeaderClight.Identifiers
  dataIds : DataRuntimeHeaderClight.Identifiers
  setterIds : ConstructorSetterClight.Identifiers
  inlineIdentifiers_eq :
    InlineHeaderClight.identifiers context = .ok inlineIds
  identifiers_eq :
    DataRuntimeHeaderClight.identifiers context inlineIds initializationIds =
      .ok dataIds
  setterIdentifiers_eq :
    identifiers context inlineIds.projection = .ok setterIds
  objectCompositeMember :
    ProjectionHeaderClight.objectComposite inlineIds.projection ∈
      header.compositeTypes
  ctorCompositeMember :
    ProjectionHeaderClight.ctorComposite inlineIds.projection ∈
      header.compositeTypes
  inlineMember :
    ∀ definition ∈ Clight1Header.inlineDefinitions inlineIds,
      definition ∈ header.definitions
  dataMember :
    ∀ definition ∈ DataRuntimeHeaderClight.definitions dataIds,
      definition ∈ header.definitions
  setterMember :
    ∀ definition ∈ definitions setterIds,
      definition ∈ header.definitions

/-- Extract the build witness from a successful build. -/
theorem buildWitness_nonempty
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (BuildWitness context importedInitializationFunctions header) := by
  lowering_cases built [build]
    with onceCellIds initializationIds literalIds inlineIds dataIds setterIds
      externalDefinitions
  subst built
  exact ⟨{
    initializationIds
    literalIds
    inlineIds
    dataIds
    setterIds
    externalDefinitions
    initializationIdentifiers_eq := hinitializationIds
    literalIdentifiers_eq := hliteralIds
    inlineIdentifiers_eq := hinlineIds
    identifiers_eq := hdataIds
    setterIdentifiers_eq := hsetterIds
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
    setterMember := by
      intro definition member
      simp only [List.mem_append]
      exact Or.inl (Or.inr member)
    externalMember := by
      intro definition member
      simp [member] }⟩

header_compositeTypes_eq

/-! ## Source-stage and inline boundaries -/

data_header_certificates

/-- Successful construction exposes the complete source-stage literal slice. -/
theorem literalCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (Clight1.LiteralRuntimeHeader.BoundaryCertificate context header) := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty
      context importedInitializationFunctions header built
  have external :=
    externalBoundaryCertificate_of_build context importedInitializationFunctions header
  exact
    Clight1.LiteralRuntimeHeader.BoundaryCertificate.nonempty_of_members
      witness.initializationIdentifiers_eq witness.literalIdentifiers_eq witness.boxMember
      witness.usizeToNatMember witness.unsignedToNatMember
      (external _
        (mem_externalSpecs_of_mem_runtime
          (LiteralHeaderClight.cstrToNatSpec_mem_externalSpecs context) rfl rfl rfl)
        built)
      (external _
        (mem_externalSpecs_of_mem_runtime
          (LiteralHeaderClight.mkStringUncheckedSpec_mem_externalSpecs context) rfl rfl rfl)
        built)
      (external _
        (mem_externalSpecs_of_mem_runtime
          (LiteralHeaderClight.bigUSizeToNatSpec_mem_externalSpecs context) rfl rfl rfl)
        built)

/--
Successful construction supplies the boxing helper of every scalar-boxing
type: `lean_box` for `UInt8` and `UInt16`, the external declaration of the
type's box function for `UInt32`, `UInt64`, `USize`, `Float` and `Float32`.
-/
theorem scalarBoxCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (type : Correspondence.ScalarBoxingType)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        context header type) := by
  cases type with
  | uint8 =>
      exact boxCertificate_of_build
        context importedInitializationFunctions header built
  | uint16 =>
      exact boxCertificate_of_build
        context importedInitializationFunctions header built
  | uint32 =>
      exact externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
        (Clight1.ScalarBoxingHeader.boxSpec context .uint32)
        (mem_externalSpecs_of_mem_runtime
          (Clight1.ScalarBoxingHeader.boxSpec_mem_externalSpecs context .uint32
            (by decide) (by decide))
          rfl rfl rfl)
        built
  | uint64 =>
      exact externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
        (Clight1.ScalarBoxingHeader.boxSpec context .uint64)
        (mem_externalSpecs_of_mem_runtime
          (Clight1.ScalarBoxingHeader.boxSpec_mem_externalSpecs context .uint64
            (by decide) (by decide))
          rfl rfl rfl)
        built
  | usize =>
      exact externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
        (Clight1.ScalarBoxingHeader.boxSpec context .usize)
        (mem_externalSpecs_of_mem_runtime
          (Clight1.ScalarBoxingHeader.boxSpec_mem_externalSpecs context .usize
            (by decide) (by decide))
          rfl rfl rfl)
        built
  | float =>
      exact externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
        (Clight1.ScalarBoxingHeader.boxSpec context .float)
        (mem_externalSpecs_of_mem_runtime
          (Clight1.ScalarBoxingHeader.boxSpec_mem_externalSpecs context .float
            (by decide) (by decide))
          rfl rfl rfl)
        built
  | float32 =>
      exact externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
        (Clight1.ScalarBoxingHeader.boxSpec context .float32)
        (mem_externalSpecs_of_mem_runtime
          (Clight1.ScalarBoxingHeader.boxSpec_mem_externalSpecs context .float32
            (by decide) (by decide))
          rfl rfl rfl)
        built

/-! ## Generated-main boundaries -/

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
    Nonempty (OwnershipHeaderClight.HeaderBoundaryCertificate context header) := by
  have external :=
    externalBoundaryCertificate_of_build context importedInitializationFunctions header
  exact
    OwnershipHeaderClight.HeaderBoundaryCertificate.nonempty_of_externals
      (external _
        (mem_externalSpecs_of_mem_runtime
          (OwnershipHeaderClight.incSpec_mem_externalSpecs context) rfl rfl rfl)
        built)
      (external _
        (mem_externalSpecs_of_mem_runtime
          (OwnershipHeaderClight.incRefSpec_mem_externalSpecs context) rfl rfl rfl)
        built)
      (external _
        (mem_externalSpecs_of_mem_runtime
          (OwnershipHeaderClight.incNSpec_mem_externalSpecs context) rfl rfl rfl)
        built)
      (external _
        (mem_externalSpecs_of_mem_runtime
          (OwnershipHeaderClight.incRefNSpec_mem_externalSpecs context) rfl rfl rfl)
        built)

/-! ## Reference-count boundaries -/

/-- Successful construction retains the Clight1 `lean_dec` / `lean_dec_ref` chain. -/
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
    ∃ ids, DataRuntimeHeaderClight.ReleaseBoundaryCertificate context header ids := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty
      context importedInitializationFunctions header built
  obtain rfl : witness.inlineIds = inlineIds :=
    Except.ok.inj
      (witness.inlineIdentifiers_eq.symm.trans inlineIdentifiers_eq)
  have names :=
    DataRuntimeHeaderClight.identifierCertificate_of_identifiers
      witness.inlineIdentifiers_eq witness.identifiers_eq
  have objectType :
      context.leanObjectType =
        CtorReleaseHeaderClight.objectType witness.dataIds.release := by
    rw [leanObjectType]
    show ProjectionHeaderClight.objectType witness.inlineIds.projection =
      ProjectionHeaderClight.objectType witness.dataIds.release.projection
    rw [names.projection_eq]
  obtain ⟨decRefCold⟩ :=
    externalBoundaryCertificate_of_build
      context importedInitializationFunctions header
      (DataRuntimeHeaderClight.decRefColdSpec context)
      (mem_externalSpecs
        (DataRuntimeHeaderClight.decRefColdSpec_mem_externalSpecs context) rfl)
      built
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
    getRcMember :=
      witness.dataMember _ (by simp [DataRuntimeHeaderClight.definitions])
    subRcMember :=
      witness.dataMember _ (by simp [DataRuntimeHeaderClight.definitions])
    decRefColdMember := ?_
    decRefMember :=
      witness.dataMember _ (by simp [DataRuntimeHeaderClight.definitions])
    decMember :=
      witness.dataMember _ (by simp [DataRuntimeHeaderClight.definitions]) }⟩
  · have member :=
      witness.inlineMember _
        (DataRuntimeHeaderClight.isScalar_mem_inlineDefinitions
          witness.inlineIds)
    rw [names.isScalar_eq]
    unfold CtorReleaseHeaderClight.isScalarFundef
      CtorReleaseHeaderClight.objectPointerType
    rw [names.projection_eq]
    exact member
  · rw [← decRefColdIdentifier,
      ← DataRuntimeHeaderClight.externalFundef_decRefColdSpec objectType]
    exact decRefCold.member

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
    ∃ ids,
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate context header ids := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty
      context importedInitializationFunctions header built
  obtain rfl : witness.inlineIds = inlineIds :=
    Except.ok.inj
      (witness.inlineIdentifiers_eq.symm.trans inlineIdentifiers_eq)
  have names :=
    DataRuntimeHeaderClight.identifierCertificate_of_identifiers
      witness.inlineIdentifiers_eq witness.identifiers_eq
  refine ⟨DataRuntimeHeaderClight.exclusiveIdentifiers witness.dataIds, {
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
    getRcMember := ?_
    isStMember :=
      witness.dataMember _
        (by simp [DataRuntimeHeaderClight.definitions,
          DataRuntimeHeaderClight.exclusiveIdentifiers])
    isExclusiveMember :=
      witness.dataMember _
        (by simp [DataRuntimeHeaderClight.definitions,
          DataRuntimeHeaderClight.exclusiveIdentifiers]) }⟩
  · rw [leanObjectType]
    show ProjectionHeaderClight.objectType witness.inlineIds.projection =
      .struct witness.dataIds.release.projection.objectComposite Clight.noAttr
    rw [names.projection_eq]
    rfl
  · rw [DataRuntimeHeaderClight.isSharedObjectComposite_eq, names.projection_eq]
    exact witness.objectCompositeMember
  · rw [DataRuntimeHeaderClight.exclusiveGetRcFunction_eq]
    exact witness.dataMember _
      (by simp [DataRuntimeHeaderClight.definitions,
        DataRuntimeHeaderClight.exclusiveIdentifiers])

/-! ## Setter boundaries -/

/--
The Clight1 integer and `size_t` setters of a header at the setter identifiers
`ids`: their getter identifiers are those of the inline slice `inlineIds`, the
value parameter and the five functions have their frontend names, and the five
bodies of `definitions` are definitions of the header.
-/
structure SetterBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (ids : ConstructorSetterClight.Identifiers) : Prop where
  projection_eq : ids.projection = inlineIds.projection
  valueParameterIdentifier_eq :
    context.identifier "v" = some ids.valueParameter
  usizeSetIdentifier_eq :
    context.identifier "lean_ctor_set_usize" = some ids.usizeSet
  uint8SetIdentifier_eq :
    context.identifier "lean_ctor_set_uint8" = some ids.uint8Set
  uint16SetIdentifier_eq :
    context.identifier "lean_ctor_set_uint16" = some ids.uint16Set
  uint32SetIdentifier_eq :
    context.identifier "lean_ctor_set_uint32" = some ids.uint32Set
  uint64SetIdentifier_eq :
    context.identifier "lean_ctor_set_uint64" = some ids.uint64Set
  definitionsMember :
    ∀ definition ∈ definitions ids, definition ∈ header.definitions

namespace SetterBoundaryCertificate

variable {context : ToClight.Context} {header : Program.HeaderBoundary}
  {inlineIds : InlineHeaderClight.Identifiers}
  {ids : ConstructorSetterClight.Identifiers}

/-- The integer setter of `type` has the frontend name `type.update`. -/
theorem scalarSetIdentifier_eq
    (certificate : SetterBoundaryCertificate context header inlineIds ids)
    {type : Correspondence.ScalarFieldType} {identifier : Clight.Ident}
    (resolved : scalarSetIdentifier? ids type = some identifier) :
    context.identifier type.update = some identifier := by
  cases type <;> cases resolved
  · exact certificate.uint8SetIdentifier_eq
  · exact certificate.uint16SetIdentifier_eq
  · exact certificate.uint32SetIdentifier_eq
  · exact certificate.uint64SetIdentifier_eq

/-- The integer setter of `type` is the internal Clight1 `lean_ctor_set_<T>`. -/
theorem scalarSetMember
    (certificate : SetterBoundaryCertificate context header inlineIds ids)
    {type : Correspondence.ScalarFieldType} {identifier : Clight.Ident}
    (resolved : scalarSetIdentifier? ids type = some identifier) :
    (identifier,
      .function (.internal (Clight1Header.scalarSetFunction ids
        (ScalarSetHeaderClight.clightValueType type)))) ∈
      header.definitions := by
  cases type <;> cases resolved <;>
    exact certificate.definitionsMember _ (by simp [definitions])

/-- `lean_ctor_set_usize` is the internal Clight1 `lean_ctor_set_usize`. -/
theorem usizeSetMember
    (certificate : SetterBoundaryCertificate context header inlineIds ids) :
    (ids.usizeSet,
      .function (.internal (Clight1Header.usizeSetFunction ids))) ∈
      header.definitions :=
  certificate.definitionsMember _ (by simp [definitions])

end SetterBoundaryCertificate

/--
Successful construction retains the five Clight1 setters at the identifiers
resolved from the inline slice's getter identifiers.
-/
theorem setterBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (inlineIds : InlineHeaderClight.Identifiers)
    (ids : ConstructorSetterClight.Identifiers)
    (inlineIdentifiers_eq :
      InlineHeaderClight.identifiers context = .ok inlineIds)
    (identifiers_eq : identifiers context inlineIds.projection = .ok ids)
    (built :
      build context importedInitializationFunctions = .ok header) :
    SetterBoundaryCertificate context header inlineIds ids := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty
      context importedInitializationFunctions header built
  obtain rfl : witness.inlineIds = inlineIds :=
    Except.ok.inj
      (witness.inlineIdentifiers_eq.symm.trans inlineIdentifiers_eq)
  have setterIds_eq : witness.setterIds = ids :=
    Except.ok.inj (witness.setterIdentifiers_eq.symm.trans identifiers_eq)
  have member := witness.setterMember
  rw [setterIds_eq] at member
  lowering_cases identifiers_eq [identifiers]
    with valueParameter usizeSet uint8Set uint16Set uint32Set uint64Set
  subst identifiers_eq
  exact {
    projection_eq := rfl
    valueParameterIdentifier_eq :=
      DataRuntimeHeaderClight.identifier_eq_of_resolveIdentifier hvalueParameter
    usizeSetIdentifier_eq :=
      DataRuntimeHeaderClight.identifier_eq_of_resolveIdentifier husizeSet
    uint8SetIdentifier_eq :=
      DataRuntimeHeaderClight.identifier_eq_of_resolveIdentifier huint8Set
    uint16SetIdentifier_eq :=
      DataRuntimeHeaderClight.identifier_eq_of_resolveIdentifier huint16Set
    uint32SetIdentifier_eq :=
      DataRuntimeHeaderClight.identifier_eq_of_resolveIdentifier huint32Set
    uint64SetIdentifier_eq :=
      DataRuntimeHeaderClight.identifier_eq_of_resolveIdentifier huint64Set
    definitionsMember := member }

/-! ## The LP64 header -/

data_header_lp64

end LeanCodegen.EmitC.GeneratedMain.DataSetterRuntimeHeaderClight
