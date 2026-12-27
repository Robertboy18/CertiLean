/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Main

/-!
# Box and literal boundaries of the replacement runtime header

`InlineRuntimeHeaderClight.build` extends the source-stage header of
`Clight1.RuntimeHeader.build` with the Clight1 generated-main inline slice
(`lean_is_scalar`, `lean_unbox`, `lean_ptr_tag`, `lean_obj_tag`, ...) and drops
the external declarations of the names that slice defines. This module shows
that it still supplies the two source-stage boundaries consumed by the
straight-line `let` edges:

* `boxCertificate_of_build`: the `lean_box` boundary
  `Clight1.BoxHeader.HeaderBoundaryCertificate`;
* `literalCertificate_of_build`: the natural- and string-literal boundary
  `Clight1.LiteralRuntimeHeader.BoundaryCertificate`, whose external
  declarations `lean_cstr_to_nat`, `lean_mk_string_unchecked` and
  `lean_big_usize_to_nat` are not among the names the inline slice defines.

Both come from `buildWitness_nonempty`, the data of one successful build, a
`SourceStageWitness`: the source-stage data that the builds of `DataRuntimeHeaderClight` and
`DataSetterRuntimeHeaderClight` also give, with its initialization, `lean_box`, external and
literal boundaries (`SourceStageWitness.initializationBoundaryCertificate`, `.boxCertificate`,
`.externalBoundaryCertificate`, `.literalCertificate`, the last for every list of external
declarations that contains the three literal externals).
-/

@[expose] public section

namespace CertiLean.EmitC.Clight1.LiteralRuntimeHeader.BoundaryCertificate

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
A header has the source-stage literal boundary once the runtime and literal identifiers resolve,
it defines `lean_box`, `lean_usize_to_nat` and `lean_unsigned_to_nat` with their Clight1 bodies,
and it declares `lean_cstr_to_nat`, `lean_mk_string_unchecked` and `lean_big_usize_to_nat`.
-/
theorem nonempty_of_members
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {literalIds : LiteralInlineClight.Identifiers}
    (initializationIdentifiers_eq :
      RuntimeHeaderClight.identifiers context = .ok initializationIds)
    (literalIdentifiers_eq :
      LiteralInlineClight.identifiers context = .ok literalIds)
    (boxMember :
      (initializationIds.box,
        .function (.internal
          (Clight1.InitializationHeader.boxFunction
            context initializationIds))) ∈ header.definitions)
    (usizeToNatMember :
      (literalIds.usizeToNat,
        .function (.internal
          (Clight1.LiteralHeader.usizeToNatFunction
            context initializationIds literalIds))) ∈ header.definitions)
    (unsignedToNatMember :
      (literalIds.unsignedToNat,
        .function (.internal
          (Clight1.LiteralHeader.unsignedToNatFunction context literalIds))) ∈
        header.definitions)
    (cstrToNat :
      Nonempty (LiteralHeaderClight.CstrToNatBoundaryCertificate context header))
    (mkStringUnchecked :
      Nonempty (LiteralHeaderClight.MkStringUncheckedBoundaryCertificate context header))
    (bigUSizeToNat :
      Nonempty (LiteralHeaderClight.BigUSizeToNatBoundaryCertificate context header)) :
    Nonempty (BoundaryCertificate context header) := by
  obtain ⟨cstrToNat⟩ := cstrToNat
  obtain ⟨mkStringUnchecked⟩ := mkStringUnchecked
  obtain ⟨bigUSizeToNat⟩ := bigUSizeToNat
  exact ⟨{
    inline := {
      initializationIds
      literalIds
      initializationIdentifiers :=
        Clight1.RuntimeHeader.initializationIdentifierCertificate_of_identifiers
          context initializationIds initializationIdentifiers_eq
      literalIdentifiers :=
        LiteralInlineClight.identifierCertificate_of_identifiers
          context literalIds literalIdentifiers_eq
      boxMember
      usizeToNatMember
      unsignedToNatMember }
    external := {
      cstrToNat
      mkStringUnchecked
      bigUSizeToNat } }⟩

end CertiLean.EmitC.Clight1.LiteralRuntimeHeader.BoundaryCertificate

namespace CertiLean.EmitC.GeneratedMain

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The source-stage data of a successful header build whose external declarations are the lowered
`specifications`: the resolved identifiers, the lowered external definitions, and the membership
of each source-stage definition in the header. The builds of `InlineRuntimeHeaderClight`,
`DataRuntimeHeaderClight` and `DataSetterRuntimeHeaderClight` each give one.
-/
structure SourceStageWitness
    (context : ToClight.Context)
    (specifications : List RuntimeHeaderClight.ExternalSpec)
    (header : Program.HeaderBoundary) : Type where
  initializationIds : InitializationHeaderClight.Identifiers
  literalIds : LiteralInlineClight.Identifiers
  externalDefinitions : List (Clight.Ident × Clight.GlobDef)
  initializationIdentifiers_eq :
    RuntimeHeaderClight.identifiers context = .ok initializationIds
  literalIdentifiers_eq :
    LiteralInlineClight.identifiers context = .ok literalIds
  externalDefinitions_eq :
    specifications.mapM (RuntimeHeaderClight.lowerExternal context) = .ok externalDefinitions
  boxMember :
    (initializationIds.box,
      .function (.internal
        (Clight1.InitializationHeader.boxFunction
          context initializationIds))) ∈ header.definitions
  mkOkMember :
    (initializationIds.mkOk,
      .function (.internal
        (Clight1.InitializationHeader.mkOkFunction
          context initializationIds))) ∈ header.definitions
  usizeToNatMember :
    (literalIds.usizeToNat,
      .function (.internal
        (Clight1.LiteralHeader.usizeToNatFunction
          context initializationIds literalIds))) ∈ header.definitions
  unsignedToNatMember :
    (literalIds.unsignedToNat,
      .function (.internal
        (Clight1.LiteralHeader.unsignedToNatFunction context literalIds))) ∈
      header.definitions
  allocCtorMember :
    (initializationIds.allocCtor,
      .function (InitializationHeaderClight.allocCtorFundef context)) ∈
      header.definitions
  ctorSetMember :
    (initializationIds.ctorSet,
      .function (InitializationHeaderClight.ctorSetFundef context)) ∈
      header.definitions
  externalMember :
    ∀ definition ∈ externalDefinitions,
      definition ∈ header.definitions

namespace SourceStageWitness

variable {context : ToClight.Context}
  {specifications : List RuntimeHeaderClight.ExternalSpec}
  {header : Program.HeaderBoundary}

/--
The header retains the source-stage initialization slice: `lean_box`, `lean_io_result_mk_ok`,
`lean_alloc_ctor` and `lean_ctor_set` under the witness's identifiers.
-/
theorem initializationBoundaryCertificate
    (witness : SourceStageWitness context specifications header) :
    Clight1.RuntimeHeader.InitializationBoundaryCertificate context header
      witness.initializationIds := {
  toInitializationIdentifierCertificate :=
    Clight1.RuntimeHeader.initializationIdentifierCertificate_of_identifiers
      context witness.initializationIds witness.initializationIdentifiers_eq
  boxMember := witness.boxMember
  mkOkMember := witness.mkOkMember
  allocCtorMember := witness.allocCtorMember
  ctorSetMember := witness.ctorSetMember }

/-- The header has the source-stage `lean_box` boundary. -/
theorem boxCertificate
    (witness : SourceStageWitness context specifications header) :
    Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate context header) :=
  ⟨{ runtime := {
      ids := witness.initializationIds
      initialization := witness.initializationBoundaryCertificate } }⟩

/-- The header declares every member of `specifications`. -/
theorem externalBoundaryCertificate
    (witness : SourceStageWitness context specifications header)
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member : specification ∈ specifications) :
    Nonempty
      (RuntimeHeaderClight.ExternalBoundaryCertificate
        context header specification) := by
  obtain ⟨identifier, identifier_eq, definitionMember⟩ :=
    RuntimeHeaderClight.lowerExternal_mem_of_mapM
      context member witness.externalDefinitions_eq
  exact ⟨{
    identifier
    identifier_eq
    member := witness.externalMember _ definitionMember }⟩

/--
The header has the source-stage literal boundary once `specifications` contain
`lean_cstr_to_nat`, `lean_mk_string_unchecked` and `lean_big_usize_to_nat`.
-/
theorem literalCertificate
    (witness : SourceStageWitness context specifications header)
    (cstrToNat : LiteralHeaderClight.cstrToNatSpec context ∈ specifications)
    (mkStringUnchecked : LiteralHeaderClight.mkStringUncheckedSpec context ∈ specifications)
    (bigUSizeToNat : LiteralHeaderClight.bigUSizeToNatSpec context ∈ specifications) :
    Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate context header) :=
  Clight1.LiteralRuntimeHeader.BoundaryCertificate.nonempty_of_members
    witness.initializationIdentifiers_eq witness.literalIdentifiers_eq witness.boxMember
    witness.usizeToNatMember witness.unsignedToNatMember
    (witness.externalBoundaryCertificate cstrToNat)
    (witness.externalBoundaryCertificate mkStringUnchecked)
    (witness.externalBoundaryCertificate bigUSizeToNat)

end SourceStageWitness

end CertiLean.EmitC.GeneratedMain

namespace CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- Extract the build witness from a successful build. -/
theorem buildWitness_nonempty
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (SourceStageWitness context
        (RuntimeHeaderClight.withInitializers (externalSpecs context) context
          importedInitializationFunctions) header) := by
  lowering_cases built [build]
    with onceCellIds initializationIds literalIds inlineIds
      externalDefinitions
  subst built
  exact ⟨{
    initializationIds
    literalIds
    externalDefinitions
    initializationIdentifiers_eq := hinitializationIds
    literalIdentifiers_eq := hliteralIds
    externalDefinitions_eq := hexternalDefinitions
    boxMember := by simp [Clight1Header.boxFunction]
    mkOkMember := by simp [Clight1Header.mkOkFunction]
    usizeToNatMember := by simp [Clight1Header.usizeToNatFunction]
    unsignedToNatMember := by simp [Clight1Header.unsignedToNatFunction]
    allocCtorMember := by simp
    ctorSetMember := by simp
    externalMember := by
      intro definition member
      simp [member] }⟩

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
  (buildWitness_nonempty context importedInitializationFunctions header built).elim
    fun witness => ⟨_, witness.initializationBoundaryCertificate⟩

/-- Successful construction exposes the source-stage `lean_box`. -/
theorem boxCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate context header) :=
  (buildWitness_nonempty context importedInitializationFunctions header built).elim
    fun witness => witness.boxCertificate

/--
Successful construction declares every runtime external whose name the inline
slice does not define.
-/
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
  (buildWitness_nonempty context importedInitializationFunctions header built).elim
    fun witness => witness.externalBoundaryCertificate (List.mem_append_left _ specificationMember)

/-- Successful construction exposes the complete source-stage literal slice. -/
theorem literalCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (Clight1.LiteralRuntimeHeader.BoundaryCertificate context header) :=
  (buildWitness_nonempty context importedInitializationFunctions header built).elim
    fun witness => witness.literalCertificate (by mem_by_index) (by mem_by_index) (by mem_by_index)

end CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight
