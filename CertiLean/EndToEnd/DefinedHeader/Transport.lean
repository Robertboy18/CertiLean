/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.DefinedHeader
import CertiLean.Tactic.Body.Profile

/-!
# Header certificates transported to the header without the declarations a unit defines

`Program.HeaderBoundary.withoutDefined header lowered` drops the external declarations of
`header` that the lowered definitions `lowered` define (`Program.definesDeclaration`). It keeps
every other definition, internal functions included (`Program.HeaderBoundary.mem_withoutDefined`).
So every header certificate whose external members the unit does not define also holds against
the filtered header. This module states that transport for the certificate types that a body
profile supplies (`BodyProfile.withLP64Header`), and gives a kernel check that discharges its
premises for a concrete unit.

* `Program.HeaderBoundary.Keeps header context lowered name`: `lowered` defines no definition of
  `header` at the identifier that `context` gives `name`.
* `Program.HeaderBoundary.mem_withoutDefined_internal` and `mem_withoutDefined_of_keeps`: the two
  facts that every transport uses. An internal function of `header` stays in the filtered header;
  a definition of `header` at the identifier of a kept name stays too.
* `Program.HeaderBoundary.definesOnly header context lowered names` (a `Bool`): every definition
  of `header` that `lowered` defines is at the identifier of one of `names`.
  `definesOnly_sound` states this, and `keeps_of_definesOnly` gives `Keeps` for every name outside
  `names` when the source identifiers of `context` are injective.
* The transports, each from `header` to `header.withoutDefined lowered`, named `withoutDefined`:
  - `RuntimeHeaderClight.ExternalBoundaryCertificate`, with `Keeps` for the specification's
    name. Through it: the literal externals `lean_cstr_to_nat`, `lean_mk_string_unchecked` and
    `lean_big_usize_to_nat`, the closure pair `lean_alloc_closure` and `lean_closure_set`,
    `lean_internal_panic_unreachable`, the specialized boxing helpers and the scalar setters;
  - the initialization slice (`Clight1.RuntimeHeader.InitializationBoundaryCertificate`), with
    `Keeps` for `lean_alloc_ctor` and `lean_ctor_set`; `lean_box` and `lean_io_result_mk_ok` are
    internal and need no premise. Through it: the Clight1 box certificates
    (`Clight1.RuntimeHeader.BoxBoundaryCertificate`, `Clight1.BoxHeader.HeaderBoundaryCertificate`)
    and the object-set certificate `Clight1.ObjectSet.HeaderBoundaryCertificate`;
  - the inline literal slice (`Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate`), with no
    premise (all three members are internal), and the full literal certificate
    `Clight1.LiteralRuntimeHeader.BoundaryCertificate`;
  - the scalar boxing certificate of every boxing type
    (`Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate`);
  - the ownership certificate (`OwnershipHeaderClight.HeaderBoundaryCertificate`), with `Keeps`
    for `lean_inc`, `lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n`;
  - the closure certificate (`PartialApplicationHeaderClight.HeaderBoundaryCertificate`);
  - the scalar setters whose header declares every setter external
    (`Concrete.Runtime.ScalarSetters.externalWithoutDefined`). The `internal` case of
    `ScalarSetters`, whose setters are Clight1 bodies of the header, has no transport here.
* `Concrete.Runtime.BodyProfile.withoutDefined profile only fresh`: a body profile moved to the
  filtered header, every header certificate through its transport, with `Keeps` from
  `keeps_of_definesOnly` for the names `BodyProfile.headerNames` outside `names`; the `internal`
  case of the scalar setters gives no setters.
* Concrete instance (`EndToEnd`): `lp64OfBitVecLowered`, the ofBitVec unit
  `OfNatClight.ofBitVecUnit` of the LP64 context, evaluated by the kernel;
  `lp64OfBitVecLowered_definesOnly` (by the kernel): against the LP64 header it defines no header
  definition except at the identifier of `lean_dec`; `dispatcher_withoutDefined`: the dispatcher
  profile `BodyProfile.dispatcher program globals`, moved to
  `lp64Header.withoutDefined lp64OfBitVecLowered`, keeps every header fact, for every program and
  table of global arities.

These results hold for every context, header, profile and lowered definitions, except the
concrete instance, about the LP64 header and context and the ofBitVec unit. No closing route
uses them yet, so no certify verdict or corpus row moves. The external-call boundary is
unchanged: a transported certificate names the same external declarations as the original.

Scope: the OfBitVec development models lean.h:2156's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case.
-/

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318

/--
`header.Keeps context lowered name`: the lowered definitions `lowered` define no definition of
`header` at the identifier that `context` gives `name` (`definesDeclaration` is `false` for each).
-/
def HeaderBoundary.Keeps (header : HeaderBoundary) (context : ToClight.Context)
    (lowered : List (Clight.Ident × Clight.GlobDef)) (name : String) : Prop :=
  ∀ identifier, context.identifier name = some identifier →
    ∀ definition, (identifier, definition) ∈ header.definitions →
      definesDeclaration lowered (identifier, definition) = false

/-- Every internal function of `header` is a definition of `header.withoutDefined lowered`. -/
theorem HeaderBoundary.mem_withoutDefined_internal {header : HeaderBoundary}
    {lowered : List (Clight.Ident × Clight.GlobDef)} {identifier : Clight.Ident}
    {function : Clight.Function}
    (member : (identifier, .function (.internal function)) ∈ header.definitions) :
    (identifier, .function (.internal function)) ∈ (header.withoutDefined lowered).definitions :=
  mem_withoutDefined member rfl

/--
Every definition of `header` at the identifier of a name that `header` keeps against `lowered`
(`resolved`, `kept`) is a definition of `header.withoutDefined lowered`.
-/
theorem HeaderBoundary.mem_withoutDefined_of_keeps {header : HeaderBoundary}
    {context : ToClight.Context} {lowered : List (Clight.Ident × Clight.GlobDef)}
    {name : String} {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (kept : header.Keeps context lowered name)
    (resolved : context.identifier name = some identifier)
    (member : (identifier, definition) ∈ header.definitions) :
    (identifier, definition) ∈ (header.withoutDefined lowered).definitions :=
  mem_withoutDefined member (kept identifier resolved definition member)

/--
Whether every definition of `header` that the lowered definitions `lowered` define
(`definesDeclaration`) is at the identifier that `context` gives one of `names`.
-/
def HeaderBoundary.definesOnly (header : HeaderBoundary) (context : ToClight.Context)
    (lowered : List (Clight.Ident × Clight.GlobDef)) (names : List String) : Bool :=
  header.definitions.all fun entry =>
    !definesDeclaration lowered entry ||
      names.any fun name => decide (context.identifier name = some entry.1)

/--
If `header.definesOnly context lowered names`, then every definition of `header` that `lowered`
defines is at the identifier that `context` gives some name of `names`.
-/
theorem HeaderBoundary.definesOnly_sound {header : HeaderBoundary}
    {context : ToClight.Context} {lowered : List (Clight.Ident × Clight.GlobDef)}
    {names : List String} (only : header.definesOnly context lowered names = true)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ header.definitions)
    (defines : definesDeclaration lowered entry = true) :
    ∃ name ∈ names, context.identifier name = some entry.1 := by
  have checked := List.all_eq_true.mp only entry member
  simp only [defines, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq]
    at checked
  exact checked

/--
If `header.definesOnly context lowered names` and the source identifiers of `context` are
injective, then `header` keeps against `lowered` every name outside `names`.
-/
theorem HeaderBoundary.keeps_of_definesOnly {header : HeaderBoundary}
    {context : ToClight.Context} {lowered : List (Clight.Ident × Clight.GlobDef)}
    {names : List String} (injective : context.SourceIdentifiersInjective)
    (only : header.definesOnly context lowered names = true) {name : String}
    (fresh : name ∉ names) : header.Keeps context lowered name := by
  intro identifier resolved definition member
  cases defines : definesDeclaration lowered (identifier, definition) with
  | false => rfl
  | true =>
      obtain ⟨other, otherMember, otherResolved⟩ := definesOnly_sound only member defines
      have same : other = name := injective otherResolved resolved
      subst same
      exact absurd otherMember fresh

end CertiLean.EmitC.Program

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

variable {context : ToClight.Context} {header : Program.HeaderBoundary}
  {lowered : List (Clight.Ident × Clight.GlobDef)}

/--
An external-declaration certificate against `header` whose name `header` keeps against `lowered`
holds against `header.withoutDefined lowered`, with the same identifier.
-/
def RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined
    {specification : RuntimeHeaderClight.ExternalSpec}
    (certificate : RuntimeHeaderClight.ExternalBoundaryCertificate context header specification)
    (kept : header.Keeps context lowered specification.name) :
    RuntimeHeaderClight.ExternalBoundaryCertificate context (header.withoutDefined lowered)
      specification where
  identifier := certificate.identifier
  identifier_eq := certificate.identifier_eq
  member := Program.HeaderBoundary.mem_withoutDefined_of_keeps kept certificate.identifier_eq
    certificate.member

/--
The Clight1 initialization slice of `header` (`lean_box`, `lean_io_result_mk_ok`,
`lean_alloc_ctor`, `lean_ctor_set`) holds against `header.withoutDefined lowered` when `header`
keeps `lean_alloc_ctor` and `lean_ctor_set`; the two internal functions always stay.
-/
theorem Clight1.RuntimeHeader.InitializationBoundaryCertificate.withoutDefined
    {ids : InitializationHeaderClight.Identifiers}
    (certificate : Clight1.RuntimeHeader.InitializationBoundaryCertificate context header ids)
    (allocCtor : header.Keeps context lowered "lean_alloc_ctor")
    (ctorSet : header.Keeps context lowered "lean_ctor_set") :
    Clight1.RuntimeHeader.InitializationBoundaryCertificate context
      (header.withoutDefined lowered) ids where
  toInitializationIdentifierCertificate := certificate.toInitializationIdentifierCertificate
  boxMember := Program.HeaderBoundary.mem_withoutDefined_internal certificate.boxMember
  mkOkMember := Program.HeaderBoundary.mem_withoutDefined_internal certificate.mkOkMember
  allocCtorMember := Program.HeaderBoundary.mem_withoutDefined_of_keeps allocCtor
    certificate.allocCtorIdentifier_eq certificate.allocCtorMember
  ctorSetMember := Program.HeaderBoundary.mem_withoutDefined_of_keeps ctorSet
    certificate.ctorSetIdentifier_eq certificate.ctorSetMember

/-- The Clight1 box view of `header`, transported as its initialization slice. -/
def Clight1.RuntimeHeader.BoxBoundaryCertificate.withoutDefined
    (certificate : Clight1.RuntimeHeader.BoxBoundaryCertificate context header)
    (allocCtor : header.Keeps context lowered "lean_alloc_ctor")
    (ctorSet : header.Keeps context lowered "lean_ctor_set") :
    Clight1.RuntimeHeader.BoxBoundaryCertificate context (header.withoutDefined lowered) where
  ids := certificate.ids
  initialization := certificate.initialization.withoutDefined allocCtor ctorSet

/-- The Clight1 `lean_box` certificate of `header`, transported as its initialization slice. -/
def Clight1.BoxHeader.HeaderBoundaryCertificate.withoutDefined
    (certificate : Clight1.BoxHeader.HeaderBoundaryCertificate context header)
    (allocCtor : header.Keeps context lowered "lean_alloc_ctor")
    (ctorSet : header.Keeps context lowered "lean_ctor_set") :
    Clight1.BoxHeader.HeaderBoundaryCertificate context (header.withoutDefined lowered) where
  runtime := certificate.runtime.withoutDefined allocCtor ctorSet

/-- The Clight1 object-set certificate of `header`, transported as its initialization slice. -/
def Clight1.ObjectSet.HeaderBoundaryCertificate.withoutDefined
    (certificate : Clight1.ObjectSet.HeaderBoundaryCertificate context header)
    (allocCtor : header.Keeps context lowered "lean_alloc_ctor")
    (ctorSet : header.Keeps context lowered "lean_ctor_set") :
    Clight1.ObjectSet.HeaderBoundaryCertificate context (header.withoutDefined lowered) where
  ids := certificate.ids
  initialization := certificate.initialization.withoutDefined allocCtor ctorSet

/--
The Clight1 inline literal slice of `header` (`lean_box`, `lean_usize_to_nat`,
`lean_unsigned_to_nat`, all internal functions) holds against `header.withoutDefined lowered`
for every `lowered`.
-/
def Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate.withoutDefined
    (certificate : Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate context header) :
    Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate context
      (header.withoutDefined lowered) where
  initializationIds := certificate.initializationIds
  literalIds := certificate.literalIds
  initializationIdentifiers := certificate.initializationIdentifiers
  literalIdentifiers := certificate.literalIdentifiers
  boxMember := Program.HeaderBoundary.mem_withoutDefined_internal certificate.boxMember
  usizeToNatMember :=
    Program.HeaderBoundary.mem_withoutDefined_internal certificate.usizeToNatMember
  unsignedToNatMember :=
    Program.HeaderBoundary.mem_withoutDefined_internal certificate.unsignedToNatMember

/-- The three literal externals of `header`, transported when `header` keeps their names. -/
def LiteralHeaderClight.ExternalBoundaryCertificate.withoutDefined
    (certificate : LiteralHeaderClight.ExternalBoundaryCertificate context header)
    (cstrToNat :
      header.Keeps context lowered (LiteralHeaderClight.cstrToNatSpec context).name)
    (mkStringUnchecked :
      header.Keeps context lowered (LiteralHeaderClight.mkStringUncheckedSpec context).name)
    (bigUSizeToNat :
      header.Keeps context lowered (LiteralHeaderClight.bigUSizeToNatSpec context).name) :
    LiteralHeaderClight.ExternalBoundaryCertificate context (header.withoutDefined lowered) where
  cstrToNat :=
    RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate.cstrToNat cstrToNat
  mkStringUnchecked :=
    RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate.mkStringUnchecked
      mkStringUnchecked
  bigUSizeToNat :=
    RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate.bigUSizeToNat
      bigUSizeToNat

/-- The Clight1 literal certificate of `header`: the inline slice and the three externals. -/
def Clight1.LiteralRuntimeHeader.BoundaryCertificate.withoutDefined
    (certificate : Clight1.LiteralRuntimeHeader.BoundaryCertificate context header)
    (cstrToNat :
      header.Keeps context lowered (LiteralHeaderClight.cstrToNatSpec context).name)
    (mkStringUnchecked :
      header.Keeps context lowered (LiteralHeaderClight.mkStringUncheckedSpec context).name)
    (bigUSizeToNat :
      header.Keeps context lowered (LiteralHeaderClight.bigUSizeToNatSpec context).name) :
    Clight1.LiteralRuntimeHeader.BoundaryCertificate context (header.withoutDefined lowered) where
  inline := certificate.inline.withoutDefined
  external := certificate.external.withoutDefined cstrToNat mkStringUnchecked bigUSizeToNat

/--
The Clight1 scalar boxing certificate of `header` for the boxing type `type`: for `UInt8` and
`UInt16` the Clight1 `lean_box` certificate, transported when `header` keeps `lean_alloc_ctor`
and `lean_ctor_set`; for the other types the external declaration of the specialized helper,
transported when `header` keeps its name (`box`).
-/
def Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate.withoutDefined
    (allocCtor : header.Keeps context lowered "lean_alloc_ctor")
    (ctorSet : header.Keeps context lowered "lean_ctor_set")
    (box : ∀ type,
      header.Keeps context lowered (ScalarBoxingHeaderClight.boxSpec context type).name) :
    (type : Correspondence.ScalarBoxingType) →
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate context header type →
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate context
        (header.withoutDefined lowered) type
  | .uint8, certificate =>
      Clight1.BoxHeader.HeaderBoundaryCertificate.withoutDefined certificate allocCtor ctorSet
  | .uint16, certificate =>
      Clight1.BoxHeader.HeaderBoundaryCertificate.withoutDefined certificate allocCtor ctorSet
  | .uint32, certificate =>
      RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate (box .uint32)
  | .uint64, certificate =>
      RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate (box .uint64)
  | .usize, certificate =>
      RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate (box .usize)
  | .float, certificate =>
      RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate (box .float)
  | .float32, certificate =>
      RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate (box .float32)

/--
The ownership certificate of `header` (`lean_inc`, `lean_inc_ref`, `lean_inc_n`,
`lean_inc_ref_n`), transported when `header` keeps the four names.
-/
def OwnershipHeaderClight.HeaderBoundaryCertificate.withoutDefined
    (certificate : OwnershipHeaderClight.HeaderBoundaryCertificate context header)
    (inc : header.Keeps context lowered "lean_inc")
    (incRef : header.Keeps context lowered "lean_inc_ref")
    (incN : header.Keeps context lowered "lean_inc_n")
    (incRefN : header.Keeps context lowered "lean_inc_ref_n") :
    OwnershipHeaderClight.HeaderBoundaryCertificate context (header.withoutDefined lowered) where
  incIdentifier := certificate.incIdentifier
  incRefIdentifier := certificate.incRefIdentifier
  incNIdentifier := certificate.incNIdentifier
  incRefNIdentifier := certificate.incRefNIdentifier
  incIdentifier_eq := certificate.incIdentifier_eq
  incRefIdentifier_eq := certificate.incRefIdentifier_eq
  incNIdentifier_eq := certificate.incNIdentifier_eq
  incRefNIdentifier_eq := certificate.incRefNIdentifier_eq
  incMember := Program.HeaderBoundary.mem_withoutDefined_of_keeps inc
    certificate.incIdentifier_eq certificate.incMember
  incRefMember := Program.HeaderBoundary.mem_withoutDefined_of_keeps incRef
    certificate.incRefIdentifier_eq certificate.incRefMember
  incNMember := Program.HeaderBoundary.mem_withoutDefined_of_keeps incN
    certificate.incNIdentifier_eq certificate.incNMember
  incRefNMember := Program.HeaderBoundary.mem_withoutDefined_of_keeps incRefN
    certificate.incRefNIdentifier_eq certificate.incRefNMember

/--
The closure certificate of `header` (`lean_alloc_closure`, `lean_closure_set`), transported when
`header` keeps the two names.
-/
def PartialApplicationHeaderClight.HeaderBoundaryCertificate.withoutDefined
    (certificate : PartialApplicationHeaderClight.HeaderBoundaryCertificate context header)
    (allocation :
      header.Keeps context lowered (PartialApplicationHeaderClight.allocationSpec context).name)
    (setter :
      header.Keeps context lowered (PartialApplicationHeaderClight.setterSpec context).name) :
    PartialApplicationHeaderClight.HeaderBoundaryCertificate context
      (header.withoutDefined lowered) where
  allocation :=
    RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate.allocation
      allocation
  setter :=
    RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate.setter setter

end CertiLean.EmitC

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/--
The scalar setters of `program` against `header.withoutDefined lowered`, every setter external:
the external certificates of the scalar setters (`scalar`) and of `lean_ctor_set_usize`
(`usize`) against `header`, transported when `header` keeps their names.
-/
def ScalarSetters.externalWithoutDefined {program : CheckedProgram}
    {header : Program.HeaderBoundary} {lowered : List (Clight.Ident × Clight.GlobDef)}
    (scalar :
      ∀ fieldType : Correspondence.ScalarFieldType,
        ScalarSetHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header fieldType)
    (usize : USizeSetHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header)
    (scalarKept :
      ∀ fieldType : Correspondence.ScalarFieldType,
        header.Keeps LP64ClightContext.context lowered
          (ScalarSetHeaderClight.spec LP64ClightContext.context fieldType).name)
    (usizeKept :
      header.Keeps LP64ClightContext.context lowered
        (USizeSetHeaderClight.spec LP64ClightContext.context).name) :
    ScalarSetters program (header.withoutDefined lowered) :=
  .external
    (fun fieldType =>
      RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined (scalar fieldType)
        (scalarKept fieldType))
    (RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined usize usizeKept)

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean

/--
The names of the external declarations that the header certificates of a body profile name:
`lean_alloc_ctor` and `lean_ctor_set` (the Clight1 initialization slice), the three literal
externals, `lean_internal_panic_unreachable`, `lean_ctor_set_usize`, `lean_ctor_set_tag`, the four
increment declarations, `lean_alloc_closure` and `lean_closure_set`, the specialized boxing helper
of every boxing type and the scalar setter of every field type.
-/
def BodyProfile.headerNames : List String :=
  ["lean_alloc_ctor", "lean_ctor_set",
    (LiteralHeaderClight.cstrToNatSpec LP64ClightContext.context).name,
    (LiteralHeaderClight.mkStringUncheckedSpec LP64ClightContext.context).name,
    (LiteralHeaderClight.bigUSizeToNatSpec LP64ClightContext.context).name,
    (UnreachableHeaderClight.spec LP64ClightContext.context).name,
    (USizeSetHeaderClight.spec LP64ClightContext.context).name,
    (SetTagHeaderClight.spec LP64ClightContext.context).name,
    "lean_inc", "lean_inc_ref", "lean_inc_n", "lean_inc_ref_n",
    (PartialApplicationHeaderClight.allocationSpec LP64ClightContext.context).name,
    (PartialApplicationHeaderClight.setterSpec LP64ClightContext.context).name] ++
  ([.uint8, .uint16, .uint32, .uint64, .usize, .float, .float32] :
      List Correspondence.ScalarBoxingType).map
    (fun type => (ScalarBoxingHeaderClight.boxSpec LP64ClightContext.context type).name) ++
  ([.float, .float32, .uint8, .uint16, .uint32, .uint64] :
      List Correspondence.ScalarFieldType).map
    (fun fieldType => (ScalarSetHeaderClight.spec LP64ClightContext.context fieldType).name)

/--
The profile `profile` against `header.withoutDefined lowered`, for lowered definitions `lowered`
that define no definition of `header` except at the identifiers of `names` (`only`, the kernel
check `Program.HeaderBoundary.definesOnly`), where no name of `names` is a header name of the
profile (`fresh`). Each header certificate of `profile` is transported (`withoutDefined`, with
`Keeps` from `Program.HeaderBoundary.keeps_of_definesOnly` and the injective source identifiers
of the LP64 context); the scalar setters are transported when every setter is external
(`ScalarSetters.externalWithoutDefined`), and the `internal` case of `ScalarSetters` (the setters
are Clight1 bodies of the header) gives no setters, and the exclusivity chain (`exclusive`) and
the release facts of the checked decrement (`release`) and the decrement declarations
(`decrementHeader`) are not transported. Every other fact is
the fact of `profile`.
This holds for every program, runtime, projection identifiers, header, primitives and lowered
definitions.
-/
noncomputable def BodyProfile.withoutDefined {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {header : Program.HeaderBoundary} {primitives : Runtime.Primitives}
    {lowered : List (Clight.Ident × Clight.GlobDef)} {names : List String}
    (profile : BodyProfile program runtime projectionIds header primitives)
    (only : header.definesOnly LP64ClightContext.context lowered names = true)
    (fresh : ∀ name ∈ names, name ∉ BodyProfile.headerNames) :
    BodyProfile program runtime projectionIds (header.withoutDefined lowered) primitives :=
  have keep : ∀ name ∈ BodyProfile.headerNames,
      header.Keeps LP64ClightContext.context lowered name := fun _ used =>
    Program.HeaderBoundary.keeps_of_definesOnly LP64ClightContext.sourceIdentifiersInjective only
      fun member => fresh _ member used
  have allocCtor := keep "lean_alloc_ctor" (by decide)
  have ctorSet := keep "lean_ctor_set" (by decide)
  { profile with
    boxHeader := profile.boxHeader.map fun ⟨certificate⟩ =>
      ⟨certificate.elim fun certificate => ⟨certificate.withoutDefined allocCtor ctorSet⟩⟩
    literalHeader := profile.literalHeader.map fun ⟨certificate⟩ =>
      ⟨certificate.elim fun certificate =>
        ⟨certificate.withoutDefined (keep _ (by decide)) (keep _ (by decide))
          (keep _ (by decide))⟩⟩
    scalarBoxHeader := profile.scalarBoxHeader.map fun ⟨certificate⟩ =>
      ⟨fun type => (certificate type).elim fun certificate =>
        ⟨Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate.withoutDefined allocCtor ctorSet
          (fun type => keep _ (by cases type <;> decide)) type certificate⟩⟩
    setterHeader := profile.setterHeader.map fun ⟨certificate⟩ =>
      ⟨certificate.elim fun certificate => ⟨certificate.withoutDefined allocCtor ctorSet⟩⟩
    unreachableHeader := profile.unreachableHeader.map fun ⟨certificate⟩ =>
      ⟨certificate.elim fun certificate =>
        ⟨RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate
          (keep _ (by decide))⟩⟩
    setTagHeader := profile.setTagHeader.map fun ⟨certificate⟩ =>
      ⟨certificate.elim fun certificate =>
        ⟨RuntimeHeaderClight.ExternalBoundaryCertificate.withoutDefined certificate
          (keep _ (by decide))⟩⟩
    setters :=
      match profile.setters with
      | some (.external scalar usize) =>
          some (ScalarSetters.externalWithoutDefined scalar usize
            (fun fieldType => keep _ (by cases fieldType <;> decide)) (keep _ (by decide)))
      | some (.internal ..) => none
      | none => none
    counts := profile.counts.map fun ⟨layer, certificate⟩ =>
      ⟨layer, certificate.elim fun certificate =>
        ⟨certificate.withoutDefined (keep _ (by decide)) (keep _ (by decide)) (keep _ (by decide))
          (keep _ (by decide))⟩⟩
    closure := profile.closure.map fun ⟨layer, certificate⟩ =>
      ⟨layer, certificate.elim fun certificate =>
        ⟨certificate.withoutDefined (keep _ (by decide)) (keep _ (by decide))⟩⟩
    exclusive := none
    release := none
    decrementHeader := none }

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The lowered definitions of an evaluation whose checks hold define no definition of the header of
`facts` (`Evaluation.Checks.definesDeclaration_eq_false`), so `definesOnly` holds for every
context and every list of names. It holds for every configuration, recording and evaluation.
-/
theorem Evaluation.Checks.definesOnly {cfg : Config} {facts : cfg.Facts} {r : Recording}
    {e : Evaluation} (checks : e.Checks facts r) (context : ToClight.Context)
    (names : List String) :
    facts.header.definesOnly context e.lowered.definitions names = true :=
  List.all_eq_true.mpr fun _ member => by
    rw [checks.definesDeclaration_eq_false member]
    rfl

/-- The definitions of the ofBitVec unit `OfNatClight.ofBitVecUnit` of the LP64 context. -/
kernel_eval lp64OfBitVecLowered : List (Clight.Ident × Clight.GlobDef) :=
  OfNatClight.ofBitVecUnit Config.lp64.context

/--
By the kernel: every definition of the LP64 header that the ofBitVec unit defines is at the
identifier of `lean_dec`.
-/
theorem lp64OfBitVecLowered_definesOnly :
    lp64Header.definesOnly LP64ClightContext.context lp64OfBitVecLowered ["lean_dec"] = true := by
  decide +kernel

/--
The dispatcher profile `BodyProfile.dispatcher program globals` moved to the LP64 header without
the declarations of the ofBitVec unit (`BodyProfile.withoutDefined`, by the kernel check
`lp64OfBitVecLowered_definesOnly`): every header fact of the dispatcher profile is present there
(the Clight1 `lean_box`, the natural-literal helpers, the specialized boxing helpers,
`lean_ctor_set`, `lean_internal_panic_unreachable`, the external scalar setters, the increment
declarations and the closure declarations), for every program and table of global arities.
-/
theorem dispatcher_withoutDefined (program : Concrete.CheckedProgram) (globals : GlobalInfo) :
    let profile := (Concrete.Runtime.BodyProfile.dispatcher program globals).withoutDefined
      lp64OfBitVecLowered_definesOnly (by decide)
    profile.boxHeader.isSome ∧ profile.literalHeader.isSome ∧ profile.scalarBoxHeader.isSome ∧
      profile.setterHeader.isSome ∧ profile.unreachableHeader.isSome ∧
      profile.setters.isSome ∧ profile.counts.isSome ∧ profile.closure.isSome :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CertiLean.EndToEnd
