/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Search
public import CertiLean.EndToEnd.Call.Helpers
public import CertiLean.EndToEnd.HeaderHelpers
public import CertiLean.Simulation.Concrete.Closure.LetRecursive
public import CertiLean.Simulation.Dispatcher

/-!
# The concrete profiles of the body validator

The profiles of the body validator (`BodyProfile`) built from the concrete model, for every
checked program and every table of global arities:

* `BodyProfile.withLP64Header profile`: `profile` with the header certificates of the Clight1
  slice of Lean 4.37's `lean.h` linked under the LP64 configuration (`Config.lp64Facts.header`)
  and the routes of its scalar setters, for every program, runtime and primitives; a body gives
  the runtime and primitive facts it has.
* `BodyProfile.dispatcher program globals`: the Clight1 slice of Lean 4.37's `lean.h` linked under
  the LP64 configuration (`Config.lp64Facts.header`), the runtime of the closed theorems
  (`EndToEnd.dispatcher program`, at its projection identifiers `EndToEnd.dispatcherIds`) and the
  primitives of the top half with the partial applications at the arities `globals`
  (`Source.Model.prims.withPartialApply globals`). Every fact but the three of the generated-main
  projection helpers is present, the decrement steps included
  (`prims_withPartialApply_decrementRefinement`, which `BodyModule.checkAt` asks of a persistent
  `dec`), and so are the counts: the reference-count layer of the runtime and the increment
  declarations of the header (`EndToEnd.lp64OwnershipHeader`), which `BodyModule.checkAt` at
  `counted = true` asks of a nonpersistent increment.
* `BodyProfile.generatedRuntime program base globals`: the same facts in the generated runtime
  `GeneratedRuntime base program EndToEnd.dispatcherIds` over any base `base`, of which the
  dispatcher is the instance at the empty interface (the route of `certify` to total correctness in every
  generated runtime, `Tactic.Certify.calleeTotalTheorem?`).
* `BodyProfile.header complete imports headerBuilt globals`: the replacement runtime header
  built by `InlineRuntimeHeaderClight.build` (`headerBuilt`), the checked program
  `certified.lp64_headerCheckedProgram imports headerBuilt` with the data runtime layers at the
  generated-main projection identifiers, and the same primitives. It is cumulative: it has every
  fact of `BodyProfile.dispatcher` (the header certificates of the specialized boxing helpers by
  `InlineRuntimeHeaderClight.scalarBoxCertificate_of_build`, the external routes of the scalar
  setters by `ScalarSetters.ofInlineBuild`) and the facts of the generated-main projection helpers,
  so a body with `box` and `oproj` validates under it. It has the decrement steps of
  `BodyProfile.dispatcher` and its counts: the reference-count layer of the runtime and the
  increment declarations, which the replacement header declares as externals
  (`EndToEnd.inlineOwnershipHeader`).
* `BoxConstructorReady certified program callee code`: the body `code` is certified
  (`CalleeBodyReady`) for the callee `callee runtime` at every runtime interface that includes the
  specialized-boxing and constructor layers and every primitive set whose box steps are concrete
  box steps and whose byte order is little-endian; `box_constructor_ready` proves it by
  `body_ready` on `BodyProfile.withLP64Header` with these four facts (the bodies of
  `EndToEnd.CallChain.leafReady` and `EndToEnd.WrapOf.wrapReady`).

`BodyProfile.dispatcher` stays for the route of `certilean`, whose refinement
(`EndToEnd.CallRefines`) is stated over the runtime `EndToEnd.dispatcher program` at the
projection identifiers `EndToEnd.dispatcherIds`, which the generated-main projection facts do not
hold for.

Both profiles have the extern steps (`externCalls`): the call step of `Source.Model.prims` is the
relation of the modeled externs, `Source.Model.Prim`. `CallTarget.checkExtern` accepts a call
of an extern only when `CallResultType.externType?` gives its result type (`UInt8.decEq` and the
header rows, `Source.rowOf?`, the comparisons of the contract registry,
`CallResultType.contractNames`, and the externs with a `Nat` or `Int` object result,
`CallResultType.natObjectNames`), and the refinement of the call needs a run of the
Clight function the call names (`CallsRefine` for the call step of the primitives;
`Header.callsRefine_prim` gives it for the header rows).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC

/-- The literal steps of the top-half primitives, with any partial applications, are the concrete
literal relation at the limits of the 64-bit runtime. -/
theorem prims_withPartialApply_literalRefinement (globals : GlobalInfo) :
    Runtime.LiteralRefinement (Source.Model.prims.withPartialApply globals)
      RuntimeLimits.lean64 :=
  fun _ _ _ _ evaluation => evaluation

/-- The box and unbox steps of the top-half primitives, with any partial applications, are the
concrete box and unbox relations. -/
theorem prims_withPartialApply_boxingRefinement (globals : GlobalInfo) :
    Runtime.BoxingRefinement (Source.Model.prims.withPartialApply globals) where
  box _ _ _ _ _ evaluation := evaluation
  unbox _ _ _ _ _ evaluation := evaluation

/--
The header certificate of the boxing helper of every scalar type in a header built by
`InlineRuntimeHeaderClight.build`: the source-stage `lean_box` for `UInt8` and `UInt16`, and the
external declaration of the box function of the type for the other types, which the inline slice
does not define (`InlineRuntimeHeaderClight.isTransparentName`).
-/
theorem _root_.CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build
    (context : ToClight.Context) (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary) (type : Correspondence.ScalarBoxingType)
    (built :
      GeneratedMain.InlineRuntimeHeaderClight.build context importedInitializationFunctions =
        .ok header) :
    Nonempty (Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate context header type) := by
  cases type
  case uint8 | uint16 =>
    exact GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _ built
  all_goals
    exact GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (ScalarBoxingHeaderClight.boxSpec_mem_externalSpecs context _ (by decide) (by decide)) rfl)
      built

/--
The setter routes of a header built by `InlineRuntimeHeaderClight.build`, which declares every
scalar setter and `lean_ctor_set_usize` as an external function: the inline slice defines none of
them (`InlineRuntimeHeaderClight.isTransparentName`).
-/
noncomputable def ScalarSetters.ofInlineBuild {program : CheckedProgram}
    {importedInitializationFunctions : List String} {runtimeHeader : Program.HeaderBoundary}
    (built :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context
          importedInitializationFunctions =
        .ok runtimeHeader) :
    ScalarSetters program runtimeHeader :=
  .external
    (fun fieldType =>
      Classical.choice
        (GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
          (ScalarSetHeaderClight.spec _ fieldType)
          (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
            (ScalarSetHeaderClight.spec_mem_externalSpecs _ fieldType)
            (by cases fieldType <;> decide))
          built))
    (Classical.choice
      (GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
        (USizeSetHeaderClight.spec _)
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
          (USizeSetHeaderClight.spec_mem_externalSpecs _) (by decide))
        built))

/-- The LP64 Clight1 header `Config.lp64Facts.header` retains the decrement declarations
`lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` of the runtime specification as externals, from
the header equation `Config.lp64Facts.header_eq`. -/
theorem _root_.CertiLean.EndToEnd.lp64DecrementHeader :
    Nonempty
      (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        EndToEnd.Config.lp64Facts.header) :=
  let external (specification : RuntimeHeaderClight.ExternalSpec)
      (member : specification ∈ RuntimeHeaderClight.externalSpecs LP64ClightContext.context) :=
    Classical.choice
      (Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _ specification member
        EndToEnd.Config.lp64Facts.header_eq)
  ⟨{ dec := external _ (OwnershipDecrementHeaderClight.decSpec_mem_externalSpecs _)
     decRef := external _ (OwnershipDecrementHeaderClight.decRefSpec_mem_externalSpecs _)
     knownLayout :=
       external _ (OwnershipDecrementHeaderClight.knownLayoutSpec_mem_externalSpecs _) }⟩

/-- The LP64 Clight1 header `Config.lp64Facts.header` retains the deletion declaration
`lean_del_object` of the runtime specification as an external, from the header equation
`Config.lp64Facts.header_eq`. -/
theorem _root_.CertiLean.EndToEnd.lp64DeleteHeader :
    Nonempty
      (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        EndToEnd.Config.lp64Facts.header) :=
  Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _ _
    (by simp [DeleteHeaderClight.spec, DeleteHeaderClight.name, RuntimeHeaderClight.externalSpecs])
    EndToEnd.Config.lp64Facts.header_eq

/--
The profile `profile` with the header facts of the LP64 Clight1 header
(`Config.lp64Facts.header`): the header certificates of `lean_box`, the natural-literal helpers,
the specialized boxing helpers, `lean_ctor_set`, `lean_internal_panic_unreachable` and the
decrement declarations (`EndToEnd.lp64DecrementHeader`) and the routes of the scalar setters
(`ScalarSetters.ofBuild`, every setter external), all from the header
equation `Config.lp64Facts.header_eq`, for every program, runtime, projection identifiers and
primitives.
-/
noncomputable def BodyProfile.withLP64Header {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (profile :
      BodyProfile program runtime projectionIds EndToEnd.Config.lp64Facts.header primitives) :
    BodyProfile program runtime projectionIds EndToEnd.Config.lp64Facts.header primitives :=
  { profile with
    boxHeader := some ⟨EndToEnd.lp64BoxHeader⟩
    literalHeader := some ⟨EndToEnd.lp64LiteralHeader⟩
    scalarBoxHeader :=
      some ⟨fun type =>
        Clight1.ScalarBoxingHeader.boxCertificate_of_build _ _ _ type
          EndToEnd.Config.lp64Facts.header_eq⟩
    setterHeader := some ⟨EndToEnd.lp64ObjectSetHeader⟩
    unreachableHeader :=
      some ⟨Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _
        (UnreachableHeaderClight.spec _) (UnreachableHeaderClight.spec_mem_externalSpecs _)
        EndToEnd.Config.lp64Facts.header_eq⟩
    setters := some (ScalarSetters.ofBuild EndToEnd.Config.lp64Facts.header_eq)
    decrementHeader := some ⟨EndToEnd.lp64DecrementHeader⟩ }

/-- A header that declares the four increment declarations `lean_inc`, `lean_inc_ref`,
`lean_inc_n` and `lean_inc_ref_n` of the runtime specification as externals (`external`) has their
header certificate. -/
theorem _root_.CertiLean.EndToEnd.ownershipHeader_of_externals {header : Program.HeaderBoundary}
    (external :
      ∀ specification ∈ [OwnershipHeaderClight.incSpec LP64ClightContext.context,
          OwnershipHeaderClight.incRefSpec LP64ClightContext.context,
          OwnershipHeaderClight.incNSpec LP64ClightContext.context,
          OwnershipHeaderClight.incRefNSpec LP64ClightContext.context],
        Nonempty
          (RuntimeHeaderClight.ExternalBoundaryCertificate LP64ClightContext.context header
            specification)) :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header) := by
  obtain ⟨inc⟩ := external (OwnershipHeaderClight.incSpec LP64ClightContext.context)
    (by simp)
  obtain ⟨incRef⟩ := external (OwnershipHeaderClight.incRefSpec LP64ClightContext.context)
    (by simp)
  obtain ⟨incN⟩ := external (OwnershipHeaderClight.incNSpec LP64ClightContext.context)
    (by simp)
  obtain ⟨incRefN⟩ := external (OwnershipHeaderClight.incRefNSpec LP64ClightContext.context)
    (by simp)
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
    incRefNMember := incRefN.member
  }⟩

/-- The four increment declarations of the runtime specification are external specifications of
the runtime header (`RuntimeHeaderClight.externalSpecs`). -/
theorem _root_.CertiLean.EndToEnd.ownershipSpecs_mem_externalSpecs
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member :
      specification ∈ [OwnershipHeaderClight.incSpec LP64ClightContext.context,
        OwnershipHeaderClight.incRefSpec LP64ClightContext.context,
        OwnershipHeaderClight.incNSpec LP64ClightContext.context,
        OwnershipHeaderClight.incRefNSpec LP64ClightContext.context]) :
    specification ∈ RuntimeHeaderClight.externalSpecs LP64ClightContext.context := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact OwnershipHeaderClight.incSpec_mem_externalSpecs _
  · exact OwnershipHeaderClight.incRefSpec_mem_externalSpecs _
  · exact OwnershipHeaderClight.incNSpec_mem_externalSpecs _
  · exact OwnershipHeaderClight.incRefNSpec_mem_externalSpecs _

/-- The LP64 Clight1 header `Config.lp64Facts.header` retains the four increment declarations
`lean_inc`, `lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n` of the runtime specification, from
the header equation `Config.lp64Facts.header_eq`. -/
theorem _root_.CertiLean.EndToEnd.lp64OwnershipHeader :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        EndToEnd.Config.lp64Facts.header) :=
  EndToEnd.ownershipHeader_of_externals fun _ member =>
    Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _ _
      (EndToEnd.ownershipSpecs_mem_externalSpecs member) EndToEnd.Config.lp64Facts.header_eq

/-- The replacement runtime header built by `InlineRuntimeHeaderClight.build` (`headerBuilt`)
declares the four increment declarations `lean_inc`, `lean_inc_ref`, `lean_inc_n` and
`lean_inc_ref_n` of the runtime specification as externals, since its inline slice does not define
them, and so has their header certificate. -/
theorem _root_.CertiLean.EndToEnd.inlineOwnershipHeader {imports : List String}
    {header : Program.HeaderBoundary}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header) :
    Nonempty (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header) :=
  EndToEnd.ownershipHeader_of_externals fun _ member =>
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (EndToEnd.ownershipSpecs_mem_externalSpecs member) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide))
      headerBuilt

/-- The decrement and delete steps of the top-half primitives, with any partial applications, are
the concrete reference effects. -/
theorem prims_withPartialApply_decrementRefinement (globals : GlobalInfo) :
    Runtime.DecrementRefinement (Source.Model.prims.withPartialApply globals) :=
  ⟨Source.Model.prims_decrementRefinement.decrement, Source.Model.prims_decrementRefinement.delete⟩

/--
The profile of the LP64 Clight1 header (`Config.lp64Facts.header`) over the runtime of the closed
theorems (`EndToEnd.dispatcher program`) and the top-half primitives with the partial applications
at the arities `globals`: the header facts of `BodyProfile.withLP64Header`, the concrete literal,
box and unbox steps, the concrete decrement and delete steps, the little-endian byte order, the
specialized-boxing, constructor and scalar-set layers of the runtime, the extern steps (the call
step of these primitives is `Source.Model.Prim`), and the counts: the reference-count layer of the
runtime (`DataRuntimeIncludes.refCount`) and the four increment declarations of the header
(`EndToEnd.lp64OwnershipHeader`); and the closures: the closure layer of the runtime
(`EndToEnd.closureRuntimeIncludes_dispatcher`), the declarations of `lean_alloc_closure` and
`lean_closure_set` of the header, and the arities `globals.functionArity` of the partial
applications (`PartialApplication.of_closurePartialApply`). It has no fact of the generated-main
projection helpers.
-/
noncomputable def BodyProfile.dispatcher (program : CheckedProgram) (globals : GlobalInfo) :
    BodyProfile program (EndToEnd.dispatcher program) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
      littleEndian := some ⟨rfl⟩
      scalarBoxingLayer := some ⟨(EndToEnd.dataRuntimeIncludes_dispatcher program).scalarBoxing⟩
      constructorLayer := some ⟨(EndToEnd.dataRuntimeIncludes_dispatcher program).constructor⟩
      setterLayer := some ⟨(EndToEnd.dataRuntimeIncludes_dispatcher program).scalarSet⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
      counts :=
        some ⟨⟨(EndToEnd.dataRuntimeIncludes_dispatcher program).refCount,
          EndToEnd.lp64OwnershipHeader⟩⟩
      closure :=
        some ⟨⟨EndToEnd.closureRuntimeIncludes_dispatcher program,
          Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _
            EndToEnd.Config.lp64Facts.header_eq⟩⟩
      partialApplications :=
        some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
          CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

/--
`BodyProfile.dispatcher` in the generated runtime `GeneratedRuntime base program dispatcherIds`
over any base `base` (the dispatcher is its instance at the empty interface): the same facts, with
the specialized-boxing, constructor, scalar-set and reference-count layers of the data runtime
(`DataRuntimeIncludes.dataRuntime`) and its closure layer over `base`. A body that the validator
certifies under `BodyProfile.dispatcher` is certified under it by the same evaluation, so in every
generated runtime.
-/
noncomputable def BodyProfile.generatedRuntime (program : CheckedProgram)
    (base : Runtime.Interface) (globals : GlobalInfo) :
    BodyProfile program (GeneratedRuntime base program EndToEnd.dispatcherIds)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  let includes := DataRuntimeIncludes.dataRuntime (ClosureRuntimeLayer.extend base) program
    EndToEnd.dispatcherIds
  let constructorRuntime :=
    ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program
      EndToEnd.dispatcherIds
  let boxingRuntime := ScalarBoxingRuntimeLayer.extend constructorRuntime
  let isScalarRuntime := IsScalarRuntimeLayer.extend boxingRuntime
  let scalarSetRuntime := ScalarSetRuntimeLayer.extend isScalarRuntime program
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
      littleEndian := some ⟨rfl⟩
      scalarBoxingLayer := some ⟨includes.scalarBoxing⟩
      constructorLayer := some ⟨includes.constructor⟩
      setterLayer := some ⟨includes.scalarSet⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
      counts := some ⟨⟨includes.refCount, EndToEnd.lp64OwnershipHeader⟩⟩
      closure :=
        some ⟨⟨(((((ClosureRuntimeLayer.includes_extend base).lift
            (ConstructorRuntimeLayer.Call (ClosureRuntimeLayer.extend base) program
              EndToEnd.dispatcherIds)).lift
            (ScalarBoxingRuntimeLayer.Call constructorRuntime)).lift
            (IsScalarRuntimeLayer.Call boxingRuntime)).lift
            (ScalarSetRuntimeLayer.Call isScalarRuntime program)).lift
            (RefCountRuntimeLayer.Call scalarSetRuntime),
          Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _
            EndToEnd.Config.lp64Facts.header_eq⟩⟩
      partialApplications :=
        some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
          CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

/--
The facts of `BodyProfile.dispatcher` that hold in every runtime interface `runtime` at every
projection identifiers `projectionIds`, for the LP64 Clight1 header (`Config.lp64Facts.header`)
and the top-half primitives with the partial applications at the arities `globals`: the header
facts of `BodyProfile.withLP64Header`, the concrete literal, box and unbox steps, the concrete
decrement and delete steps, the little-endian byte order, the extern steps and the arities of the
partial applications. It has no fact of a layer of the runtime (the specialized-boxing,
constructor, scalar-set, reference-count and closure layers, which `BodyProfile.dispatcher` takes
from `EndToEnd.dispatcher program`), so a body that the validator certifies under it is certified
in every runtime interface.
-/
noncomputable def BodyProfile.everyRuntime (program : CheckedProgram)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) :
    BodyProfile program runtime projectionIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
      littleEndian := some ⟨rfl⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
      partialApplications :=
        some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
          CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

/--
The profile of the replacement runtime header `header` built by `InlineRuntimeHeaderClight.build`
(`headerBuilt`), for the checked program `certified.lp64_headerCheckedProgram imports headerBuilt`
of a complete program `certified` over the data runtime layers at the generated-main projection
identifiers, and the top-half primitives with the partial applications at the arities `globals`: the
concrete literal, box and unbox steps, the concrete decrement and delete steps, the little-endian
byte order, the header certificates of `lean_box`, the natural-literal helpers, `lean_ctor_set` and
`lean_internal_panic_unreachable` of the header, the header certificates of the specialized boxing
helpers (`InlineRuntimeHeaderClight.scalarBoxCertificate_of_build`), the specialized-boxing,
constructor and scalar-set layers of the runtime, the external routes of the scalar setters
(`ScalarSetters.ofInlineBuild`), the generated-main projection identifiers, the transparent helpers
of the header in the program (`EmittedProgram.Certificate.ofProgram`) and its composite environment,
the extern steps (the call step of these primitives is `Source.Model.Prim`), and the counts: the
reference-count layer of the runtime and the increment declarations of the header
(`EndToEnd.inlineOwnershipHeader`). Every field of `BodyProfile` but the closure facts (`closure`
and `partialApplications`) is present.
-/
noncomputable def BodyProfile.header
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (DataRuntime EndToEnd.dispatcherBase (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection)
      Program.GeneratedMainInlineHeader.identifiers.projection header
      (Source.Model.prims.withPartialApply globals) where
  literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
  boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
  littleEndian := some ⟨rfl⟩
  boxHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _ headerBuilt⟩
  literalHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _ headerBuilt⟩
  setterHeader :=
    some ⟨by
      obtain ⟨ids, initialization⟩ :=
        GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
          headerBuilt
      exact ⟨{ ids, initialization }⟩⟩
  scalarBoxHeader :=
    some ⟨fun type =>
      GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
        headerBuilt⟩
  unreachableHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (UnreachableHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (UnreachableHeaderClight.spec_mem_externalSpecs _) (by decide))
      headerBuilt⟩
  scalarBoxingLayer := some ⟨(DataRuntimeIncludes.dataRuntime _ _ _).scalarBoxing⟩
  constructorLayer := some ⟨(DataRuntimeIncludes.dataRuntime _ _ _).constructor⟩
  setterLayer := some ⟨(DataRuntimeIncludes.dataRuntime _ _ _).scalarSet⟩
  setTagHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (SetTagHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
      headerBuilt⟩
  projectionHeader := some ⟨rfl⟩
  emittedProgram :=
    some ⟨GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram certified
      imports headerBuilt⟩
  composites := some ⟨rfl⟩
  externCalls := some ⟨fun _ _ _ _ _ call => call⟩
  decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
  counts :=
    some ⟨⟨(DataRuntimeIncludes.dataRuntime _ _ _).refCount,
      EndToEnd.inlineOwnershipHeader headerBuilt⟩⟩
  setters := some (ScalarSetters.ofInlineBuild headerBuilt)

/--
`BoxConstructorReady certified program callee code`: for every runtime interface `runtime` that
includes the specialized-boxing and constructor layers (at the projection identifiers
`projectionIds`), module `P`, primitive set `primitives` whose box steps are concrete box steps
(`BoxingRefinement`) and whose byte order is little-endian, and map `functions`, the body `code`
is certified for the callee `callee runtime`
(`CalleeBodyReady certified program runtime projectionIds P primitives functions`). It is the
statement of a body whose validation under `BodyProfile.withLP64Header` uses only these four
facts, such as a `box` followed by a constructor; `box_constructor_ready` proves it.
-/
abbrev BoxConstructorReady
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (callee : ∀ runtime, GeneratedCallee program runtime)
    (code : Code .impure) : Prop :=
  ∀ {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers},
    ScalarBoxingRuntimeLayer.Includes runtime →
    ConstructorRuntimeLayer.Includes runtime program projectionIds →
    ∀ {P : List (Decl .impure)} {primitives : Runtime.Primitives},
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    ∀ {functions : Name → Option Clight.Function},
    CalleeBodyReady certified program runtime projectionIds P primitives functions
      (callee runtime) code

/--
`box_constructor_ready` closes a goal `BoxConstructorReady certified program callee code` whose
certificate has the LP64 header `Config.lp64Facts.header`: it introduces the runtime, the module,
the primitives and the map, and runs `body_ready` on `BodyProfile.withLP64Header` with the
specialized-boxing and constructor layers, the box refinement and the little-endian byte order.
-/
macro "box_constructor_ready" : tactic =>
  `(tactic| (
    intro _ _ boxing constructor _ _ boxingRefinement littleEndian _
    body_ready BodyProfile.withLP64Header
      { scalarBoxingLayer := some ⟨boxing⟩, constructorLayer := some ⟨constructor⟩,
        boxing := some ⟨boxingRefinement⟩, littleEndian := some ⟨littleEndian⟩ }))

end CertiLean.CompCert.V318.Concrete.Runtime
