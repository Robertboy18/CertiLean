/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.EndToEnd.Closing.Closure.Header
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication
public import CertiLean.Simulation.Concrete.Layers.ClosureDepth
public import CertiLean.Source.ClosureApplication.Shared

/-!
# The profile of the body validator for bodies that apply closures

A body that applies a closure parameter runs, on the Clight side, in the runtime
`ClosureApplicationRuntimeLayer.extend program (EndToEnd.dispatcher program)`, whose `lean_apply_n`
runs the code of the closure in `clightModel program (EndToEnd.dispatcher program)`, and, on the
source side, in the top-half primitives with closure applications `applyClosure`. The part of the
body after its closure applications is certified by the validator in the same runtime and
primitives:

* `BodyProfile.closureApplicationAt program globals applyClosure includes closures`: the facts of
  `BodyProfile.dispatcher program globals` in every runtime that includes its data and closure
  layers, over the primitives
  `(Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals`, for every
  program, table of global arities and closure applications; `BodyProfile.closureApplication` is
  its instance in that runtime, and `BodyProfile.closureApplicationDepth` the one with any number
  of nested layers of closure applications (`closureRuntime`). The layers of the runtime are those
  of `EndToEnd.dispatcher program` lifted across the added external rule
  (`DataRuntimeIncludes.lift`, `ClosureRuntimeLayer.Includes.lift`); the literal, box, unbox,
  decrement and delete steps of the primitives do not read their closure applications.
* `BodyProfile.closureHeaderAt certified imports headerBuilt globals applyClosure data`: the facts
  of `BodyProfile.header` in every runtime that includes the data runtime layers over the header
  program (`data`), over the same primitives, for every complete program, imports, successful
  build of the inline-closure header, table of global arities and closure applications; it has no
  fact of the closure layer (`closure`, `partialApplications`);
* `BodyProfile.closureHeader certified imports headerBuilt globals applyClosure`: that profile in
  the runtime `ClosureApplicationRuntimeLayer.extend` of the data runtime layers over the header
  program;
* `BodyProfile.closurePapHeaderAt certified imports headerBuilt globals applyClosure data closures`:
  the profile `closureHeaderAt` with the facts of the closure layer, whose declarations
  `lean_alloc_closure` and `lean_closure_set` the inline-closure header leaves external
  (`EndToEnd.inlinePartialApplicationHeader`); `BodyProfile.closurePapHeader` is its instance in
  that runtime, and `BodyProfile.closurePapHeaderDepth` the one with any number of nested layers.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/--
The profile of `BodyProfile.dispatcher program globals` in a runtime `runtime` that includes its
data layers (`includes`, at the projection identifiers `EndToEnd.dispatcherIds`) and its closure
layer (`closures`), and over the top-half primitives with the closure applications `applyClosure`
and the
partial applications at the arities `globals`: the header facts of `BodyProfile.withLP64Header`, the
concrete literal, box, unbox, decrement and delete steps, the little-endian byte order, the
specialized-boxing, constructor, scalar-set and reference-count layers of `includes`, the extern
steps, the four increment declarations of the header, the declarations of `lean_alloc_closure` and
`lean_closure_set`, and the arities `globals.functionArity` of the partial applications.
-/
noncomputable def BodyProfile.closureApplicationAt (program : CheckedProgram) (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    {runtime : Concrete.Runtime.Interface}
    (includes : DataRuntimeIncludes runtime program EndToEnd.dispatcherIds)
    (closures : ClosureRuntimeLayer.Includes runtime) :
    BodyProfile program runtime EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨{ box _ _ _ _ _ evaluation := evaluation
                        unbox _ _ _ _ _ evaluation := evaluation }⟩
      littleEndian := some ⟨rfl⟩
      scalarBoxingLayer := some ⟨includes.scalarBoxing⟩
      constructorLayer := some ⟨includes.constructor⟩
      setterLayer := some ⟨includes.scalarSet⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement :=
        some ⟨⟨Source.Model.prims_decrementRefinement.decrement,
          Source.Model.prims_decrementRefinement.delete⟩⟩
      counts := some ⟨⟨includes.refCount, EndToEnd.lp64OwnershipHeader⟩⟩
      closure :=
        some ⟨⟨closures,
          Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _
            EndToEnd.Config.lp64Facts.header_eq⟩⟩
      applications := some ⟨EndToEnd.lp64ApplicationHeader⟩
      partialApplications :=
        some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
          CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

/-- `BodyProfile.closureApplicationAt` in the runtime `ClosureApplicationRuntimeLayer.extend program
(EndToEnd.dispatcher program)`, whose layers are those of `EndToEnd.dispatcher program` lifted
across the rule of `lean_apply_n` (`ClosureApplicationRuntimeLayer.Call`). -/
noncomputable def BodyProfile.closureApplication (program : CheckedProgram) (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    BodyProfile program
      (ClosureApplicationRuntimeLayer.extend program (EndToEnd.dispatcher program))
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  let added := ClosureApplicationRuntimeLayer.Call program (EndToEnd.dispatcher program)
  BodyProfile.closureApplicationAt program globals applyClosure
    ((EndToEnd.dataRuntimeIncludes_dispatcher program).lift added)
    ((EndToEnd.closureRuntimeIncludes_dispatcher program).lift added)

/-- `BodyProfile.closureApplicationAt` in the runtime with `depth` nested layers of the rules of
`lean_apply_n` over `EndToEnd.dispatcher program` (`closureRuntime`), for every `depth`. -/
noncomputable def BodyProfile.closureApplicationDepth (program : CheckedProgram)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) (depth : Nat) :
    BodyProfile program (closureRuntime program (EndToEnd.dispatcher program) depth)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  BodyProfile.closureApplicationAt program globals applyClosure
    ((EndToEnd.dataRuntimeIncludes_dispatcher program).closureRuntime depth)
    ((EndToEnd.closureRuntimeIncludes_dispatcher program).closureRuntime depth)

/--
The profile of `BodyProfile.header certified imports headerBuilt globals` in a runtime `runtime`
that includes the data runtime layers over the header program at the generated-main projection
identifiers (`data`), and over the top-half primitives with the closure applications
`applyClosure` and the partial applications at the arities `globals`: the concrete literal, box,
unbox, decrement and delete steps, the little-endian byte order, the header certificates of
`BodyProfile.header`, the specialized-boxing, constructor, scalar-set and reference-count layers
of `data`, the external routes of the scalar setters, the generated-main projection identifiers,
the transparent helpers of the header in the program and its composite environment, the extern
steps and the increment declarations of the header. Every field of `BodyProfile` but the closure
facts (`closure` and `partialApplications`) is present.
-/
noncomputable def BodyProfile.closureHeaderAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    {runtime : Concrete.Runtime.Interface}
    (data :
      DataRuntimeIncludes runtime (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt) runtime
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  let base := BodyProfile.header certified imports headerBuilt globals
  { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
    boxing := some ⟨{ box _ _ _ _ _ evaluation := evaluation
                      unbox _ _ _ _ _ evaluation := evaluation }⟩
    littleEndian := some ⟨rfl⟩
    boxHeader := base.boxHeader
    literalHeader := base.literalHeader
    setterHeader := base.setterHeader
    scalarBoxHeader := base.scalarBoxHeader
    unreachableHeader := base.unreachableHeader
    scalarBoxingLayer := some ⟨data.scalarBoxing⟩
    constructorLayer := some ⟨data.constructor⟩
    setterLayer := some ⟨data.scalarSet⟩
    projectionHeader := some ⟨rfl⟩
    emittedProgram := base.emittedProgram
    composites := some ⟨rfl⟩
    applications := some ⟨EndToEnd.inlineApplicationHeader headerBuilt⟩
    externCalls := some ⟨fun _ _ _ _ _ call => call⟩
    decrement :=
      some ⟨⟨Source.Model.prims_decrementRefinement.decrement,
        Source.Model.prims_decrementRefinement.delete⟩⟩
    counts := some ⟨⟨data.refCount, EndToEnd.inlineOwnershipHeader headerBuilt⟩⟩
    setters := base.setters }

/--
The profile `BodyProfile.closureHeaderAt` in the runtime `ClosureApplicationRuntimeLayer.extend` of
the data runtime layers over the header program at the generated-main projection identifiers,
whose layers are those of the data runtime lifted across the rule of `lean_apply_n`
(`ClosureApplicationRuntimeLayer.Call`, `DataRuntimeIncludes.lift`).
-/
noncomputable def BodyProfile.closureHeader
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (ClosureApplicationRuntimeLayer.extend
        (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection))
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  let program := certified.lp64_headerCheckedProgram imports headerBuilt
  BodyProfile.closureHeaderAt certified imports headerBuilt globals applyClosure
    ((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase program
        Program.GeneratedMainInlineHeader.identifiers.projection).lift
      (ClosureApplicationRuntimeLayer.Call program
        (DataRuntime EndToEnd.dispatcherBase program
          Program.GeneratedMainInlineHeader.identifiers.projection)))

/-- The replacement runtime header built by `InlineRuntimeHeaderClight.build` (`headerBuilt`)
declares the closure allocator `lean_alloc_closure` and the fixed-argument setter
`lean_closure_set` of the runtime specification as externals, since its inline slice does not
define them, and so has their header certificate. -/
theorem _root_.CertiLean.EndToEnd.inlinePartialApplicationHeader {imports : List String}
    {header : Program.HeaderBoundary}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header) :
    Nonempty
      (PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        header) :=
  let external (specification : RuntimeHeaderClight.ExternalSpec)
      (member : specification ∈ RuntimeHeaderClight.externalSpecs LP64ClightContext.context)
      (transparent :
        GeneratedMain.InlineRuntimeHeaderClight.isTransparentName specification.name = false) :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs member transparent) headerBuilt
  match external _ (PartialApplicationHeaderClight.allocationSpec_mem_externalSpecs _)
      (by decide),
    external _ (PartialApplicationHeaderClight.setterSpec_mem_externalSpecs _) (by decide) with
  | ⟨allocation⟩, ⟨setter⟩ => ⟨{ allocation, setter }⟩

/--
`BodyProfile.closureHeaderAt certified imports headerBuilt globals applyClosure data` with the facts
of the closure layer: the closure rules of the runtime (`closures`), the declarations of
`lean_alloc_closure` and `lean_closure_set` of the inline-closure header
(`EndToEnd.inlinePartialApplicationHeader`), and the arities `globals.functionArity` of the partial
applications. It is the profile of the partial applications of a body at the inline-closure header
(`BodyProfile.checkPap`).
-/
noncomputable def BodyProfile.closurePapHeaderAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    {runtime : Concrete.Runtime.Interface}
    (data :
      DataRuntimeIncludes runtime (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (closures : ClosureRuntimeLayer.Includes runtime) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt) runtime
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  { BodyProfile.closureHeaderAt certified imports headerBuilt globals applyClosure data with
    closure := some ⟨⟨closures, EndToEnd.inlinePartialApplicationHeader headerBuilt⟩⟩
    partialApplications :=
      some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
        CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

/-- `BodyProfile.closurePapHeaderAt` in the runtime `ClosureApplicationRuntimeLayer.extend` of the
data runtime layers over the header program, whose layers are those of the data runtime lifted
across the rule of `lean_apply_n` (`DataRuntimeIncludes.lift`, `ClosureRuntimeLayer.Includes.lift`).
-/
noncomputable def BodyProfile.closurePapHeader
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (ClosureApplicationRuntimeLayer.extend
        (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection))
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  let program := certified.lp64_headerCheckedProgram imports headerBuilt
  let ids := Program.GeneratedMainInlineHeader.identifiers.projection
  let added := ClosureApplicationRuntimeLayer.Call program
    (DataRuntime EndToEnd.dispatcherBase program ids)
  BodyProfile.closurePapHeaderAt certified imports headerBuilt globals applyClosure
    ((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase program ids).lift added)
    ((ClosureRuntimeLayer.includes_generatedRuntime Runtime.Interface.empty program ids).lift added)

/-- `BodyProfile.closurePapHeaderAt` in the runtime with `depth` nested layers of the rules of
`lean_apply_n` over the data runtime layers over the header program (`closureRuntime`), for every
`depth`. -/
noncomputable def BodyProfile.closurePapHeaderDepth
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) (depth : Nat) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (closureRuntime (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection) depth)
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) :=
  let program := certified.lp64_headerCheckedProgram imports headerBuilt
  let ids := Program.GeneratedMainInlineHeader.identifiers.projection
  BodyProfile.closurePapHeaderAt certified imports headerBuilt globals applyClosure
    ((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase program ids).closureRuntime depth)
    ((ClosureRuntimeLayer.includes_generatedRuntime Runtime.Interface.empty program
      ids).closureRuntime depth)

end CertiLean.CompCert.V318.Concrete.Runtime
