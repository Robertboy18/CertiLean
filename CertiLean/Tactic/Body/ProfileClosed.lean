/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.Simulation.Concrete.Call.Module

/-!
# The profile of the inline-closure header in the closed model of a module

* `BodyProfile.headerClosed certified imports headerBuilt globals P`: the profile
  `BodyProfile.header` at the top-half primitives with the calls of the declarations `P` closed
  (`Primitives.closeCallsAt globals P`), the model in which a function of the module calls the
  others. Its fields are those of `BodyProfile.header`, without `externCalls`: in the closed model
  a call of a declaration of `P` runs its body, so not every call step is `Source.Model.Prim`,
  and without the closure facts.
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

/-- The profile `BodyProfile.header` of the replacement runtime header `header` built by
`InlineRuntimeHeaderClight.build` (`headerBuilt`) at the top-half primitives with the partial
applications at the arities `globals` and the calls of the declarations `P` closed
(`Primitives.closeCallsAt globals P`). Its literal, box and unbox, decrement and delete steps are
those of the top-half primitives, which closing the calls does not change; it has no
`externCalls`, no `closure` and no `partialApplications`. -/
noncomputable def BodyProfile.headerClosed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) (P : List (Decl .impure)) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (DataRuntime EndToEnd.dispatcherBase (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection)
      Program.GeneratedMainInlineHeader.identifiers.projection header
      (Source.Model.prims.closeCallsAt globals P) where
  literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
  boxing := some ⟨{ box := fun _ _ _ _ _ evaluation => evaluation,
                     unbox := fun _ _ _ _ _ evaluation => evaluation }⟩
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
  projectionHeader := some ⟨rfl⟩
  emittedProgram :=
    some ⟨GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram certified
      imports headerBuilt⟩
  composites := some ⟨rfl⟩
  decrement := some ⟨⟨Source.Model.prims_decrementRefinement.decrement,
    Source.Model.prims_decrementRefinement.delete⟩⟩
  counts :=
    some ⟨⟨(DataRuntimeIncludes.dataRuntime _ _ _).refCount,
      EndToEnd.inlineOwnershipHeader headerBuilt⟩⟩
  setters := some (ScalarSetters.ofInlineBuild headerBuilt)

end CertiLean.CompCert.V318.Concrete.Runtime
