/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredJoinsCall
import CertiLean.Simulation.Concrete.Body.CoveredJoinsCheck
import CertiLean.EndToEnd.Closing.CoveredCases
import CertiLean.Simulation.Concrete.Body.Exclusive
import CertiLean.Simulation.Concrete.Jump.Nested

/-!
# The covered claim of a checked body whose `cases` arms may declare reset blocks

* `CoveredModule.joinsReturning_of_checkedAt`: for a callee of a covered module whose body passes
  `checkCoveredJoinsOnAt boxes … resetCalls` (with `TaggedBoxFacts` when `boxes = true`) at its
  owned parameters with no selected arm (reset blocks may have call `let`s when `resetCalls = true`,
  where the image laws and the frame law of the closed calls are premises), on arguments placed by a
  heap image whose boxed scalars are below `2 ^ 32` and whose arguments have the shapes the check
  assumes, some world carries the `HeapBoundary` of the image, and every closed call of the callee
  is matched by the call of its generated function, which returns a related value. It is
  `CoveredModule.joinsReturning_of_imageArguments` with its premise `ready` from
  `CoveredJoinsReady.of_checkOnAt` and its entry fact from `JoinsFact.of_imageArguments` and
  `FieldShapes.of_imageArguments`, for all programs. `CoveredModule.joinsReturning_of_checked` is
  its instance at `boxes = false`.
* `Closing.Input.coveredJoinsModuleRefinesAt`: the same claim for a callee of the C file of a
  certify input evaluated with the inline-closure header, with every runtime fact of the claim
  discharged at that header (the exclusivity chain by `ExclusiveChain.of_inlineBuild`, the
  tagged box facts by `Closing.Input.inlineTaggedBoxFacts`), for every `boxes`;
  `Closing.Input.coveredJoinsModuleRefines` is its instance at `boxes = false`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A checked body whose object `cases` arms may declare reset blocks returns at the top level on
placed arguments (claim level 1, all programs).** For a covered module `P`, a callee `top` at the
premises of `CoveredModule.joinsReturning_of_imageArguments`, with the facts of the body check
(`includes`, `decrementRefinement`, `incrementHeader`, `decrementHeader`, `lets`, `literals`,
`constructors` and the call check `calls`), whose body passes
`checkCoveredJoinsOnAt boxes … resetCalls` at `whole = true` (with the facts that a tagged box
needs, `TaggedBoxFacts`, when `boxes = true`) within `cost` and the field layouts `fieldLayoutsOf`
at its owned parameters with no selected arm (`checked`; its reset blocks may have
call `let`s when `resetCalls = true`, where the closed calls of `P` have the image laws `images` and
the frame law `around`): for arguments placed by a heap image of the parameter types (`typed`),
whose boxed scalars are below `2 ^ 32`, as are those among the object fields of the image (`fits`,
`fieldsFit`), whose argument at each parameter `x` with `layoutsOf x = some layouts` has the shape
`constructor layouts` (`argumentShapes`), and at each parameter `x` with `fieldLayoutsOf x = some
positions` the shape `fields positions` (`argumentFields`), whose owned arguments share no object
with each other or
with the object fields of the image (`unshared`), whose entries at the parameters that are not
void (`nonvoidEntries`) are cast to the parameter types of the generated function (`casted`), and
every headroom with `1 + (headroom + cost) < 2 ^ 31`, some world carries the `HeapBoundary` of the
source state of the image in the placed memory, and every closed call of `P` of the name of `top`
on the source arguments is matched, at every call continuation, by the call of the generated
function on those entries: it steps to a state that returns a value related to the source result in
a world extending the first. `CoveredModule.joinsReturning_of_imageArguments` with
`CoveredJoinsReady.of_checkOnAt` at the fact that the covered fact of the owned parameters gives
`JoinsFact` with no selected arm (so `ScalarJoinsFact`) and `FieldShapes fieldLayoutsOf`, which
`JoinsFact.of_imageArguments` and `FieldShapes.of_imageArguments` give at the entry state.
-/
theorem CoveredModule.joinsReturning_of_checkedAt
    {P : List (Decl .impure)} {ids : DataRuntimeHeaderClight.Identifiers}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule ids.release.projection primitives P signatures)
    (top : JoinedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {resetCalls : Bool}
    (images :
      resetCalls = true →
        ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
          ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave name values state finalState result →
            CertiLean.Runtime.CallImages
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave) 3 name values state finalState result)
    (around :
      resetCalls = true →
        CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
          (signatureObjects signatures)
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {boxes : Bool} (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOnAt boxes top.directContext call resetCalls true cost shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId))) [] fuel top.code = true)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (argumentShapes :
      ∀ parameter argument, (parameter, argument) ∈ top.declaration.params.toList.zip
          inputs.sources →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument)
    (argumentFields :
      ∀ parameter argument, (parameter, argument) ∈ top.declaration.params.toList.zip
          inputs.sources →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds inputs.image.source.heap (.fields positions) argument)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue := by
  obtain ⟨header⟩ := lets.2.2.2.2
  obtain ⟨objectSetHeader⟩ := constructors.2.1
  obtain ⟨setters⟩ := constructors.2.2.2.1
  have directContext_eq :
      top.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := top.declaration.name
        currentParameters := top.declaration.params } := by
    rw [top.context_eq, baseContext_eq]
  exact module.joinsReturning_of_imageArguments
    (extra := fun state => (∀ frame,
      CoveredFact frame
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact top.directContext primitives frame
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) layoutsOf [] state) ∧
        FieldShapes fieldLayoutsOf state)
    top baseContext_eq layer unique notPrimitive lets.1 lets.2.1 lets.2.2.1 includes
    decrementRefinement exclusive objectLayout namesNodup incrementHeader decrementHeader
    argumentsEnvironment header constructors.1 constructors.2.2.1 objectSetHeader tagHeader
    setters constructors.2.2.2.2 structural
    (fun frame finalHeadroom =>
      CoveredJoinsReady.of_checkOnAt includes decrementRefinement incrementHeader decrementHeader
        lets ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls finalHeadroom boxFacts
        (whole := true)
        (fun _ held => ⟨(held.2.1 frame held.1).scalarJoinsFact, held.2.2⟩)
        top.returnTypesReady checked)
    inputs initialMemory images around room typed
    (fun _ binding =>
      ⟨fun _ covered =>
        JoinsFact.of_imageArguments inputs top.parametersNodup top.parameterTypes typed fits
          fieldsFit argumentShapes binding covered,
        FieldShapes.of_imageArguments inputs top.parametersNodup argumentFields binding⟩)
    unshared casted

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/-- `CoveredModule.joinsReturning_of_checkedAt` at `boxes = false`: a checked body whose object
`cases` arms may declare reset blocks, which passes `checkCoveredJoinsOn … resetCalls`, returns at
the top level on placed arguments (claim level 1, all programs). -/
theorem CoveredModule.joinsReturning_of_checked
    {P : List (Decl .impure)} {ids : DataRuntimeHeaderClight.Identifiers}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule ids.release.projection primitives P signatures)
    (top : JoinedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {resetCalls : Bool}
    (images :
      resetCalls = true →
        ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
          ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave name values state finalState result →
            CertiLean.Runtime.CallImages
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave) 3 name values state finalState result)
    (around :
      resetCalls = true →
        CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
          (signatureObjects signatures)
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOn top.directContext call resetCalls true cost shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId))) [] fuel top.code = true)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (argumentShapes :
      ∀ parameter argument, (parameter, argument) ∈ top.declaration.params.toList.zip
          inputs.sources →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument)
    (argumentFields :
      ∀ parameter argument, (parameter, argument) ∈ top.declaration.params.toList.zip
          inputs.sources →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds inputs.image.source.heap (.fields positions) argument)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  module.joinsReturning_of_checkedAt top baseContext_eq layer unique notPrimitive includes
    decrementRefinement incrementHeader decrementHeader lets literals constructors exclusive
    objectLayout namesNodup tagHeader argumentsEnvironment structural images around calls
    (boxes := false) nofun checked inputs initialMemory room typed fits fieldsFit argumentShapes
    argumentFields unshared casted

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

namespace Closing.Input

/-- The facts that a tagged box needs (`TaggedBoxFacts`) at the inline-closure header of a certify
input, for every covered module `P`: the specialized-boxing layer of its runtime, the box header of
every specialized boxing type (`InlineRuntimeHeaderClight.scalarBoxCertificate_of_build`) and the
boxing refinement of the primitives of `P` (`BodyProfile.facts_of_covered`). -/
noncomputable def inlineTaggedBoxFacts (input : Input) (inline : input.inlineClosure = true)
    (P : List (Decl .impure)) :
    TaggedBoxFacts (input.headerRuntime inline) input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) where
  includes := (DataRuntimeIncludes.dataRuntime _ _ _).scalarBoxing
  header type :=
    Classical.choice
      (GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
        (input.inlineHeader_build_eq inline))
  boxing :=
    (BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls P))).2.2.2.2.1.2.2.2.1

/--
**A body that passes the joins check has the covered claim at the certify input header.** For an
input evaluated with the inline-closure header (`inline`), a covered module `P` with distinct
names, a joined callee in `P` with the base context of the input, a member of the function section
with a non-boxed entry, whose body passes `checkCoveredJoinsOnAt boxes` with
`resetCalls = true` and `whole = true` at the field layouts `fieldLayoutsOf` and its owned
parameters with no selected arm and whose name no modeled extern takes: the conclusion of
`CoveredModule.joinsReturning_of_checkedAt` at the generated-main projection identifiers. The facts
that a tagged box needs hold at that header for every `boxes` (`inlineTaggedBoxFacts`). The
exclusivity chain of the header comes from the Clight1 bodies of `lean_is_st` and
`lean_is_exclusive` that the inline-closure header defines (`ExclusiveChain.of_inlineBuild`). The
image laws of the closed calls are `Source.Model.prims_closeCallsAt_callImages` and their frame law
is `CallContract.around` at `Source.Model.prims_closeCallsAt_frameOut`.
-/
theorem coveredJoinsModuleRefinesAt (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {boxes : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOnAt boxes callee.directContext call true true budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) [] fuel callee.code = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + budget) < 2 ^ 31)
    (typed : ParametersTyped callee.declaration.params.toList inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (argumentShapes :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          inputs.sources →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument)
    (argumentFields :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          inputs.sources →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds inputs.image.source.heap (.fields positions) argument)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted (input.headerProgram inline) (input.headerRuntime inline)
        (inputs.image.target initialMemory).1
        (callee.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries callee.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + budget) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
              Source.Model.enter Source.Model.leave callee.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation
              (clightModel (input.headerProgram inline) (input.headerRuntime inline))},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps
                  (clightModel (input.headerProgram inline) (input.headerRuntime inline))
                  (Clight1FunctionEntry (input.headerProgram inline) (input.headerRuntime inline))
                  (.calling (.internal callee.lowered.function)
                    (nonvoidEntries callee.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls P))
  obtain ⟨ids, projection, certificate, objectLayout, namesNodup⟩ :=
    ExclusiveChain.of_inlineBuild (program := input.headerProgram inline)
      (input.inlineHeader_build_eq inline) rfl input.programCertificate.definitionNamesNodup
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  have tagHeader :
      Nonempty
        (SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context input.header) :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (SetTagHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
      (input.inlineHeader_build_eq inline)
  obtain ⟨tagHeader⟩ := tagHeader
  have module' :
      CoveredModule ids.release.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures :=
    projection ▸ module
  have constructors' :
      ConstructorRuntimeLayer.Includes (input.headerRuntime inline) (input.headerProgram inline)
          ids.release.projection ∧ _ :=
    ⟨projection ▸ constructors.1, constructors.2⟩
  rw [projection]
  exact module'.joinsReturning_of_checkedAt callee baseContext_eq
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (fun _ inP named => Source.eq_of_mem_of_name_eq nodup inP mem named)
    (fun _ _ _ _ primitive => notExtern (Source.Model.Prim.mem_primNames primitive))
    includes decrementRefinement incrementHeader decrementHeader ⟨projection.symm, lets.2⟩
    literals constructors' certificate objectLayout namesNodup tagHeader
    ⟨module.input_eq, directContext_eq, callee.functionNames⟩
    (.ofCertifiedPresent
      (root := ⟨callee.declaration.params.toList.filter fun parameter =>
        !parameter.type.isVoid, callee.code⟩)
      input.valid.translationUnit.envelope.functionSection member notBoxed rfl)
    (resetCalls := true)
    (fun _ _ _ _ _ _ run =>
      Source.Model.prims_closeCallsAt_callImages (GlobalInfo.ofDecls P) P 3 run)
    (fun _ => CertiLean.Runtime.CallContract.around module'.coveredCallRuns.contract
      (Source.Model.prims_closeCallsAt_frameOut (GlobalInfo.ofDecls P) P))
    calls (fun _ => input.inlineTaggedBoxFacts inline P) checked inputs initialMemory room typed
    fits fieldsFit argumentShapes argumentFields unshared casted

/-- `coveredJoinsModuleRefinesAt` at `boxes = false`: a body that passes `checkCoveredJoinsOn`
with `resetCalls = true` and `whole = true` has the covered claim at the certify input header. -/
theorem coveredJoinsModuleRefines (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOn callee.directContext call true true budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) [] fuel callee.code = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + budget) < 2 ^ 31)
    (typed : ParametersTyped callee.declaration.params.toList inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (argumentShapes :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          inputs.sources →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument)
    (argumentFields :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip
          inputs.sources →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds inputs.image.source.heap (.fields positions) argument)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted (input.headerProgram inline) (input.headerRuntime inline)
        (inputs.image.target initialMemory).1
        (callee.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries callee.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + budget) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
              Source.Model.enter Source.Model.leave callee.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation
              (clightModel (input.headerProgram inline) (input.headerRuntime inline))},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps
                  (clightModel (input.headerProgram inline) (input.headerRuntime inline))
                  (Clight1FunctionEntry (input.headerProgram inline) (input.headerRuntime inline))
                  (.calling (.internal callee.lowered.function)
                    (nonvoidEntries callee.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  coveredJoinsModuleRefinesAt (boxes := false) input inline module nodup callee baseContext_eq mem
    member notBoxed calls checked notExtern inputs initialMemory room typed fits fieldsFit
    argumentShapes argumentFields unshared casted

end Closing.Input

end CertiLean.EndToEnd
