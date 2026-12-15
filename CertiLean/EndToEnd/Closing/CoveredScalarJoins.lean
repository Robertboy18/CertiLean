/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredScalarJoinsCall
import CertiLean.Simulation.Concrete.Body.CoveredScalarJoinsCheck
import CertiLean.EndToEnd.Closing.CoveredJoins
import CertiLean.EndToEnd.Closing.ScalarShaped

/-!
# The covered claim of a checked body with scalar field reads before its join points

`CoveredModule.scalarJoinsReturning_of_checked`: for a callee of a covered module whose body passes
`checkScalarJoins` at its owned parameters with no selected arm (scalar field reads before a body
that passes the covered joins check without call `let`s in its reset blocks), on arguments placed
by a heap image whose boxed scalars are below `2 ^ 32` and whose arguments have the shapes the
check assumes, some world carries the `HeapBoundary` of the image, and when the placed memory has
`ScalarHeapReady` there, every closed call of the callee is matched by the call of its generated
function, which returns a related value. It is
`CoveredModule.scalarJoinsReturning_of_imageArguments` with its premise `ready` from
`checkScalarJoins_sound`, for all programs.
`CoveredModule.scalarJoinsReturning_of_checkedWith`,
`Closing.Input.coveredScalarJoinsModuleRefinesWith`: the same for a body that passes
`checkScalarJoinsWith … resetCalls`, whose reset blocks may hold calls when `resetCalls = true`; at
the certify input header the image laws and the frame law of the closed calls are discharged as in
`Closing.Input.coveredJoinsModuleRefines`.

`Closing.Input.coveredScalarJoinsModuleRefines`: the same claim for a callee of the C file of a
certify input evaluated with the inline-closure header, with every runtime fact of the claim
discharged at that header (`Closing.Input.inlineHeaderFacts`), as
`Closing.Input.coveredJoinsModuleRefines`.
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
**A checked body with scalar field reads before a covered body whose reset blocks may hold calls
returns at the top level on placed arguments (claim level 1 under `ScalarHeapReady`, all
programs).** As `CoveredModule.scalarJoinsReturning_of_checked`, for a body that passes
`checkScalarJoinsWith … resetCalls` at its owned parameters with no selected arm (`checked`),
where, when its reset blocks may hold calls (`resetCalls = true`), the closed calls of `P` have the
image laws and the frame law of `CoveredModule.joinsReturning_of_checked` (`callLaws`), and with
the header premises of `CoveredModule.scalarJoinsReturning_of_checked` outside `lets` and
`constructors` in `runtimeFacts`. It is `CoveredModule.scalarJoinsReturning_of_imageArgumentsWith`
with its premise `ready` from `checkScalarJoinsWith_sound`.
-/
theorem CoveredModule.scalarJoinsReturning_of_checkedWith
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
    (runtimeFacts : CoveredScalarRuntimeFacts program runtime runtimeHeader ids)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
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
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop (some ⟨top.declaration.params.toList, top.code⟩))
    {resetCalls : Bool}
    (callLaws : CoveredScalarCallLaws primitives resetCalls P signatures)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoinsWith top.directContext call resetCalls cost shaped layoutsOf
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
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        (ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 →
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
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue) := by
  obtain ⟨header⟩ := lets.2.2.2.2
  obtain ⟨objectSetHeader⟩ := constructors.2.1
  obtain ⟨setters⟩ := constructors.2.2.2.1
  have directContext_eq :
      top.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := top.declaration.name
        currentParameters := top.declaration.params } := by
    rw [top.context_eq, baseContext_eq]
  exact module.scalarJoinsReturning_of_imageArgumentsWith
    (extra := fun state => ∀ frame,
      CoveredFact frame
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact top.directContext primitives frame
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) layoutsOf [] state)
    top baseContext_eq layer unique notPrimitive
    ⟨runtimeFacts, lets.1, lets.2.1, lets.2.2.1, header, constructors.1, constructors.2.2.1,
      objectSetHeader, setters⟩
    decrementRefinement argumentsEnvironment constructors.2.2.2.2 structural
    (fun frame finalHeadroom =>
      checkScalarJoinsWith_sound runtimeFacts.includes decrementRefinement
        runtimeFacts.incrementHeader runtimeFacts.decrementHeader lets
        ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls finalHeadroom
        (fun _ held => (held.2 frame held.1).scalarJoinsFact) top.returnTypesReady checked)
    inputs initialMemory callLaws room typed
    (fun _ binding _ covered =>
      JoinsFact.of_imageArguments inputs top.parametersNodup top.parameterTypes typed fits
        fieldsFit argumentShapes binding covered)
    unshared casted

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A checked body with scalar field reads before a covered body with join points returns at the
top level on placed arguments (claim level 1 under `ScalarHeapReady`, all programs).** For a
covered module `P`, a callee `top` at the premises of `CoveredModule.joinsReturning_of_checked`
without `resetCalls`, `images` and `around`, with `getters`, whose body passes `checkScalarJoins`
at its owned parameters with no selected arm (`checked`), on arguments placed by a heap image
whose boxed scalars are below `2 ^ 32` and whose arguments have the shapes the check assumes:
some world carries the `HeapBoundary` of the image, and when the placed memory has
`ScalarHeapReady` at that world and the source state of the image, every closed call of the
callee is matched by the call of its generated function, which returns a related value. It is
`CoveredModule.scalarJoinsReturning_of_imageArguments` with its premise `ready` from
`checkScalarJoins_sound` and its entry fact from `JoinsFact.of_imageArguments` and
`JoinsFact.scalarJoinsFact`.
-/
theorem CoveredModule.scalarJoinsReturning_of_checked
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
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop (some ⟨top.declaration.params.toList, top.code⟩))
    (getters : GetterMembers program)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoins top.directContext call cost shaped layoutsOf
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
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        (ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 →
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
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue) :=
  module.scalarJoinsReturning_of_checkedWith (resetCalls := false) top baseContext_eq layer unique
    notPrimitive
    ⟨includes, incrementHeader, decrementHeader, exclusive, objectLayout, namesNodup, tagHeader,
      getters⟩
    decrementRefinement lets literals constructors argumentsEnvironment structural
    ⟨(fun no => nomatch no), fun no => nomatch no⟩ calls checked inputs initialMemory room typed fits
    fieldsFit argumentShapes unshared casted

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

/--
**The header facts of the covered claims at the certify input header.** For an input evaluated
with the inline-closure header (`inline`) and a module `P`: data identifiers `ids` whose projection
identifiers are the generated-main ones, with the facts of `BodyProfile.facts_of_covered` at the
header profile, the exclusivity chain of `ExclusiveChain.of_inlineBuild` and the boundary
certificate of `lean_ctor_set_tag`, in the order of the premises of
`CoveredModule.scalarJoinsReturning_of_checked`.
-/
theorem inlineHeaderFacts (input : Input) (inline : input.inlineClosure = true)
    (P : List (Decl .impure)) :
    ∃ ids : GeneratedMain.DataRuntimeHeaderClight.Identifiers,
      Program.GeneratedMainInlineHeader.identifiers.projection = ids.release.projection ∧
      RefCountRuntimeLayer.Includes (input.headerRuntime inline) ∧
      CertiLean.Runtime.DecrementRefinement
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) ∧
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context input.header) ∧
      Nonempty
        (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          input.header) ∧
      (ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
          (input.headerProgram inline) ∧
        (input.headerProgram inline).composites =
          Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context input.header)) ∧
      (CertiLean.Runtime.LiteralRefinement
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            input.header)) ∧
      (ConstructorRuntimeLayer.Includes (input.headerRuntime inline) (input.headerProgram inline)
          ids.release.projection ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header) ∧
        ScalarSetRuntimeLayer.Includes (input.headerRuntime inline) (input.headerProgram inline) ∧
        Nonempty (ScalarSetters (input.headerProgram inline) input.header) ∧
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).byteOrder = .little) ∧
      GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate
        LP64ClightContext.context input.header
        (GeneratedMain.DataRuntimeHeaderClight.exclusiveIdentifiers ids) ∧
      (input.headerProgram inline).composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection) ∧
      ((input.headerProgram inline).input.definitions.map Prod.fst).Nodup ∧
      Nonempty
        (SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context input.header) := by
  obtain ⟨includes, decrementRefinement, incrementHeader, decrementHeader, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls P))
  obtain ⟨ids, projection, certificate, objectLayout, namesNodup⟩ :=
    ExclusiveChain.of_inlineBuild (program := input.headerProgram inline)
      (input.inlineHeader_build_eq inline) rfl input.programCertificate.definitionNamesNodup
  exact ⟨ids, projection, includes, decrementRefinement, incrementHeader, decrementHeader,
    ⟨projection.symm, lets.2⟩, literals, ⟨projection ▸ constructors.1, constructors.2⟩,
    certificate, objectLayout, namesNodup,
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (SetTagHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
      (input.inlineHeader_build_eq inline)⟩

/--
**A body that passes the scalar joins check at `resetCalls` has the covered claim at the certify
input header, under `ScalarHeapReady`.** As `coveredScalarJoinsModuleRefines`, for a body that
passes `checkScalarJoinsWith … resetCalls` at its owned parameters with no selected arm
(`checked`): the conclusion of `CoveredModule.scalarJoinsReturning_of_checkedWith` at the
generated-main projection identifiers, where the image laws of the closed calls are
`Source.Model.prims_closeCallsAt_callImages` and their frame law is `CallContract.around` at
`Source.Model.prims_closeCallsAt_frameOut`, as in `coveredJoinsModuleRefines`.
-/
theorem coveredScalarJoinsModuleRefinesWith (input : Input) (inline : input.inlineClosure = true)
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
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false)
    {resetCalls : Bool}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoinsWith callee.directContext call resetCalls budget shaped layoutsOf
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
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted (input.headerProgram inline) (input.headerRuntime inline)
        (inputs.image.target initialMemory).1
        (callee.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + budget) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        (ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 →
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
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue) := by
  obtain ⟨ids, projection, includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩,
      lets, literals, constructors, certificate, objectLayout, namesNodup, ⟨tagHeader⟩⟩ :=
    inlineHeaderFacts input inline P
  have module' :
      CoveredModule ids.release.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures :=
    projection ▸ module
  rw [projection]
  exact module'.scalarJoinsReturning_of_checkedWith callee baseContext_eq
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (fun _ inP named => Source.eq_of_mem_of_name_eq nodup inP mem named)
    (fun _ _ _ _ primitive => notExtern (Source.Model.Prim.mem_primNames primitive))
    ⟨includes, incrementHeader, decrementHeader, certificate, objectLayout, namesNodup, tagHeader,
      GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline)⟩
    decrementRefinement lets literals constructors
    ⟨module.input_eq, by rw [callee.context_eq, baseContext_eq], callee.functionNames⟩
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member notBoxed
      nonvoid)
    ⟨fun _ _ _ _ _ _ run =>
      Source.Model.prims_closeCallsAt_callImages (GlobalInfo.ofDecls P) P 3 run,
      fun _ => CertiLean.Runtime.CallContract.around module'.coveredCallRuns.contract
        (Source.Model.prims_closeCallsAt_frameOut (GlobalInfo.ofDecls P) P)⟩
    calls checked inputs initialMemory room typed fits fieldsFit argumentShapes unshared casted

/--
**A body that passes the scalar joins check has the covered claim at the certify input header,
under `ScalarHeapReady`.** For an input evaluated with the inline-closure header (`inline`), a
covered module `P` with distinct names, a joined callee in `P` with the base context of the input,
a member of the function section with a non-boxed entry and non-void parameters, whose body passes
`checkScalarJoins` at its owned parameters with no selected arm and whose name no modeled extern
takes: the conclusion of `CoveredModule.scalarJoinsReturning_of_checked` at the generated-main
projection identifiers, with every runtime fact discharged at that header as in
`coveredJoinsModuleRefines` (`inlineHeaderFacts`), and the scalar getters of the header in the
program (`GetterMembers.ofProgram`).
-/
theorem coveredScalarJoinsModuleRefines (input : Input) (inline : input.inlineClosure = true)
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
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoins callee.directContext call budget shaped layoutsOf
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
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted (input.headerProgram inline) (input.headerRuntime inline)
        (inputs.image.target initialMemory).1
        (callee.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + budget) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        (ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 →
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
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue) :=
  input.coveredScalarJoinsModuleRefinesWith inline module nodup callee baseContext_eq mem member
    notBoxed nonvoid (resetCalls := false) calls checked notExtern inputs initialMemory room typed
    fits fieldsFit argumentShapes unshared casted

end Closing.Input

end CertiLean.EndToEnd
