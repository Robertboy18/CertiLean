/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredJumpsCall
import CertiLean.EndToEnd.Closing.CoveredScalarJoinsEntry

/-!
# The covered claim of a checked body that jumps to its join points

`CoveredModule.jumpsReturning_of_checkedWith` gives the claim below at any `scalarReads` and any
call check, under a further entry premise that the steps outside the covered bodies keep.
`CoveredModule.jumpsReturning_of_checkedAt` is its corollary at `ScalarHeapReady` for a body that
may read scalar fields where no name has a signature, and at the trivial premise for a body that
reads no scalar field, at any signatures and call check (so its body may call the members of its
module). `CoveredModule.jumpsReturning_of_checked` is its case with scalar field reads: for a
callee of a covered module where no name has a signature, whose body passes
`checkShapedJumpsOnAt boxes true resetCalls resetEntry` at its owned parameters with no selected
arm (scalar field reads, user join points, jumps to them, and reset blocks whose reuse and delete
bodies jump to them), on arguments
placed by a heap image whose boxed scalars are below `2 ^ 32` and whose arguments have the shapes
the check assumes, some world carries the `HeapBoundary` of the image and `ScalarHeapReady` at the
placed memory, and every closed call of the callee is matched by the call of its generated function
on the entries of the C arguments at the parameters that are not void, which returns a related
value, for all programs.

`Closing.Input.coveredJumpsModuleRefines` gives that claim, as
`CoveredScalarJoinsPresentEntryRefines`, at the certify input header for a callee of any covered
module with distinct names. `Closing.Input.coveredJumpsPresentEntryRefines`
and `Closing.Input.coveredJumpsEntryRefines` give the claims `CoveredScalarJoinsPresentEntryRefines`
and (without a void parameter, through `Closing.Input.coveredScalarJoinsEntryRefines_of_present`)
`CoveredScalarJoinsEntryRefines` of the one-declaration module of an input whose callee is emitted
with the join points of its body.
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
**A checked body that jumps to its join points returns at the top level on placed arguments under
a further entry premise (claim level 1, all programs).** For a callee `top` of a covered module
whose body passes `checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry … ownedAt roomAt 0
… cost …` at its owned parameters with no selected arm and no enclosing join point (`checked`;
with the facts that a tagged box needs, `TaggedBoxFacts`, when `boxes = true`: `boxFacts`), with the
premises of `CoveredModule.jumpsReturning_of_checked` other than `noCalls`, and a further entry
premise `further` that survives the steps outside the covered bodies (`keeps`), gives
`ScalarHeapReady` when `scalarReads = true` (`scalarReady`) and holds at the entry state of the
source arguments in every world extending a world of `ScalarHeapReady` at the source state of the
image (`entryFurther`): some world carries the `HeapBoundary` of the image at `headroom + cost` and
`ScalarHeapReady`, and every closed call of `top` on the source arguments is matched by the call of
its generated function, which returns a related value. It is
`CoveredTopFacts.jumpsReturning_of_imageArgumentsWith` with its premise `ready` from
`CoveredJumpsReadyAt.of_checkShapedOnAt`, whose entry facts are `JoinsFact.of_imageArguments` and
`FieldShapes.of_imageArguments`.
-/
theorem CoveredModule.jumpsReturning_of_checkedWith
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
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {scalarReads : Bool}
    {further : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps :
      ∀ {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {root : Option LexicalRoot},
        CoveredJumpsKeeps program runtime
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          ids.release.projection top.directContext top.lowered targetLocals root signatures
          scalarReads further)
    (scalarReady :
      scalarReads = true →
        ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
          {memory : Memory.State},
          further allocation state memory → ScalarHeapReady allocation state memory)
    {resetCalls resetEntry : Bool}
    (callLaws : CoveredScalarCallLaws primitives resetCalls P signatures)
    (deleteHeader :
      resetEntry = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    {boxes : Bool} (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry top.directContext call ownedAt
        roomAt 0
        shaped fieldLayoutsOf true [] fuel cost layoutsOf
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId))) [] top.code = true)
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
    (entryFurther :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList inputs.sources
            (Source.Model.enter inputs.image.source) = some entryState →
        ∀ (reserved : Block → Prop) (allocation entryAllocation : BlockAllocation)
          (memory entryMemory : Memory.State),
          ScalarHeapReady allocation inputs.image.source memory →
          AllocationStateRelation ids.release.projection reserved allocation inputs.image.source
            memory →
          allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
          further entryAllocation entryState entryMemory)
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
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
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
  exact CoveredTopFacts.jumpsReturning_of_imageArgumentsWith
    (extra := fun state =>
      (CoveredFact []
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact top.directContext primitives []
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) layoutsOf [] state) ∧
        FieldShapes fieldLayoutsOf state)
    ⟨module, baseContext_eq, layer, unique, notPrimitive,
      ⟨runtimeFacts, lets.1, lets.2.1, lets.2.2.1, header, constructors.1, constructors.2.2.1,
        objectSetHeader, setters⟩,
      decrementRefinement, argumentsEnvironment, constructors.2.2.2.2, structural, callLaws⟩
    keeps scalarReady
    (CoveredJumpsReadyAt.of_checkShapedOnAt runtimeFacts.includes
      (decrementRefinement_withCall decrementRefinement
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave))
      runtimeFacts.incrementHeader runtimeFacts.decrementHeader
      ⟨lets.1, lets.2.1, lets.2.2.1, ⟨lets.2.2.2.1.box, lets.2.2.2.1.unbox⟩, lets.2.2.2.2⟩
      ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls 0 deleteHeader
      (fun allowed => (boxFacts allowed).withCall
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave)) (whole := true)
      (fun _ held =>
        have joined := (held.2.1 held.1).scalarJoinsFact
        ⟨⟨joined.covered, joined.tagged, joined.shapes, fun _ member => by simp at member⟩,
          held.2.2⟩)
      top.returnTypesReady checked)
    inputs initialMemory room typed
    (fun _ binding =>
      ⟨fun covered =>
        JoinsFact.of_imageArguments inputs top.parametersNodup top.parameterTypes typed fits
          fieldsFit argumentShapes binding covered,
        FieldShapes.of_imageArguments inputs top.parametersNodup argumentFields binding⟩)
    entryFurther unshared casted

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A checked body that jumps to its join points returns at the top level on placed arguments, with
calls when it reads no scalar field (claim level 1, all programs).** For a callee `top` of a covered
module whose body passes `checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry … ownedAt
roomAt 0 … cost …` at its owned parameters with no selected arm and no enclosing join point
(`checked`), where no name has a signature when the body may read scalar fields (`noCalls`, at
`scalarReads = true`), with the other premises of `CoveredModule.jumpsReturning_of_checkedWith`:
some world carries the `HeapBoundary` of the image at `headroom + cost` and `ScalarHeapReady`, and
every closed call of `top` on the source arguments is matched by the call of its generated function,
which returns a related value. At `scalarReads = true` it is
`CoveredModule.jumpsReturning_of_checkedWith` at the further entry premise `ScalarHeapReady`, which
`CoveredJumpsKeeps.scalarHeap` keeps and `ScalarHeapReady.of_bindParams` gives at the entry; at
`scalarReads = false`, at the trivial further entry premise (`CoveredJumpsKeeps.trivial`), at any
signatures, so the body may call the members of its module through `call`.
-/
theorem CoveredModule.jumpsReturning_of_checkedAt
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
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {scalarReads : Bool} (noCalls : scalarReads = true → ∀ name, signatures name = none)
    {resetCalls resetEntry : Bool}
    (callLaws : CoveredScalarCallLaws primitives resetCalls P signatures)
    (deleteHeader :
      resetEntry = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    {boxes : Bool} (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry top.directContext call ownedAt
        roomAt 0 shaped fieldLayoutsOf true [] fuel cost layoutsOf
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId))) [] top.code = true)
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
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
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
  cases scalarReads with
  | false =>
    exact module.jumpsReturning_of_checkedWith (scalarReads := false) top baseContext_eq layer
      unique notPrimitive runtimeFacts decrementRefinement lets literals constructors
      argumentsEnvironment structural CoveredJumpsKeeps.trivial nofun callLaws deleteHeader
      boxFacts calls checked inputs initialMemory room typed fits fieldsFit argumentShapes
      argumentFields (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) unshared casted
  | true =>
    exact module.jumpsReturning_of_checkedWith (scalarReads := true) top baseContext_eq layer
      unique notPrimitive runtimeFacts decrementRefinement lets literals constructors
      argumentsEnvironment structural (CoveredJumpsKeeps.scalarHeap (noCalls rfl)) (fun _ => id)
      callLaws deleteHeader boxFacts calls checked inputs initialMemory room typed fits fieldsFit
      argumentShapes argumentFields
      (fun _ binding _ _ _ _ _ scalarHeap relation extension preservation =>
        ScalarHeapReady.of_bindParams scalarHeap relation binding extension preservation)
      unshared casted

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A checked body that jumps to its join points returns at the top level on placed arguments (claim
level 1, all programs).** For a callee `top` of a covered module where no name has a signature
(`noCalls`), whose body passes `checkShapedJumpsOnAt boxes true resetCalls resetEntry … ownedAt
roomAt 0 … cost …` at its owned parameters with no selected arm and no enclosing join point
(`checked`; with the facts that a tagged box needs, `TaggedBoxFacts`, when `boxes = true`:
`boxFacts`), where every parameter with field layouts in `fieldLayoutsOf` is placed on an object
whose listed fields have those constructor layouts (`argumentFields`), where the runtime header
declares `lean_del_object` when `resetEntry = true` (`deleteHeader`), with the call laws `callLaws`
and the header premises of `CoveredModule.scalarJoinsReturning_of_checkedWithAt`: some world carries
the `HeapBoundary` of the image at `headroom + cost` and `ScalarHeapReady`, and every closed call of
`top` on the source arguments is matched by the call of its generated function, which returns a
related value. It is `CoveredModule.jumpsReturning_of_checkedAt` at `scalarReads = true`.
-/
theorem CoveredModule.jumpsReturning_of_checked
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
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    (noCalls : ∀ name, signatures name = none)
    {resetCalls resetEntry : Bool}
    (callLaws : CoveredScalarCallLaws primitives resetCalls P signatures)
    (deleteHeader :
      resetEntry = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    {boxes : Bool} (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked top.directContext top.lowered.function signatures call)
    {cost fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes true resetCalls resetEntry top.directContext call ownedAt roomAt 0
        shaped fieldLayoutsOf true [] fuel cost layoutsOf
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId))) [] top.code = true)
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
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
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
  module.jumpsReturning_of_checkedAt top baseContext_eq layer unique notPrimitive runtimeFacts
    decrementRefinement lets literals constructors argumentsEnvironment structural
    (fun _ => noCalls) callLaws deleteHeader boxFacts calls checked inputs initialMemory room typed
    fits fieldsFit argumentShapes argumentFields unshared casted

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
**The covered claim from the arguments its C function takes is the covered claim, without a void
parameter, for all programs.** For a declaration none of whose parameters is void (`nonvoid`), the
claim `CoveredScalarJoinsPresentEntryRefines` gives `CoveredScalarJoinsEntryRefines` at the same
function, cost and shapes: the C function takes all the arguments (`nonvoidEntries_of_nonvoid`).
-/
theorem coveredScalarJoinsEntryRefines_of_present {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {P : List (Decl .impure)} {declaration : Decl .impure}
    {function : Clight.Function} {cost : Nat}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false)
    (claim :
      CoveredScalarJoinsPresentEntryRefines program runtime projectionIds primitives P declaration
        function cost layoutsOf fieldLayoutsOf) :
    CoveredScalarJoinsEntryRefines program runtime projectionIds primitives P declaration function
      cost layoutsOf fieldLayoutsOf := by
  have keep : ∀ {α : Type}, (nonvoidEntries declaration.params.toList : List α → List α) =
      nonvoidEntries [] :=
    funext fun _ => nonvoidEntries_of_nonvoid nonvoid
  rw [CoveredScalarJoinsPresentEntryRefines, CoveredScalarJoinsEntryRefinesAt, keep (α := Value)]
    at claim
  exact claim

/--
**A body that jumps to its join points has the covered claim at the certify input header.** For an
input evaluated with the inline-closure header (`inline`), a covered module `P` with distinct names
(`nodup`), a joined callee in `P` with the base context of the input, a member of the function
section with a non-boxed entry, whose body passes `checkShapedJumpsOnAt boxes scalarReads
resetCalls resetEntry` with the call check `call` at its owned parameters with no selected arm and
no enclosing join point (`checked`), where no name has a signature when the body may read scalar
fields (`noCalls`, at `scalarReads = true`), and whose name no modeled extern takes: the
declaration of the callee has the claim `CoveredScalarJoinsPresentEntryRefines` at its function,
cost `budget` and the shapes `layoutsOf` and `fieldLayoutsOf` in `P`, the conclusion of
`CoveredModule.jumpsReturning_of_checkedAt` at the generated-main projection identifiers, with
every runtime fact discharged at that header (`inlineHeaderFacts`), the facts that a tagged box
needs (`inlineTaggedBoxFacts`), the deletion header of the build, the image laws of the closed calls
`Source.Model.prims_closeCallsAt_callImages` and their frame law `CallContract.around` at
`Source.Model.prims_closeCallsAt_frameOut`.
-/
theorem coveredJumpsModuleRefines (input : Input) (inline : input.inlineClosure = true)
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
    {scalarReads : Bool} (noCalls : scalarReads = true → ∀ name, signatures name = none)
    {boxes resetCalls resetEntry : Bool}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes scalarReads resetCalls resetEntry callee.directContext call
        ownedAt roomAt 0 shaped fieldLayoutsOf true [] fuel budget layoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) [] callee.code = true)
    (notExtern : callee.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P callee.declaration
      callee.lowered.function budget layoutsOf fieldLayoutsOf := by
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  obtain ⟨ids, projection, includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩,
      lets, literals, constructors, certificate, objectLayout, namesNodup, ⟨tagHeader⟩⟩ :=
    inlineHeaderFacts input inline P
  have module' :
      CoveredModule ids.release.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures :=
    projection ▸ module
  rw [projection]
  exact module'.jumpsReturning_of_checkedAt callee baseContext_eq
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (fun _ inP named => Source.eq_of_mem_of_name_eq nodup inP mem named)
    (fun _ _ _ _ primitive => notExtern (Source.Model.Prim.mem_primNames primitive))
    ⟨includes, incrementHeader, decrementHeader, certificate, objectLayout, namesNodup, tagHeader,
      GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline)⟩
    decrementRefinement lets literals constructors
    ⟨module.input_eq, by rw [callee.context_eq, baseContext_eq], callee.functionNames⟩
    (.ofCertifiedPresent
      (root := ⟨callee.declaration.params.toList.filter fun parameter =>
        !parameter.type.isVoid, callee.code⟩)
      input.valid.translationUnit.envelope.functionSection member notBoxed rfl)
    noCalls
    ⟨fun _ _ _ _ _ _ run =>
      Source.Model.prims_closeCallsAt_callImages (GlobalInfo.ofDecls P) P 3 run,
      fun _ => CertiLean.Runtime.CallContract.around module'.coveredCallRuns.contract
        (Source.Model.prims_closeCallsAt_frameOut (GlobalInfo.ofDecls P) P)⟩
    (fun _ => GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (DeleteHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
      (input.inlineHeader_build_eq inline))
    (fun _ => input.inlineTaggedBoxFacts inline P) calls checked inputs initialMemory room typed
    fits fieldsFit argumentShapes argumentFields unshared casted

/--
**A call-free body that jumps to its join points has the covered claim from the arguments its C
function takes, for all programs.** For an input evaluated with the inline-closure header whose
body is of the line route with join points (`ready`) and whose entry takes its arguments unboxed
(`unboxed`), whose body passes `checkShapedJumpsOnAt boxes true resetCalls resetEntry` with the call
check that accepts no call at its owned parameters, no selected arm and no enclosing join point
(`checked`): the declaration of the input has the claim `CoveredScalarJoinsPresentEntryRefines` at
its function, cost `budget` and the shapes `layoutsOf` and `fieldLayoutsOf`, in the module of that
one declaration. It is `coveredJumpsModuleRefines` at the joined callee
`JoinLineCalleeReady.joinedCallee` of the input and the module of that one declaration with no
signatures (`noneCoveredModule`).
-/
theorem coveredJumpsPresentEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    {boxes resetCalls resetEntry : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes true resetCalls resetEntry input.directContext (fun _ _ => none)
        ownedAt roomAt 0 shaped fieldLayoutsOf true [] fuel budget layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf fieldLayoutsOf := by
  haveI := input.sameInput_headerProgram inline
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  exact input.coveredJumpsModuleRefines inline (input.noneCoveredModule inline _) (by simp) callee
    rfl (List.mem_singleton_self _) (callee.sectionMember input.declaration_mem rfl)
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1) (fun _ _ => rfl)
    CoveredCallsChecked.none checked notExtern

/--
**A call-free body that jumps to its join points has the covered claim, for all programs.** As
`coveredJumpsPresentEntryRefines`, for an input without a void parameter (`nonvoid`): the
declaration of the input has the claim `CoveredScalarJoinsEntryRefines` at its function, cost
`budget` and the shapes `layoutsOf` and `fieldLayoutsOf`, in the module of that one declaration
(`coveredScalarJoinsEntryRefines_of_present`).
-/
theorem coveredJumpsEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {boxes resetCalls resetEntry : Bool} {fuel budget : Nat}
    {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes true resetCalls resetEntry input.directContext (fun _ _ => none)
        ownedAt roomAt 0 shaped fieldLayoutsOf true [] fuel budget layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] input.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget layoutsOf fieldLayoutsOf :=
  coveredScalarJoinsEntryRefines_of_present (nonvoid_of_nonvoidCheck nonvoid)
    (input.coveredJumpsPresentEntryRefines inline ready unboxed checked notExtern)

end Closing.Input

end CertiLean.EndToEnd
