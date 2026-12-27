/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Covered.JoinsPresentWrapper
public import CertiLean.EndToEnd.Closing.Covered.Jumps

/-!
# The covered wrapper of a body that jumps to its join points

A wrapper `let y := f xs; return y` whose member `f` is a call-free body that jumps to its join
points (scalar field reads, user join points, jumps to them, and reset blocks whose reuse and
delete bodies jump to them, `checkShapedJumpsOnAt`) has the covered claim in the module of the
member and the wrapper. The wrapper part is the one of a joins member,
`Closing.Input.wrapperPresentRefinesOfRun_of_check`; the runs of the member are
`CoveredTopFacts.jumpsCallReturn` at the covered facts of the member, from the caller's frame and
no headroom, with the entry facts `JoinsFact.callEntry` and `FieldShapes.callEntry` of the
argument facts `presentArgumentFacts`. Every theorem holds for all programs.
-/

@[expose] public section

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

namespace Closing.Input

/-- **The covered claim of a wrapper of a body that jumps to its join points, at the inline-closure
header, for all programs.** The input `input` is a wrapper whose generated callee `top`
(`declaration_eq`) has a body that passes `checkJoinsWrapper` with the call check
`BodyModule.coveredPresentCallAt` of the call table `wrapperModule`, which gives the name of the
member its function (`functions_eq`), over the member alone, the owned and the borrowed parameters
of `top`, and the layouts checks `joinsLayoutsLinkedPresent` of the member's parameters at
`layoutsOf` and `layoutsTop` and at the field layouts `fieldLayoutsOf` and `fieldLayoutsTop`; the
member `joinsMember` has a joined callee `member` with its declaration and the base context of the
input, in the function section with a non-boxed entry, whose body passes `checkShapedJumpsOnAt
boxes true resetCalls resetEntry` with the call check that accepts no call at its owned parameters,
no selected arm and no enclosing join point, within `budget`. Then the wrapper has the claim
`CoveredJoinsPresentEntryRefines` at `budget`, `layoutsTop` and `fieldLayoutsTop` in the module of
the member and the input: `wrapperPresentRefinesOfRun_of_check`, whose runs of the member are
`CoveredTopFacts.jumpsCallReturn` at no headroom and the caller's frame, at the covered facts of the
member in the module with no signatures (`noneCoveredModule`), the header facts
`inlineHeaderFacts`, the facts that a tagged box needs at that header (`inlineTaggedBoxFacts`) and
the deletion header of the build, with its premise `ready` from
`CoveredJumpsReadyAt.of_checkShapedOnAt`, as a run above the caller
(`CountedClightCallReturnAt.callRunAboveTo`). -/
theorem coveredJumpsWrapperPresentRefines (input : Input) (inline : input.inlineClosure = true)
    (joinsMember : Input)
    (member : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (memberDeclaration : member.declaration = joinsMember.declaration)
    (memberBase : member.baseContext = input.resolved.context input.runtime)
    (memberSection :
      EmittedFunctionSectionMember input.resolved input.runtime member.declaration
        member.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < member.declaration.params.size ∧
        memberSection.info.boxedName = true))
    {boxes resetCalls resetEntry : Bool} {memberFuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (memberChecked :
      checkShapedJumpsOnAt boxes true resetCalls resetEntry member.directContext (fun _ _ => none)
        ownedAt roomAt 0 shaped fieldLayoutsOf true [] memberFuel budget layoutsOf
        (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
          (member.declaration.params.toList.map (·.fvarId))) [] member.code = true)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (declaration_eq : top.declaration = input.declaration)
    {wrapperFunctions : Name → Option Clight.Function}
    (wrapperModule : BodyModule (input.headerProgram inline) wrapperFunctions)
    (costs : Name → Nat)
    (functions_eq : wrapperFunctions member.declaration.name = some member.lowered.function)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (wrapperChecked :
      checkJoinsWrapper
        (wrapperModule.coveredPresentCallAt [member.declaration] top.directContext
          top.lowered.function costs)
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        (fun ids =>
          joinsLayoutsLinkedPresent member.declaration.params.toList layoutsOf layoutsTop ids &&
            joinsLayoutsLinkedPresent member.declaration.params.toList fieldLayoutsOf
              fieldLayoutsTop ids)
        top.code ((top.declaration.params.toList.filter (·.borrow)).map (·.fvarId)) = true)
    (notExtern : ∀ x ∈ [joinsMember, input], x.declaration.name ∉ Source.primNames)
    (nodup : ([joinsMember, input].map (·.declaration.name)).Nodup)
    (distinct : ∀ x ∈ [joinsMember, input],
      (x.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration]))
      [joinsMember.declaration, input.declaration]
      top.declaration top.lowered.function budget layoutsTop fieldLayoutsTop := by
  haveI := input.sameInput_headerProgram inline
  have nodupP : ([joinsMember.declaration, input.declaration].map (·.name)).Nodup := nodup
  have memberMem : member.declaration ∈ [joinsMember.declaration, input.declaration] := by
    rw [memberDeclaration]; exact List.mem_cons_self ..
  have memberExtern : member.declaration.name ∉ Source.primNames := by
    rw [memberDeclaration]; exact notExtern joinsMember (List.mem_cons_self ..)
  obtain ⟨ids, projection, includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩,
      lets, literals, constructors, certificate, objectLayout, namesNodup, ⟨tagHeader⟩⟩ :=
    inlineHeaderFacts input inline [joinsMember.declaration, input.declaration]
  have directContext_eq :
      member.directContext = {
        input.resolved.context input.runtime with
        currentFunction := member.declaration.name
        currentParameters := member.declaration.params } := by
    rw [member.context_eq, memberBase]
  obtain ⟨header⟩ := lets.2.2.2.2
  obtain ⟨objectSetHeader⟩ := constructors.2.1
  obtain ⟨setters⟩ := constructors.2.2.2.1
  have module := input.noneCoveredModule inline [joinsMember.declaration, input.declaration]
  have module' :
      CoveredModule ids.release.projection
        (Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration]))
        [joinsMember.declaration, input.declaration]
        (fun _ => none : Name → Option (CountedSignature input.programCertificate
          (input.headerProgram inline) (input.headerRuntime inline))) :=
    projection ▸ module
  have runtimeFacts : CoveredScalarRuntimeFacts (input.headerProgram inline)
      (input.headerRuntime inline) input.header ids :=
    ⟨includes, incrementHeader, decrementHeader, certificate, objectLayout, namesNodup, tagHeader,
      GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline)⟩
  have facts : CoveredTopFacts [joinsMember.declaration, input.declaration] member ids
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration]))
      (fun _ => none) resetCalls :=
    ⟨module', memberBase,
      ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
        (DataRuntimeIncludes.dataRuntime _ _ _).isScalar,
      fun _ inP named => Source.eq_of_mem_of_name_eq nodupP inP memberMem named,
      fun _ _ _ _ primitive => memberExtern (Source.Model.Prim.mem_primNames primitive),
      ⟨runtimeFacts, lets.1, lets.2.1, lets.2.2.1, header, constructors.1, constructors.2.2.1,
        objectSetHeader, setters⟩,
      decrementRefinement, ⟨module.input_eq, directContext_eq, member.functionNames⟩,
      constructors.2.2.2.2,
      .ofCertifiedPresent
        (root := ⟨member.declaration.params.toList.filter fun parameter =>
          !parameter.type.isVoid, member.code⟩)
        input.valid.translationUnit.envelope.functionSection memberSection notBoxed rfl,
      ⟨fun _ _ _ _ _ _ run =>
        Source.Model.prims_closeCallsAt_callImages
          (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])
          [joinsMember.declaration, input.declaration] 3 run,
        fun _ => CertiLean.Runtime.CallContract.around module'.coveredCallRuns.contract
          (Source.Model.prims_closeCallsAt_frameOut
            (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])
            [joinsMember.declaration, input.declaration])⟩⟩
  refine wrapperPresentRefinesOfRun_of_check (scalar := true) input inline nodupP top
    (by rw [declaration_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by rw [declaration_eq]
        exact notExtern input (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by rw [declaration_eq]
        exact distinct input (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    wrapperModule costs functions_eq wrapperChecked ?_
  intro arguments name linked fieldsLinked bounded named state finalState values result
    callerFrame holds joins fields evaluation typed entry _ closed
  subst named
  obtain ⟨argumentsTagged, argumentShapes, argumentFields⟩ :=
    presentArgumentFacts linked fieldsLinked joins fields evaluation
  refine ⟨?_, ?_⟩
  · rcases Source.closedCall_cases closed with primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd (Source.Model.Prim.mem_primNames primitive) memberExtern
    · intro _
      rfl
  rw [projection]
  exact CountedClightCallReturnAt.callRunAboveTo (fun _ _ _ _ _ ready => ready rfl)
    (facts.jumpsCallReturn (frame := callerFrame) (headroom := 0)
      (extra := fun state =>
        (CoveredFact callerFrame
            (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) state →
          JoinsFact member.directContext
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])) callerFrame
            (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) layoutsOf [] state) ∧
          FieldShapes fieldLayoutsOf state)
      (fun _ => rfl)
      (by
        rw [Nat.zero_add]
        exact CoveredJumpsReadyAt.of_checkShapedOnAt runtimeFacts.includes
          (decrementRefinement_withCall decrementRefinement
            (Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])))
              [joinsMember.declaration, input.declaration]
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])).call
              Source.Model.enter Source.Model.leave))
          runtimeFacts.incrementHeader runtimeFacts.decrementHeader
          ⟨lets.1, lets.2.1, lets.2.2.1, ⟨lets.2.2.2.1.box, lets.2.2.2.1.unbox⟩, lets.2.2.2.2⟩
          ⟨⟨_, directContext_eq⟩, literals⟩ constructors CoveredCallsChecked.none 0
          (fun _ => GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
            _ _ _ (DeleteHeaderClight.spec _)
            (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index)
              (by decide))
            (input.inlineHeader_build_eq inline))
          (fun _ => (input.inlineTaggedBoxFacts inline
              [joinsMember.declaration, input.declaration]).withCall
            (Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])))
              [joinsMember.declaration, input.declaration]
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls [joinsMember.declaration, input.declaration])).call
              Source.Model.enter Source.Model.leave)) (whole := true)
          (fun _ held =>
            have joined := (held.2.1 held.1).scalarJoinsFact
            ⟨⟨joined.covered, joined.tagged, joined.shapes, fun _ inJoins => by simp at inJoins⟩,
              held.2.2⟩)
          member.returnTypesReady memberChecked)
      closed typed entry holds.2
      (fun _ binding =>
        ⟨fun covered =>
          JoinsFact.callEntry member.parametersNodup member.parameterTypes typed joins.tagged
            argumentsTagged argumentShapes binding covered,
          FieldShapes.callEntry member.parametersNodup argumentFields binding⟩)
      bounded)

end Closing.Input

end CertiLean.EndToEnd
