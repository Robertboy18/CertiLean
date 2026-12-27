/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.OwnedInitial
public import CertiLean.EndToEnd.Closing.Closure.PathCalls

/-! # Field paths for entries with closure applications in the leaves -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement
namespace Closing

/-- Use the closed module for calls at the leaves and check the field paths in the switches. -/
theorem straightPaths
    {spines : List (FVarId × List Nat)} {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation →
        CertiLean.Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep tagged : Param .impure → Bool)
    (paramsNodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (safe : narrowSwitches spines body = true)
    {paps : List Name}
    (leaf :
      ClosureOwnedBodiesReturn input.programCertificate program runtime projectionIds P
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) functions
        code paps
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave)
        after)
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds P
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions callee paps false [] false spines (fun _ => none)
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
            ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
            [] callee.code
            (after callee) ∧
            ∀ {f : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModulePathRuns true program runtime projectionIds globals P function
      declaration body code keep tagged (fun _ => false) spines 0 true applyClosure := by
  intro arguments state entryState result bodyState ready fits tags _ paths typed
    bound execution
  obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, bodyReady, codePointers⟩ := entry
  have code_eq : callee.code = body := by
    have calleeValue := callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  obtain ⟨reads, heap_eq, -, -⟩ := keptArguments_of_bindParams tagged paramsNodup bound
  let closed := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P
  apply CountedClightCallRunAbove.clightCallRunAt
  exact CountedClightCallRunAboveTo.of_closureCountedRecursiveAt callee
    (primitives := closed) (projectionIds := projectionIds) (code := code)
    (fun _ _ _ => True)
    (fun locals allocated root _ _ =>
      ClosureCasesReadyOn.pathExits (wide := true) (closures := true) (R := closed.call)
        checkedProgramInput resultsObjects baseContext_eq (fun _ => codePointers) bodyReady
        callee.returnTypesReady
        (fun _ => rfl) allocated (extra := []) applications
        (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun _ h => nomatch h) (fun h => absurd rfl h)
        (relation := fun cont =>
          ResultRelationAt
            (WithCounts 0 fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            program runtime closed projectionIds cont locals root)
        (fun _ => leaf callee baseContext_eq codePointers)
        (fun x _ _ ret => LocatedEntryRelation.countedReturnRecursiveAt
          (EmbeddedClosureHeapRelation.tieKeeps projectionIds code) x ret (Nat.le_refl 0))
        (fun h => nomatch h) (safe := fun _ => ⟨safe, rfl⟩))
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep paramsNodup bound
          (ready.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fits.of_heap_eq (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩,
      fun _ member v read =>
        ObjectTagDiscriminant.of_heap_eq (state := state) heap_eq
          (tags v (reads ▸ List.mem_filterMap.mpr ⟨_, member, read⟩)),
      by simp [CertiLean.Runtime.SharedValues],
      (fun h => nomatch h), KindedBounded.nil, LivePaths.of_enter paramsNodup paths bound⟩ execution

/-- A closure entry without direct module calls uses the pointed relation for
its leaves. The function and every partial application keep their checked code map. -/
theorem Input.CalleeEntryReady.headerStraight {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (inline : input.inlineClosure = true)
    {globals : GlobalInfo} (keep tagged : Param .impure → Bool)
    {paps : List Name} (spines : List (FVarId × List Nat))
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (callees :
      CalleesRun (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection []
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (fun _ => none)
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps false [] false spines (fun _ => none)
        ((input.declaration.params.toList.filter keep).map Param.fvarId) []
        ((input.declaration.params.toList.filter tagged).map Param.fvarId)
        [] input.code
        (PointedClosureRelation (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline))
          (ready.callee body (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).directContext))
    (safe : narrowSwitches spines input.code = true) :
    ModulePathRuns true (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals []
      input.function input.declaration input.code code keep tagged (fun _ => false)
      spines 0 true (MatchedApplyClosure call) := by
  refine straightPaths (input := input) (functions := fun _ => none) (paps := paps)
    (after := fun callee => PointedClosureRelation _ _ callee.directContext)
    rfl (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results)
    keep tagged ready.parametersNodup safe ?_
    ⟨ready.callee body _ _, rfl, rfl, rfl, bodyReady, pointers⟩ ready.value
  exact ClosureOwnedBodiesReturn.pointed rfl (fun _ _ _ _ _ _ _ h => nomatch h)
    (fun _ _ _ _ _ _ _ h => nomatch h) (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) (fun _ _ _ _ _ h => h)

end Closing
end CertiLean.EndToEnd
