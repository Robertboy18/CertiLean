/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTagAt
import CertiLean.Contract.Concrete.Closure.Restart

/-!
# The call of a self tail callee certified by the closure cases

`ClosureCasesReadyOn.closureCountedCallRunWith` turns a body certified by `ClosureCasesReadyOn` with
no self tail call into the call of its generated function. This module does the same for a self
tail callee, whose body is certified by `ClosureCasesReadyOn … true …` (self tail calls allowed):

* `ClosureCasesReadyOn.closureCountedCallRunTails`: for a self tail callee `f` whose body is
  certified on the owned locals of the parameters that `keep` selects and no borrowed, tagged,
  shared or kinded local, every terminating run of the body under the closed calls of the module
  `[f.callee.declaration]`, from a caller state whose counts are in their range, with
  `ArgumentsReady` kept arguments and the spines of `spines`, is a `CountedClightCallRunAbove` of
  the generated function from headroom 0 to headroom 0 at the closure blocks of `code`.

The self tail calls of the top run restart the body at `_start` with the runs of
`ClosureCasesReadyOn.startRunsAtExits` at the closed calls of the module.

All results hold for every program, runtime, module, primitives, code map and certificate.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace ClosureCasesReadyOn

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {code : Name → Value}

/-- Run the initial iteration with the same path invariant as its restarts. -/
theorem tailPathCalls {wide : Bool} (exits : Bool)
    (checkedProgramInput : program.input = certified.program)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (f : SelfTailCallee program runtime)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {g : Name}, g ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction f.callee.directContext LP64ClightContext.context g info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code g = .pointer block Offset.zero)
    (keep : Param .impure → Bool) {applies : Bool} {spines : List (FVarId × List Nat)}
    (safe : wide = true → narrowSwitches spines f.callee.code = true)
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions f.callee
        paps applies [] true spines (fun _ => none)
        ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
        f.callee.code (fun _ _ _ _ => True) exits)
    {base : Source.CallRel (Runtime.model primitives)}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ base f.callee.declaration.name arguments state finalState result)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep f.callee.declaration.params.toList arguments) state true)
    (spined : ParameterPaths wide spines state f.callee.declaration.params.toList arguments)
    (fitsEntry : CountsFit 0 state)
    (typed : ParametersTyped f.callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) f.callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec
        (Source.withCall (Runtime.model primitives)
          (Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
            Source.Model.enter Source.Model.leave))
        .empty entryState f.callee.code (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds f.callee.lowered.function
      (GeneratedValueType · f.callee.declaration.type) 0 0
      (nonvoidEntries f.callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have knot := startPathRuns exits checkedProgramInput applications resultsObjects f
    baseContext_eq codePointers keep safe ready primitiveCalls
  have boundAt :
      bindParams
          (Runtime.model
            { primitives with
              call := Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration]
                base Source.Model.enter Source.Model.leave })
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
        Source.Model.enter Source.Model.leave) _ _ _).trans bound
  exact CountedClightCallRunAboveTo.of_closureCountedRecursiveAt f.callee above
    (primitives :=
      { primitives with
        call := Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave })
    (fun entryLocals allocated rootAllocation reserved rootMemory =>
      ClosureCasesReadyOn.pathExits (wide := wide)
        (safe := fun h => ⟨safe h, rfl⟩)
        (R := Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave)
        checkedProgramInput resultsObjects baseContext_eq codePointers ready
        f.callee.returnTypesReady (closures := true) (fun _ => rfl) allocated (extra := [])
        applications
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun nonempty => absurd rfl nonempty)
        (relation := fun continuation =>
          ResultRelationAt
            (WithCounts 0 fun allocation state memory =>
              EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
            program runtime
            { primitives with
              call := Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration]
                base Source.Model.enter Source.Model.leave }
            projectionIds continuation entryLocals rootAllocation)
        (fun untailed => nomatch untailed)
        (fun fvarId _ _ returnReady => ClosureCountedRecursiveWith.returnAt fvarId returnReady)
        (fun _ => by
          intro owned borrowed tagged shared closures declaration next site
            executionContinuation passed moved
          exact f.restartAt_of_callsPre
            (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0))
              (EmbeddedClosureHeapRelation.keepsJumpUp code))
            (fun _ _ _ held =>
              ⟨held _ List.mem_cons_self,
                held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
            (P := [f.callee.declaration]) (signature := ⟨fun _ _ => none, fun _ => none⟩)
            (frameType := default) (returnType := f.callee.declaration.type)
            (pre := fun _ arguments state =>
              CertiLean.Runtime.ArgumentsReady
                  (keptArguments keep f.callee.declaration.params.toList arguments) state true ∧
                ParameterPaths wide spines state f.callee.declaration.params.toList arguments)
            (fun name arguments state finalState result call holds =>
              knot name arguments state finalState result call reserved rootMemory holds.1
                holds.2)
            (fun _ _ _ _ _ _ _ _ _ _ =>
              Simulation.Concrete.Heap.ParametersShaped.unclaimed _ _ _ fun _ _ => rfl)
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            site.argumentArray declaration.fvarId
            (fun _ _ _ values held evaluated =>
              have siteFact := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
              ⟨CertiLean.Runtime.ArgumentsReady.closures_true (closures := closures)
                  ⟨CertiLean.Runtime.ReleaseReady.sub siteFact.1.1.1 fun value =>
                      Nat.le_trans ((keptArguments_sublist keep _ values).count_le value)
                        (count_le_of_movedArguments
                          (rt := CertiLean.Runtime.model
                            { primitives with
                              call := Source.closedCall (rt := Runtime.model primitives)
                                [f.callee.declaration] base Source.Model.enter
                                Source.Model.leave })
                          (inst := (instBEqOfDecidableEq : BEq CertiLean.Runtime.Value))
                          evaluated moved value),
                    siteFact.1.1.2.1, siteFact.1.1.2.2.1, siteFact.1.1.2.2.2.1⟩,
                ParameterPaths.of_spinesPassed siteFact.2.2.2.2.2 evaluated passed⟩)))
    boundAt
    (SourceStateTyped.of_bindParams f.callee.parameterTypes typed
      (SourceStateTyped.enter f.callee.directContext state) boundAt)
    ⟨⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep f.parameterNamesNodup bound
          (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fitsEntry.of_heap_eq (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩,
      (fun _ member => nomatch member), (fun _ member => nomatch member),
      (fun _ _ member => nomatch member), KindedBounded.nil,
      LivePaths.of_enter f.parameterNamesNodup spined bound⟩
    execution

section

variable (exits : Bool) (checkedProgramInput : program.input = certified.program)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (f : SelfTailCallee program runtime)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary) {paps : List Name}
    (codePointers :
      ∀ {g : Name}, g ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction f.callee.directContext LP64ClightContext.context g info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code g = .pointer block Offset.zero) (keep : Param .impure → Bool) {applies : Bool}
    {spines : List (FVarId × List Nat)}

include checkedProgramInput applications resultsObjects f baseContext_eq paps codePointers keep
    applies spines

/--
**The counted call of a self tail callee certified by the closure cases, to the closure blocks
(compiler IR → C refinement).** Under the premises of `ClosureCasesReadyOn.startRunsAtExits` (the body of
the self tail callee `f` certified by `ClosureCasesReadyOn … paps applies [] true spines` on the
owned locals of the parameters that `keep` selects and no borrowed, tagged or shared local), every
terminating run of the body under the closed calls of the module `[f.callee.declaration]` over
`base`, entered with arguments of the parameter types bound in the frame
`Source.Model.enter state`, from a state whose counts are in their range (`fitsEntry`), where the
kept arguments are `ArgumentsReady` with closures (`entry`) and the arguments have the spines of
`spines` (`spined`), to `result` in `bodyState`, is a `CountedClightCallRunAbove` of
`f.callee.lowered.function` from headroom 0 to headroom 0 at the closure heap relation at `code`,
from the caller worlds of every `above`, from `state` to `Source.Model.leave state bodyState` with
`result`.

It is `CountedClightCallRunAboveTo.of_closureCountedRecursiveAt` of
`ClosureCasesReadyOn.closureCountedRecursiveAt` under the closed calls, whose returns are
`ClosureCountedRecursiveWith.returnAt` and whose self tail calls restart by
`SelfTailCallee.restartAt_of_callsPre` with the runs of `ClosureCasesReadyOn.startRunsAtExits`.
For every program.
-/
theorem closureCountedCallRunTailsExits
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions f.callee
        paps applies [] true spines (fun _ => none)
        ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
        f.callee.code (fun _ _ _ _ => True) exits)
    {base : Source.CallRel (Runtime.model primitives)}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ base f.callee.declaration.name arguments state finalState result)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep f.callee.declaration.params.toList arguments) state true)
    (spined : ParametersSpines spines state f.callee.declaration.params.toList arguments)
    (fitsEntry : CountsFit 0 state)
    (typed : ParametersTyped f.callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) f.callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec
        (Source.withCall (Runtime.model primitives)
          (Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
            Source.Model.enter Source.Model.leave))
        .empty entryState f.callee.code (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds f.callee.lowered.function
      (GeneratedValueType · f.callee.declaration.type) 0 0
      (nonvoidEntries f.callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  tailPathCalls (wide := false) exits checkedProgramInput applications resultsObjects f
    baseContext_eq codePointers keep (fun h => nomatch h) ready primitiveCalls above entry
    spined fitsEntry typed bound execution

/-- Specialize the loop simulation to the original return rules. -/
theorem closureCountedCallRunTails :
    type_of% (closureCountedCallRunTailsExits (applies := applies) (spines := spines)
        (functions := functions) (P := P) false checkedProgramInput applications resultsObjects f
        baseContext_eq codePointers keep) :=
  closureCountedCallRunTailsExits (applies := applies) (spines := spines)
    (functions := functions) (P := P) false checkedProgramInput applications resultsObjects f
    baseContext_eq codePointers keep

end

end ClosureCasesReadyOn

end CertiLean.CompCert.V318.Concrete.Runtime
