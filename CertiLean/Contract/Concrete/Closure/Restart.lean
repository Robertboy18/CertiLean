/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Counted.Shaped
import CertiLean.Simulation.Concrete.Closure.ObjTag
import CertiLean.Simulation.Concrete.Closure.Return
import CertiLean.Simulation.Concrete.Jump.Shaped
import CertiLean.Simulation.Concrete.SelfTail.Counted

/-!
# The self tail calls of the closure cases

`ClosureCasesReadyOn.closureCountedRecursiveAt` simulates a body certified by `ClosureCasesReadyOn`
at every result relation, under a premise `restarts` at its self tail calls. This module discharges
that premise by the runs of the calls of the induction over the closed calls of the function:

* `keptArguments_sublist`: the values that the parameters selected by `keep` receive form a sublist
  of the arguments;
* `ClosureCasesReadyOn.startRunsAtExits`: for a self tail callee `f` whose body is certified by
  `ClosureCasesReadyOn … true …` (self tail calls allowed) on the owned locals of the parameters
  that `keep` selects and no borrowed, tagged, shared or kinded local, every closed call of the
  module `[f.callee.declaration]` whose kept arguments are `ArgumentsReady` (with closures) and
  whose arguments have the constructor spines of `spines` (`ParametersSpines`) is a run of the
  lowered body from `_start` (`SelfTailCallee.StartRunsAt`), with the counts (`CountsReady 0`) and
  the closure blocks at the entry and at the return; `ClosureCasesReadyOn.startRunsAt` is its case
  `exits := false`.

The self tail calls restart the body at `_start` (`SelfTailCallee.restartAt_of_callsPre`): the
arguments that a site passes are moved out of the owned locals (`movedArguments`), so their values
are `ArgumentsReady` (`count_le_of_movedArguments`, `ReleaseReady.sub`), and they pass the spine
check (`spinesPassed`), so they have the spines of `spines` (`ParametersSpines.of_spinesPassed`).
The returns close at the result relation of the counts and the closure blocks
(`ClosureCountedRecursiveWith.returnAt`). A restart enters the body again from the counts at the
jump (`CountsReady 0`), which keep the counts in their range (`CountsFit.of_countsReady`).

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

/-- The values that the parameters selected by `keep` receive form a sublist of the arguments. -/
theorem keptArguments_sublist {α : Type} (keep : Param .impure → Bool) :
    ∀ (params : List (Param .impure)) (values : List α),
      (keptArguments keep params values).Sublist values
  | [], values => List.Sublist.refl values
  | _ :: _, [] => List.Sublist.refl []
  | param :: params, value :: values => by
      cases kept : keep param
      · simp only [keptArguments, kept, Bool.false_eq_true, ↓reduceIte]
        exact (keptArguments_sublist keep params values).cons value
      · simp only [keptArguments, kept, ↓reduceIte]
        exact (keptArguments_sublist keep params values).cons_cons value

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

/-- Every restart preserves the tracked arguments. With checked switches
the loop requires only the projected blocks of the initial frame. -/
theorem startPathRuns {wide : Bool} (exits : Bool)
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
        ¬ base f.callee.declaration.name arguments state finalState result) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          CertiLean.Runtime.ArgumentsReady
              (keptArguments keep f.callee.declaration.params.toList arguments) state true →
            ParameterPaths wide spines state f.callee.declaration.params.toList arguments →
            f.StartRunsAt [f.callee.declaration] ⟨fun _ _ => none, fun _ => none⟩
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
              (WithCounts 0 fun allocation state memory =>
                EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
              primitives projectionIds name arguments state finalState result := by
  intro name arguments state finalState result closed reserved rootMemory entry spined
  refine f.startRunsAt_of_restricted (signature := ⟨fun _ _ => none, fun _ => none⟩)
    primitiveCalls
    (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0))
      (EmbeddedClosureHeapRelation.keepsJumpUp code))
    (frameType := default)
    (pre := fun _ arguments state =>
      CertiLean.Runtime.ArgumentsReady
          (keptArguments keep f.callee.declaration.params.toList arguments) state true ∧
        ParameterPaths wide spines state f.callee.declaration.params.toList arguments)
    (invariant := fun source =>
      CertiLean.Runtime.OwnedLocalsReady
          ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] source true ∧
        LivePaths wide spines ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) []
          source)
    (restricted := fun R => R) (fun _ _ _ _ _ _ _ _ _ _ execution => execution)
    (fun _ _ _ _ _ held bound =>
      ⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep f.parameterNamesNodup bound
          (held.1.of_heap_eq rfl rfl),
        LivePaths.of_enter f.parameterNamesNodup held.2 bound⟩)
    (relation := fun R continuation targetLocals rootAllocation =>
      ResultRelationAt
        (WithCounts 0 fun allocation state memory =>
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
        program runtime { primitives with call := R } projectionIds continuation targetLocals
        rootAllocation)
    (fun related => ResultRelationAt.returned_iff.mp related) ?_ name arguments state finalState
    result closed reserved rootMemory ⟨entry, spined⟩
  intro R _ reserved rootMemory runs continuation targetLocals rootAllocation result bodyState
    allocated
  apply LocatedRecursiveWith.of_invariantPremises
  refine (LocatedRecursiveWith.invariant_iff_premise (by simp [invariantPremises])).mpr ?_
  refine LocatedRecursiveWith.of_entryPremises_imp ?_
    ((ClosureCasesReadyOn.pathExits (wide := wide)
        (safe := fun h => ⟨safe h, rfl⟩) (R := R)
        checkedProgramInput resultsObjects baseContext_eq codePointers ready
        f.callee.returnTypesReady (closures := true)
        (fun _ => rfl) allocated (extra := []) applications
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun _ member => nomatch member)
        (fun _ member => nomatch member) (fun nonempty => absurd rfl nonempty)
        (relation := fun continuation =>
          ResultRelationAt
            (WithCounts 0 fun allocation state memory =>
              EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
            program runtime { primitives with call := R } projectionIds continuation targetLocals
            rootAllocation)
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
            (frameType := default) (returnType := f.callee.declaration.type) (calls := R)
            (pre := fun _ arguments state =>
              CertiLean.Runtime.ArgumentsReady
                  (keptArguments keep f.callee.declaration.params.toList arguments) state true ∧
                ParameterPaths wide spines state f.callee.declaration.params.toList arguments)
            runs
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
                          (rt := CertiLean.Runtime.model { primitives with call := R })
                          (inst := (instBEqOfDecidableEq : BEq CertiLean.Runtime.Value))
                          evaluated moved value),
                    siteFact.1.1.2.1, siteFact.1.1.2.2.1, siteFact.1.1.2.2.2.1⟩,
                ParameterPaths.of_spinesPassed siteFact.2.2.2.2.2 evaluated passed⟩))))
  intro allocation sourceState targetMemory held premise member
  have first := held _ List.mem_cons_self
  have second := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.mem_cons] at member
  rcases member with rfl | rfl | rfl | member
  · exact first.1
  · exact ⟨⟨second.1, CountsFit.of_countsReady first.1⟩, (fun _ member => nomatch member),
      (fun _ member => nomatch member), (fun _ _ member => nomatch member), KindedBounded.nil,
      second.2⟩
  · exact first.2
  · exact absurd member List.not_mem_nil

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
**The runs of the closed calls of a self tail callee certified by the closure cases, at every
`exits`.** Let `program` be assembled from `certified` (`checkedProgramInput`), the closure
applications of `primitives` refine the external call of `lean_apply_n` at `code` and headroom 0
(`applications`) and return objects (`resultsObjects`), and `f` a self tail callee emitted in the
context of the function section (`baseContext_eq`), at which `code` maps every function of `paps`
to the block of its emitted C function (`codePointers`), whose body is certified by
`ClosureCasesReadyOn … paps applies [] true spines … exits` on the owned locals of the parameters
that `keep` selects, no borrowed local and no tagged or shared local, and whose name no primitive
call of `base` answers (`primitiveCalls`). Then every closed call of the module
`[f.callee.declaration]` over `base` (`Source.closedCall`), from a state where the arguments of the
parameters that `keep` selects are `ArgumentsReady` with closures and the arguments have the spines
of `spines` (`ParametersSpines`), is in `f.StartRunsAt` at every root frame of the declaration's
type, with the entry premise of the counts at headroom 0 (`CountsReady 0`) and the closure blocks
of `code`.

A restart enters the body again from the counts at the jump (`CountsReady 0`), which give the
counts of the entry in their range (`CountsFit.of_countsReady`). It is
`SelfTailCallee.startRunsAt_of_restricted` at the calls themselves, whose body is
`ClosureCasesReadyOn.closureCountedRecursiveExits` at the result relation `ResultRelationAt` of the
counts and the closure blocks, with its returns by `ClosureCountedRecursiveWith.returnAt` and its
self tail calls by `SelfTailCallee.restartAt_of_callsPre`. For every program.
-/
theorem startRunsAtExits
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions f.callee
        paps applies [] true spines (fun _ => none)
        ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
        f.callee.code (fun _ _ _ _ => True) exits)
    {base : Source.CallRel (Runtime.model primitives)}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ base f.callee.declaration.name arguments state finalState result) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          CertiLean.Runtime.ArgumentsReady
              (keptArguments keep f.callee.declaration.params.toList arguments) state true →
            ParametersSpines spines state f.callee.declaration.params.toList arguments →
            f.StartRunsAt [f.callee.declaration] ⟨fun _ _ => none, fun _ => none⟩
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
              (WithCounts 0 fun allocation state memory =>
                EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
              primitives projectionIds name arguments state finalState result :=
  startPathRuns (wide := false) exits checkedProgramInput applications resultsObjects f
    baseContext_eq codePointers keep (fun h => nomatch h) ready primitiveCalls

/--
**The runs of the closed calls of a self tail callee certified by the closure cases.**

Let `program` be assembled from `certified` (`checkedProgramInput`), the closure applications of
`primitives` refine the external call of `lean_apply_n` at `code` and headroom 0
(`applications`) and return objects (`resultsObjects`), and `f` a self tail callee emitted in the
context of the function section (`baseContext_eq`), at which `code` maps every function of `paps`
to the block of its emitted C function (`codePointers`), whose body is certified by
`ClosureCasesReadyOn … paps applies [] true spines` on the owned locals of the parameters that
`keep` selects, no borrowed local and no tagged or shared local, and whose name no
primitive call of `base` answers (`primitiveCalls`). Then every closed call of the module
`[f.callee.declaration]` over `base` (`Source.closedCall`), from a state where the arguments of the
parameters that `keep` selects are `ArgumentsReady` with closures and the arguments have the spines
of `spines` (`ParametersSpines`), is in `f.StartRunsAt` at every root frame of the declaration's
type, with the entry premise of the counts at headroom 0 (`CountsReady 0`) and the closure blocks
of `code`: the lowered body runs from `_start` to a return of a related value, with the counts and
the closure blocks in the final world.

It is `startRunsAtExits` at `exits := false`. For every program.
-/
theorem startRunsAt :
    type_of% (startRunsAtExits (applies := applies) (spines := spines)
        (functions := functions) (P := P) false checkedProgramInput applications resultsObjects f
        baseContext_eq codePointers keep) :=
  startRunsAtExits (applies := applies) (spines := spines)
    (functions := functions) (P := P) false checkedProgramInput applications resultsObjects f
    baseContext_eq codePointers keep

end

end ClosureCasesReadyOn

end CertiLean.CompCert.V318.Concrete.Runtime
