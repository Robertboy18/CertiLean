/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedShaped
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
* `ClosureCasesReadyOn.startRunsAt_of_fits`: for a self tail callee `f` whose body is certified
  by `ClosureCasesReadyOn … true …` on the owned locals of the parameters that `keep` selects, no
  borrowed, tagged, shared or kinded local and a room `room`, and a predicate `fits` of heaps whose
  heaps with the counts at headroom 0 have that room, every closed call of the module from a
  fitting heap with `ArgumentsReady` kept arguments and the spines of `spines` is a run of the
  lowered body from `_start`, when every run of the body makes its calls from fitting heaps (the
  named premise `restrict`);
* `ClosureCasesReadyOn.startRunsAt`: for a self tail callee `f` whose body is certified by
  `ClosureCasesReadyOn … true …` (self tail calls allowed) on the owned locals of the parameters
  that `keep` selects, no borrowed, tagged, shared or kinded local and the room 0, every closed call
  of the module `[f.callee.declaration]` whose kept arguments are `ArgumentsReady` (with closures)
  and whose arguments have the constructor spines of `spines` (`ParametersSpines`) is a run of the
  lowered body from `_start` (`SelfTailCallee.StartRunsAt`), with the counts (`CountsReady 0`) and
  the closure blocks at the entry and at the return.

The self tail calls restart the body at `_start` (`SelfTailCallee.restartAt_of_callsPre`): the
arguments that a site passes are moved out of the owned locals (`movedArguments`), so their values
are `ArgumentsReady` (`count_le_of_movedArguments`, `ReleaseReady.sub`), and they pass the spine
check (`spinesPassed`), so they have the spines of `spines` (`ParametersSpines.of_spinesPassed`).
The returns close at the result relation of the counts and the closure blocks
(`ClosureCountedRecursiveWith.returnAt`).

A restart enters the body again from the counts at the jump, which have room only for the
increments left at the site (`CountsFit` of the room of the site), not for those of the whole
body. So the room of the entry is not a fact of the jump: `startRunsAt_of_fits` reads it from the
calls, which the runs of the body make from fitting heaps (`restrict`), and `startRunsAt` is its
case at the room 0, where the counts of the jump (`CountsReady 0`) give the room of the entry
(`CountsFit.of_countsReady`) and every heap fits.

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

/--
**The runs of the closed calls of a self tail callee certified by the closure cases, at a room and
calls from fitting heaps.** Let `program` be assembled from `certified` (`checkedProgramInput`), the
closure applications of `primitives` refine the external call of `lean_apply_n` at `code` and
headroom 0 (`applications`) and return objects (`resultsObjects`), and `f` a self tail callee
emitted in the context of the function section (`baseContext_eq`), at which `code` maps every
function of `paps` to the block of its emitted C function (`codePointers`), whose body is certified
by `ClosureCasesReadyOn … paps applies [] true spines` on the owned locals of the parameters that
`keep` selects, no borrowed local, the room `room` and no tagged or shared local, and whose name no
primitive call of `base` answers (`primitiveCalls`). Let `fits` be a predicate of heaps whose heaps
with the counts at headroom 0 have the room `room` (`fitsRoom`), and let every terminating run of
the body under closed calls, from the parameters bound to shaped arguments, make each of its calls
from a state whose heap `fits` (`restrict`). Then every closed call of the module
`[f.callee.declaration]` over `base` (`Source.closedCall`), from a state whose heap `fits`, where
the arguments of the parameters that `keep` selects are `ArgumentsReady` with closures and the
arguments have the spines of `spines` (`ParametersSpines`), is in `f.StartRunsAt` at every root
frame of the declaration's type, with the entry premise of the counts at headroom 0
(`CountsReady 0`) and the closure blocks of `code`.

The counts at a self tail call have room only for the increments left at the site, so the room of
the body at a restart is not a fact of the jump: it is the named premise `restrict`, a property of
the runs of the body, which the restart reads from the call relation. It is
`SelfTailCallee.startRunsAt_of_restricted` at the calls from fitting heaps, whose body is
`ClosureCasesReadyOn.closureCountedRecursiveAt` at the result relation `ResultRelationAt` of the
counts and the closure blocks, with its returns by `ClosureCountedRecursiveWith.returnAt` and its
self tail calls by `SelfTailCallee.restartAt_of_callsPre`. For every program.
-/
theorem startRunsAt_of_fitsExits (exits : Bool)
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
    {room : Nat}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions f.callee
        paps applies [] true spines (fun _ => none)
        ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        f.callee.code (fun _ _ _ _ => True) exits)
    {fits : CertiLean.Runtime.Heap → Prop}
    (fitsRoom :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State},
        CountsReady 0 allocation source memory → fits source.heap → CountsFit room source)
    {base : Source.CallRel (Runtime.model primitives)}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ base f.callee.declaration.name arguments state finalState result)
    (restrict :
      ∀ R : Source.CallRel (Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ arguments state entryState result bodyState,
          Simulation.Concrete.Heap.ArgumentsShaped [f.callee.declaration]
              ⟨fun _ _ => none, fun _ => none⟩ f.callee.declaration.name state.heap arguments →
            state.HeapBelowNext →
            bindParams (Runtime.model primitives) f.callee.declaration.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (Runtime.model primitives) R) .empty entryState f.callee.code
                (.returned result bodyState) →
              Exec
                (Source.withCall (Runtime.model primitives)
                  fun name arguments state finalState result =>
                    R name arguments state finalState result ∧ fits state.heap)
                .empty entryState f.callee.code (.returned result bodyState)) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          CertiLean.Runtime.ArgumentsReady
              (keptArguments keep f.callee.declaration.params.toList arguments) state true →
            ParametersSpines spines state f.callee.declaration.params.toList arguments →
            fits state.heap →
            f.StartRunsAt [f.callee.declaration] ⟨fun _ _ => none, fun _ => none⟩
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
              (WithCounts 0 fun allocation state memory =>
                EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
              primitives projectionIds name arguments state finalState result := by
  intro name arguments state finalState result closed reserved rootMemory entry spined fitting
  refine f.startRunsAt_of_restricted (signature := ⟨fun _ _ => none, fun _ => none⟩)
    primitiveCalls
    (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0))
      (EmbeddedClosureHeapRelation.keepsJumpUp code))
    (frameType := default)
    (pre := fun _ arguments state =>
      CertiLean.Runtime.ArgumentsReady
          (keptArguments keep f.callee.declaration.params.toList arguments) state true ∧
        ParametersSpines spines state f.callee.declaration.params.toList arguments ∧
          fits state.heap)
    (invariant := fun source =>
      CertiLean.Runtime.OwnedLocalsReady
          ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] source true ∧
        LiveSpines spines ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) []
          source ∧
          fits source.heap)
    (restricted := fun R name arguments state finalState result =>
      R name arguments state finalState result ∧ fits state.heap) restrict
    (fun _ _ _ _ _ held bound =>
      ⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep f.parameterNamesNodup bound
          (held.1.of_heap_eq rfl rfl),
        LiveSpines.of_enter f.parameterNamesNodup held.2.1 bound,
        (CertiLean.Runtime.State.heap_next_of_bindParams bound).1 ▸ held.2.2⟩)
    (relation := fun R continuation targetLocals rootAllocation =>
      ResultRelationAt
        (WithCounts 0 fun allocation state memory =>
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
        program runtime
        { primitives with
          call := fun name arguments state finalState result =>
            R name arguments state finalState result ∧ fits state.heap }
        projectionIds continuation targetLocals rootAllocation)
    (fun related => ResultRelationAt.returned_iff.mp related) ?_ name arguments state finalState
    result closed reserved rootMemory ⟨entry, spined, fitting⟩
  intro R _ reserved rootMemory runs continuation targetLocals rootAllocation result bodyState
    allocated
  apply LocatedRecursiveWith.of_invariantPremises
  refine (LocatedRecursiveWith.invariant_iff_premise (by simp [invariantPremises])).mpr ?_
  refine LocatedRecursiveWith.of_entryPremises_imp ?_
    ((ClosureCasesReadyOn.closureCountedRecursiveExits
        (R := fun name arguments state finalState result =>
          R name arguments state finalState result ∧ fits state.heap)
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
            program runtime
            { primitives with
              call := fun name arguments state finalState result =>
                R name arguments state finalState result ∧ fits state.heap }
            projectionIds continuation targetLocals rootAllocation)
        (fun untailed => nomatch untailed)
        (fun fvarId _ _ returnReady => ClosureCountedRecursiveWith.returnAt fvarId returnReady)
        (fun _ => by
          intro owned borrowed room tagged shared closures declaration next site
            executionContinuation passed moved
          exact f.restartAt_of_callsPre
            (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0))
              (EmbeddedClosureHeapRelation.keepsJumpUp code))
            (fun _ _ _ held =>
              ⟨held _ List.mem_cons_self,
                held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
            (P := [f.callee.declaration]) (signature := ⟨fun _ _ => none, fun _ => none⟩)
            (frameType := default) (returnType := f.callee.declaration.type)
            (calls := fun name arguments state finalState result =>
              R name arguments state finalState result ∧ fits state.heap)
            (pre := fun _ arguments state =>
              CertiLean.Runtime.ArgumentsReady
                  (keptArguments keep f.callee.declaration.params.toList arguments) state true ∧
                ParametersSpines spines state f.callee.declaration.params.toList arguments)
            (fun name arguments state finalState result call holds =>
              runs name arguments state finalState result call.1 ⟨holds.1, holds.2, call.2⟩)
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
                              call := fun name arguments state finalState result =>
                                R name arguments state finalState result ∧ fits state.heap })
                          (inst := (instBEqOfDecidableEq : BEq CertiLean.Runtime.Value))
                          evaluated moved value),
                    siteFact.1.1.2.1, siteFact.1.1.2.2.1, siteFact.1.1.2.2.2.1⟩,
                ParametersSpines.of_spinesPassed siteFact.2.2.2.2.2 evaluated passed⟩))))
  intro allocation sourceState targetMemory held premise member
  have first := held _ List.mem_cons_self
  have second := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.mem_cons] at member
  rcases member with rfl | rfl | rfl | member
  · exact first.1
  · exact ⟨⟨second.1, fitsRoom first.1 second.2.2⟩, (fun _ member => nomatch member),
      (fun _ member => nomatch member), (fun _ _ member => nomatch member), KindedBounded.nil,
      second.2.1⟩
  · exact first.2
  · exact absurd member List.not_mem_nil

/-- Specialize the loop simulation to the original return rules. -/
theorem startRunsAt_of_fits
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
    {room : Nat}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions f.callee
        paps applies [] true spines (fun _ => none)
        ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        f.callee.code)
    {fits : CertiLean.Runtime.Heap → Prop}
    (fitsRoom :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State},
        CountsReady 0 allocation source memory → fits source.heap → CountsFit room source)
    {base : Source.CallRel (Runtime.model primitives)}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ base f.callee.declaration.name arguments state finalState result)
    (restrict :
      ∀ R : Source.CallRel (Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ arguments state entryState result bodyState,
          Simulation.Concrete.Heap.ArgumentsShaped [f.callee.declaration]
              ⟨fun _ _ => none, fun _ => none⟩ f.callee.declaration.name state.heap arguments →
            state.HeapBelowNext →
            bindParams (Runtime.model primitives) f.callee.declaration.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (Runtime.model primitives) R) .empty entryState f.callee.code
                (.returned result bodyState) →
              Exec
                (Source.withCall (Runtime.model primitives)
                  fun name arguments state finalState result =>
                    R name arguments state finalState result ∧ fits state.heap)
                .empty entryState f.callee.code (.returned result bodyState)) :
    ∀ name arguments state finalState result,
      Source.closedCall (rt := Runtime.model primitives) [f.callee.declaration] base
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          CertiLean.Runtime.ArgumentsReady
              (keptArguments keep f.callee.declaration.params.toList arguments) state true →
            ParametersSpines spines state f.callee.declaration.params.toList arguments →
            fits state.heap →
            f.StartRunsAt [f.callee.declaration] ⟨fun _ _ => none, fun _ => none⟩
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
              (WithCounts 0 fun allocation state memory =>
                EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
              primitives projectionIds name arguments state finalState result :=
  startRunsAt_of_fitsExits false checkedProgramInput applications resultsObjects f baseContext_eq
    codePointers keep ready fitsRoom primitiveCalls restrict

/--
**The runs of the closed calls of a self tail callee certified by the closure cases.**

Let `program` be assembled from `certified` (`checkedProgramInput`), the closure applications of
`primitives` refine the external call of `lean_apply_n` at `code` and headroom 0
(`applications`) and return objects (`resultsObjects`), and `f` a self tail callee emitted in the
context of the function section (`baseContext_eq`), at which `code` maps every function of `paps`
to the block of its emitted C function (`codePointers`), whose body is certified by
`ClosureCasesReadyOn … paps applies [] true spines` on the owned locals of the parameters that
`keep` selects, no borrowed local, the room 0 and no tagged or shared local, and whose name no
primitive call of `base` answers (`primitiveCalls`). Then every closed call of the module
`[f.callee.declaration]` over `base` (`Source.closedCall`), from a state where the arguments of the
parameters that `keep` selects are `ArgumentsReady` with closures and the arguments have the spines
of `spines` (`ParametersSpines`), is in `f.StartRunsAt` at every root frame of the declaration's
type, with the entry premise of the counts at headroom 0 (`CountsReady 0`) and the closure blocks
of `code`: the lowered body runs from `_start` to a return of a related value, with the counts and
the closure blocks in the final world.

It is `startRunsAt_of_fits` at every heap (`fits` true) and the room 0, whose room the counts at
headroom 0 give (`CountsFit.of_countsReady`), and whose calls from fitting heaps are the calls
themselves (`Source.exec_mono`). For every program; the room 0 admits no increment in the body.
-/
theorem startRunsAt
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
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions f.callee
        paps applies [] true spines (fun _ => none)
        ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] 0 [] []
        f.callee.code)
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
  fun name arguments state finalState result closed reserved rootMemory entry spined =>
    startRunsAt_of_fits checkedProgramInput applications resultsObjects f baseContext_eq
      codePointers keep ready (fits := fun _ => True)
      (fun counts _ => CountsFit.of_countsReady counts) primitiveCalls
      (fun R _ _ _ _ _ _ _ _ _ execution =>
        Source.exec_mono (rt := Source.withCall (Runtime.model primitives) R)
          (fun _ _ _ _ _ call => ⟨call, trivial⟩) execution)
      name arguments state finalState result closed reserved rootMemory entry spined trivial

end ClosureCasesReadyOn

end CertiLean.CompCert.V318.Concrete.Runtime
