/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureSharedReached
import CertiLean.Runtime.RefCount.KeptRelease

/-!
# A shared object held twice from the initial memory, then a constructor object and a closure

From the initial memory of the program of every closing input, the emitted `lean_alloc_ctor` of a
constructor with no object field (eight scalar bytes), the emitted `lean_alloc_closure` of a
function that the code map points to, two emitted `lean_inc` of the constructor object
(`ClosureSharedReached.exists_share`) and one non-final `lean_dec_ref` of it
(`ClosureSharedReached.exists_drop`) reach a memory with the constructor object held twice and the
closure once; a second constructor object allocated after that and a second closure placed after it
are held too (`ClosureSharedReached.construct`, `ClosureSharedReached.place`), and the second
closure, of count 1, is freed by the emitted `lean_dec_ref` with its `lean_del_core` cascade
(`ClosureSharedReached.exists_free`). Then a call with no argument returns a scalar
(`ClosureSharedReached.called`). The scalar and the four roots left are ready arguments of a call
there (`ClosureSharedReached.argumentsReady`), every count has room for `2 ^ 31 - 4` more increments
(`ClosureSharedReached.countsFit`), and the caller conditions of the closure claims hold
(`ClosureSharedReached.ready`). The example is for every closing input whose runtime header meets
the premises of the cascade, and every code map, function and projection identifiers.
-/

namespace CertiLeanTest.Closure.ClosureSharedReached

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A constructor with no object field and eight scalar bytes. -/
def scalarPair : Lean.Compiler.LCNF.CtorInfo :=
  { name := `scalarPair, cidx := 0, size := 0, usize := 0, ssize := 8 }

/-- The constructor object, the closure, two increments and one decrement of the constructor
object, then a second constructor object and a second closure, the free of that closure, and a
call with no argument that returns a scalar. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtime : Runtime.Interface)
    {ids : CtorReleaseHeaderClight.Identifiers} (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      input.program.composites ids.projection.objectComposite = some ids.projection.objectLayout)
    (namesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        input.program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold,
          .function (CtorReleaseHeaderClight.decRefColdFundef LP64ClightContext.context ids)) ∈
        input.program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter) :
    ∃ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
      (fresh shared other : CertiLean.Runtime.Address),
      ClosureSharedReached projectionIds input.program code true 2 allocation state memory
          [.tagged 0, .heap fresh, .heap shared, .heap other, .heap shared] ∧
        CertiLean.Runtime.ArgumentsReady
          [.tagged 0, .heap fresh, .heap shared, .heap other, .heap shared] state true ∧
        CountsFit (2 ^ 31 - 4) state ∧
        ClosureCallerReady projectionIds code allocation state memory := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, constructed⟩ :=
    (ClosureRootsReached.reached (closures := true)
      (ClosureEntryReached.initial (code := code) initialized world))
    |>.exists_construct (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨_, placed⟩ := constructed.exists_place (arity := 1) (fixedArgs := [])
    (targets := []) rfl (by decide) (by decide) codePointer rfl
    (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨object, lookup, -⟩ :=
    placed.releaseReady _ (.root (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have one : (1 : USize).toNat = 1 := USize.toNat_one
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  obtain ⟨_, once⟩ :=
    (ClosureSharedReached.roots (projectionIds := projectionIds) placed).exists_share false
      (.root (List.mem_cons_of_mem _ (List.mem_singleton_self _))) lookup small
  rw [one] at once
  obtain ⟨_, twice⟩ := once.exists_share false (.root (List.mem_cons_self ..))
    (CertiLean.Runtime.Heap.insert_self _ _ _) small
  rw [one] at twice
  obtain ⟨sharedState, memory, shared⟩ := twice.exists_drop (by decide) (by simp)
  obtain ⟨allocatedMemory, allocated⟩ :=
    ConstructorAllocationMemory.exists_transition memory scalarPair.cidx scalarPair.size
      scalarPair.usize scalarPair.ssize
  have built := ClosureSharedReached.construct (info := scalarPair) (fields := []) (targets := [])
    shared (by unfold CertiLean.CtorReady; decide) rfl rfl (fun _ _ _ none => by simp at none)
    (by simp [CertiLean.Runtime.allObjectValues]) allocated
  obtain ⟨closureMemory, placing⟩ := exists_closureAllocationMemory
    (storeObjectFields memory.nextBlock 0 [] allocatedMemory) (code function) 1 0
  obtain ⟨_, set⟩ := exists_closureSetMemory
    (storeObjectFields memory.nextBlock 0 [] allocatedMemory).nextBlock 0 [] closureMemory
    fun _ inside => by simp at inside
  have last := ClosureSharedReached.place (fixedArgs := []) (targets := []) built rfl (by decide)
    (by decide) codePointer rfl (fun _ _ _ none => by simp at none)
    (by simp [CertiLean.Runtime.allObjectValues]) placing set
  have lookup :
      ((sharedState.allocateConstructor scalarPair []).1.allocateClosure function 1 []).1.heap
          (sharedState.allocateConstructor scalarPair []).1.next =
        some (CertiLean.Runtime.HeapObject.initialClosure function 1 []) :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  obtain ⟨_, release⟩ := CertiLean.Runtime.SynchronousRelease.exists_of_keptFields lookup
    .singleThreaded rfl (fun _ member => by simp at member)
    (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨_, freed⟩ := last.exists_free runtime includes pointerType objectLayout namesNodup
    getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct decRefColdDistinct
    (by decide) lookup rfl release
  have called := ClosureSharedReached.called (arguments := []) (word := 0) freed (.refl _ _)
    (BlockAllocation.Extends.refl _) freed.ready
  exact ⟨_, _, _, _, _, _, called, called.argumentsReady (by decide), called.countsFit (by decide),
    called.ready⟩

end CertiLeanTest.Closure.ClosureSharedReached
