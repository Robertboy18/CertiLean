/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Link
import CertiLeanTest.Heap.Boundary

/-!
# `LinkReady` from the heap boundary

A concrete instance of `FieldsAllocated` and of `HeapBoundary.linkReady`
(`CertiLean.Simulation.Concrete.Heap.Link`) on the constructor heap of
`CertiLeanTest.Heap.Boundary`: the constructor at address 0, with tag 1 and the boxed field 7.
Its one heap object is a constructor, it has no heap field, and the memory of its image has its
blocks below `2 ^ 44`, so the `HeapBoundary` of that heap at headroom 16 gives `LinkReady` with
the spaced link encoding over the block of the object.
-/

namespace CertiLeanTest.Heap.Link

open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.Boundary

/-- The objects of the constructor heap are constructors. -/
theorem ctorState_constructors (address : Nat) (object : CertiLean.Runtime.HeapObject)
    (lookup : ctorState.heap address = some object) :
    ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes := by
  rw [ctorState_heap] at lookup
  split at lookup
  · cases lookup
    exact ⟨_, _, _, rfl⟩
  · cases lookup

/-- The objects of the constructor heap are counted. -/
theorem ctorState_counted (address : Nat) (object : CertiLean.Runtime.HeapObject)
    (lookup : ctorState.heap address = some object) :
    object.header.references ≠ .uncounted := by
  rw [ctorState_heap] at lookup
  split at lookup
  · cases lookup
    nofun
  · cases lookup

/-- The constructor heap has its heap fields allocated: its one field is the boxed scalar 7. -/
theorem ctorState_fieldsAllocated : FieldsAllocated ctorState := by
  intro address object objectFields usizeFields scalarBytes child lookup payload member
  rw [ctorState_heap] at lookup
  split at lookup
  · cases lookup
    cases payload
    simp at member
  · cases lookup

/-- The memory of the constructor image has its frontier below `2 ^ 44`. -/
theorem image_nextBlock :
    (HeapImage.targetFrom Memory.empty [] image).1.nextBlock.toNat < 2 ^ 44 := by
  show (ctorImage.place [] Memory.empty).nextBlock.toNat < 2 ^ 44
  rw [ConstructorImage.nextBlock_place]
  decide

/--
**`LinkReady` from the boundary.** For every identifier set, some world and memory carry the
`HeapBoundary` of the constructor heap at headroom 16 and `LinkReady` with the spaced link
encoding over the block of its object (`HeapBoundary.linkReady`).
-/
theorem ctor_linkReady (ids : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 16 allocation ctorState memory ∧
        LinkReady LinkEncoding.spaced (HeapBlocks allocation ctorState) memory := by
  have base :=
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) (digits := .witness)
      (source := CertiLean.Runtime.State.empty) rfl rfl (noLocals_allocation Memory.empty)
  obtain ⟨allocation, relation, -⟩ :=
    HeapImage.exists_stateRelation_targetFrom ids image [] _ _ _ base rfl
      (fun value valueWellFormed => by
        cases value with
        | tagged payload =>
            exact
              { representation := .tagged payload valueWellFormed
                allocated := trivial }
        | ref index => exact absurd valueWellFormed (Nat.not_lt_zero index))
      image_wellFormed
  have counts :
      CountsReady 16 allocation ctorState (HeapImage.targetFrom Memory.empty [] image).1 :=
    CountsReady.of_constructors relation.runtime fun address object lookup => by
      rw [ctorState_heap] at lookup
      split at lookup
      · cases lookup
        exact
          ⟨⟨_, _, _, rfl⟩, show 1 + 16 < 2 ^ 31 by decide,
            relation.runtime.countWritable (address := address) (object := ctorObject)
              (by subst_vars; rfl) rfl (by intro uncounted; cases uncounted)⟩
      · cases lookup
  have boundary :
      HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 16 allocation ctorState
        (HeapImage.targetFrom Memory.empty [] image).1 :=
    ⟨⟨relation.runtime.sourceWellFormed.heapBelowNext, fun _ _ read => nomatch read⟩,
      relation.runtime, counts⟩
  refine ⟨allocation, _, boundary,
    boundary.linkReady ctorState_constructors ctorState_counted ctorState_fieldsAllocated fun block
      below => ?_⟩
  have small := image_nextBlock
  show 16 * block.toNat < 2 ^ 48
  omega

end CertiLeanTest.Heap.Link
