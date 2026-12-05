/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Boundary

/-!
# A mixed heap at the heap boundary

A concrete instance of `HeapBoundary` (`LeanCodegen.Simulation.Concrete.Heap.Boundary`) on a
mixed heap, built from the empty CompCert memory:

* address 0: a constructor object with tag 1 and the boxed field 7, from the heap image `image`
  (`HeapImage.exists_stateRelation_targetFrom`);
* address 1: the string `"lean"` (`HeapObject.initialString`);
* address 2: the MPZ number `2 ^ 64` (`HeapObject.initialMPZ`).

The string and the MPZ object are allocated in fresh blocks whose `m_rc` word holds 1
(`ObjectAllocationMemory.exists_counted`), and the boundary is carried across both allocations
(`HeapBoundary.allocate`). Binding the parameter `x`, of the constructor shape of the image
object, to the constructor at address 0 gives the boundary at the entry (`HeapBoundary.enter`).

`mixed_increment`: at the entry, the target count write of `lean_inc_ref(x)` exists
(`HeapBoundary.exists_incrementTarget`); after the source increment and this write the boundary
holds again at headroom 15 (`HeapBoundary.increment`), the string and the MPZ object are unchanged
in the source heap, and their blocks are unchanged in the target memory
(`HeapBoundary.incrementTarget_agreesAt`).
-/

namespace LeanCodegenTest.Heap.Boundary

open Lean Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Simulation.Concrete.Heap

/-- The constructor of the image: tag 1, the boxed field 7. -/
def ctorImage : ConstructorImage := ⟨1, [.tagged 7]⟩

/-- A heap image with the one constructor object `ctorImage`. -/
def image : HeapImage := [ctorImage]

/-- The source object of `ctorImage`. -/
def ctorObject : LeanCodegen.Runtime.HeapObject :=
  LeanCodegen.Runtime.HeapObject.initialConstructor ctorImage.info [.tagged 7]

/-- The string object `"lean"`. -/
def stringObject : LeanCodegen.Runtime.HeapObject :=
  LeanCodegen.Runtime.HeapObject.initialString "lean"

/-- The MPZ object `2 ^ 64`. -/
def mpzObject : LeanCodegen.Runtime.HeapObject :=
  LeanCodegen.Runtime.HeapObject.initialMPZ (2 ^ 64)

/-- The source state of the image: the constructor object at address 0. -/
def ctorState : LeanCodegen.Runtime.State :=
  HeapImage.sourceFrom LeanCodegen.Runtime.State.empty image

/-- The mixed heap: the constructor at 0, the string at 1, the MPZ object at 2. -/
def mixedState : LeanCodegen.Runtime.State :=
  ((ctorState.allocate stringObject).1.allocate mpzObject).1

/-- The layout of `ctorImage`. -/
def ctorLayout : ConstructorLayout := .ofInfo ctorImage.info

/-- The object parameter `x`. -/
def parameter : Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := .const `tobj []
  borrow := false

/-- The shape witness: `x` is a constructor value of the layout of `ctorImage`. -/
def shapes : ShapeContext := fun fvarId =>
  if fvarId.name = `x then some (.constructor [ctorLayout]) else none

/-- The shape of `x` is the constructor shape of the layout of `ctorImage`. -/
theorem shapes_parameter : shapes parameter.fvarId = some (.constructor [ctorLayout]) :=
  rfl

/-- The entry state: `x` bound to the constructor at address 0 in a fresh frame. -/
def entryState : LeanCodegen.Runtime.State :=
  (LeanCodegen.Source.Model.enter mixedState).write parameter.fvarId (.heap 0)

/-- The source state after `inc x`: the count of the constructor at 0 is 2. -/
def incrementedState : LeanCodegen.Runtime.State :=
  entryState.replaceObject 0
    (ctorObject.withReferences (ctorObject.header.references.increment 1))

/-- The heap of the image state: the constructor object at address 0 and nothing else. -/
theorem ctorState_heap (address : Nat) :
    ctorState.heap address = if address = 0 then some ctorObject else none :=
  rfl

/-- The image is well formed: tag 1, one field, and the field 7 is a small scalar. -/
theorem image_wellFormed : HeapImage.WellFormedFrom 0 image := by
  refine ⟨⟨by decide, by decide, ?_⟩, trivial⟩
  intro value member
  simp only [ctorImage, List.mem_singleton] at member
  subst member
  show 7 < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64
  decide

/-- The empty local environment has the allocation invariant in every memory. -/
theorem noLocals_allocation (memory : Memory.State) :
    Memory.LocalAllocationInvariant CompositeEnvironment.empty HeapImage.noLocals memory := by
  constructor <;> intros <;> simp_all [HeapImage.noLocals]

/--
**The boundary on the mixed heap.** For every identifier set, some world and memory carry the
`HeapBoundary` of the mixed heap at headroom 16, and the entry of a body with the parameter `x`
bound to the constructor keeps it.
-/
theorem mixed_boundary (ids : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 16 allocation mixedState memory ∧
        HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 16 allocation entryState memory := by
  have base :=
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids)
      (source := LeanCodegen.Runtime.State.empty) rfl rfl (noLocals_allocation Memory.empty)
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
  have ctorBoundary :
      HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 16 allocation ctorState
        (HeapImage.targetFrom Memory.empty [] image).1 :=
    ⟨⟨relation.runtime.sourceWellFormed.heapBelowNext, fun _ _ read => nomatch read⟩,
      relation.runtime, counts⟩
  obtain ⟨stringMemory, stringAllocation, stringCount, stringWritable⟩ :=
    ObjectAllocationMemory.exists_counted (HeapImage.targetFrom Memory.empty [] image).1 1
      (bytes := 32) (by decide)
  have stringBoundary :=
    ctorBoundary.allocate (noLocals_allocation _) stringObject
      (LeanCodegen.Runtime.HeapObject.initialString_valid "lean")
      (by intro _ _ _; simp [stringObject, LeanCodegen.Runtime.HeapObject.initialString])
      stringAllocation ⟨1, stringCount, show 0 < 1 ∧ (1 : Int32).toInt = 1 by decide⟩
      (show 1 + 16 < 2 ^ 31 by decide) stringWritable
  obtain ⟨mpzMemory, mpzAllocation, mpzCount, mpzWritable⟩ :=
    ObjectAllocationMemory.exists_counted stringMemory 1 (bytes := 32) (by decide)
  have mixed :=
    stringBoundary.allocate (noLocals_allocation _) mpzObject
      (LeanCodegen.Runtime.HeapObject.initialMPZ_valid (2 ^ 64))
      (by intro _ _ _; simp [mpzObject, LeanCodegen.Runtime.HeapObject.initialMPZ])
      mpzAllocation ⟨1, mpzCount, show 0 < 1 ∧ (1 : Int32).toInt = 1 by decide⟩
      (show 1 + 16 < 2 ^ 31 by decide) mpzWritable
  have matched : ctorLayout.Matches ctorObject := ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩
  have shaped : ParametersShaped shapes mixedState.heap [parameter] [.heap 0] :=
    ⟨shapes_parameter ▸ Shaped.of_holds
        (.constructorHeap [ctorLayout] 0 ctorObject rfl ctorLayout (List.mem_singleton_self _)
          matched),
      trivial⟩
  exact
    ⟨allocation.extend.extend, mpzMemory, mixed,
      HeapBoundary.enter (primitives := LeanCodegen.Source.Model.prims) mixed.relation
        mixed.counts shaped rfl⟩

/--
**A counted increment on the mixed heap.** At the entry boundary, the count write of
`lean_inc_ref(x)` on the constructor exists; after the source increment and that write the
boundary holds again at headroom 15; the string and the MPZ object are unchanged in the source
heap, and their target blocks agree with the memory before the write.
-/
theorem mixed_increment (ids : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory laterMemory : Memory.State),
      HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 16 allocation entryState memory ∧
        IncrementTarget allocation (.heap 0) 1 memory laterMemory ∧
        HeapBoundary ids (LocalBlock HeapImage.noLocals) shapes 15 allocation incrementedState
          laterMemory ∧
        incrementedState.heap 1 = some stringObject ∧
        incrementedState.heap 2 = some mpzObject ∧
        memory.AgreesAt laterMemory (allocation.embedding 1) ∧
        memory.AgreesAt laterMemory (allocation.embedding 2) := by
  obtain ⟨allocation, memory, -, boundary⟩ := mixed_boundary ids
  have lookup : entryState.heap 0 = some ctorObject := rfl
  have step :
      LeanCodegen.Runtime.Increment (.heap 0) (1 : USize).toNat false false entryState
        incrementedState := by
    rw [USize.toNat_one]
    exact .heap lookup
  have small : (1 : USize) ≤ LeanCodegen.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, USize.toNat_one,
      LeanCodegen.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have room : (1 : USize).toNat ≤ 16 := by rw [USize.toNat_one]; decide
  obtain ⟨laterMemory, effect⟩ := boundary.exists_incrementTarget step
  have later := boundary.increment small room step effect
  rw [USize.toNat_one] at later
  exact
    ⟨allocation, memory, laterMemory, boundary, effect, later, rfl, rfl,
      boundary.incrementTarget_agreesAt lookup (otherObject := stringObject) rfl (by decide)
        effect,
      boundary.incrementTarget_agreesAt lookup (otherObject := mpzObject) rfl (by decide)
        effect⟩

end LeanCodegenTest.Heap.Boundary
