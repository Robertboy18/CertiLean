/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Tracked
import CertiLean.Simulation.Concrete.Layers.CountedIncrement
import CertiLeanTest.Heap.Boundary

/-!
# Concrete instances of `CountsReady 0` and of the drop band

* `full_countsReady_zero`: the source state `fullState` holds one string object whose
  single-threaded count is `2 ^ 31 - 1`, the largest one a word encodes. In a fresh block of the
  empty CompCert memory whose `m_rc` word is `INT_MAX` it has `CountsReady 0`
  (`CountsReady.allocate`), and it has no `CountsReady 1`: the count has no room for an increment.
* `full_increment_isDropStopped`: `lean_inc_ref` on that word gives a word of the drop band
  (`RefCount.Encodes.isDropStopped_incRefN`), and `lean_dec_ref` leaves that word as it is
  (`RcModel.decRef_of_isDropStopped`).
* `full_increment_countsReady_zero`: the source increment of that object by 1 gives the count
  `RefCount.stuck` (`stuckState`), and after it and the count write of `lean_inc_ref`
  `CountsReady 0` holds again (`CountsReady.increment_zero`).
-/

namespace CertiLeanTest.Heap.Tracked

open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.Boundary

/-- The string `"lean"` with the single-threaded count `2 ^ 31 - 1`. -/
def fullObject : CertiLean.Runtime.HeapObject :=
  stringObject.withReferences (.singleThreaded (2 ^ 31 - 1))

/-- The state whose heap holds `fullObject` at address 0 and nothing else. -/
def fullState : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate fullObject).1

/-- `INT_MAX` encodes the count `2 ^ 31 - 1` of `fullObject`. -/
theorem fullObject_encodes : fullObject.header.references.Encodes Int32.maxValue :=
  show 0 < 2 ^ 31 - 1 ∧ Int32.maxValue.toInt = ((2 ^ 31 - 1 : Nat) : Int) by decide

/--
**A count without room.** Some world and memory give `fullState` the premise `CountsReady 0`, and
`CountsReady 1` fails in them.
-/
theorem full_countsReady_zero (ids : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      CountsReady 0 allocation fullState memory ∧ ¬ CountsReady 1 allocation fullState memory := by
  have base :=
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) (digits := .witness)
      (source := CertiLean.Runtime.State.empty) rfl rfl (noLocals_allocation Memory.empty)
  obtain ⟨memory, transition, count, writable⟩ :=
    ObjectAllocationMemory.exists_counted Memory.empty Int32.maxValue (bytes := 32) (by decide)
  have empty :
      CountsReady 0 (BlockAllocation.entry Memory.empty.nextBlock)
        CertiLean.Runtime.State.empty Memory.empty :=
    fun _ _ lookup => nomatch lookup
  refine
    ⟨_, memory,
      empty.allocate base.runtime transition.preservesExistingBlocks
        ⟨Int32.maxValue, count, fullObject_encodes⟩ fullObject_encodes.incrementFits_zero writable,
      fun ready => ?_⟩
  obtain ⟨_, fits, _⟩ :=
    ready _ fullObject (CertiLean.Runtime.State.allocate_lookup _ fullObject)
  exact absurd (show 2 ^ 31 - 1 + 1 < 2 ^ 31 from fits) (by decide)

/--
`lean_inc_ref` on the word `INT_MAX` of `fullObject` gives a word of the drop band, and
`lean_dec_ref` keeps that word.
-/
theorem full_increment_isDropStopped :
    CertiLean.Runtime.RcModel.isDropStopped
        (CertiLean.Runtime.RcModel.incRefN Int32.maxValue 1) = true ∧
      CertiLean.Runtime.RcModel.decRef
          (CertiLean.Runtime.RcModel.incRefN Int32.maxValue 1) =
        some (CertiLean.Runtime.RcModel.incRefN Int32.maxValue 1) := by
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, USize.toNat_one,
      CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have full : ¬ fullObject.header.references.IncrementFits (1 : USize).toNat := by
    rw [USize.toNat_one]
    exact fun fits => absurd (show 2 ^ 31 - 1 + 1 < 2 ^ 31 from fits) (by decide)
  have band := fullObject_encodes.isDropStopped_incRefN small full
  exact ⟨band, CertiLean.Runtime.RcModel.decRef_of_isDropStopped band⟩

/-- The state after the source increment of `fullObject` by 1: its count is `RefCount.stuck`. -/
def stuckState : CertiLean.Runtime.State :=
  fullState.replaceObject 0 (fullObject.withReferences .stuck)

/--
**An increment without room.** Some world and memory give `fullState` the premise
`CountsReady 0`, the count write of `lean_inc_ref` on `fullObject` exists, and after the source
increment by 1, which gives the count `RefCount.stuck`, and that write, `CountsReady 0` holds of
`stuckState` (`CountsReady.increment_zero`).
-/
theorem full_increment_countsReady_zero (ids : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory laterMemory : Memory.State),
      CountsReady 0 allocation fullState memory ∧
        IncrementTarget allocation (.heap 0) 1 memory laterMemory ∧
        CountsReady 0 allocation stuckState laterMemory ∧
        stuckState.heap 0 = some (fullObject.withReferences .stuck) := by
  have base :=
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) (digits := .witness)
      (source := CertiLean.Runtime.State.empty) rfl rfl (noLocals_allocation Memory.empty)
  obtain ⟨memory, transition, count, writable⟩ :=
    ObjectAllocationMemory.exists_counted Memory.empty Int32.maxValue (bytes := 32) (by decide)
  have empty :
      CountsReady 0 (BlockAllocation.entry Memory.empty.nextBlock)
        CertiLean.Runtime.State.empty Memory.empty :=
    fun _ _ lookup => nomatch lookup
  have relation :=
    (GeneratedFunctionStateRelation.allocateNonConstructorObject base fullObject
        ⟨show 0 < 2 ^ 31 - 1 by decide,
          (CertiLean.Runtime.HeapObject.initialString_valid (limits := RuntimeLimits.lean64)
            "lean").2⟩
        (by
          intro _ _ _
          simp [fullObject, stringObject, CertiLean.Runtime.HeapObject.initialString,
            CertiLean.Runtime.HeapObject.withReferences])
        transition).1.runtime
  have counts : CountsReady 0 _ fullState memory :=
    empty.allocate base.runtime transition.preservesExistingBlocks
      ⟨Int32.maxValue, count, fullObject_encodes⟩ fullObject_encodes.incrementFits_zero writable
  have lookup : fullState.heap 0 = some fullObject := rfl
  obtain ⟨⟨_, read, encodes⟩, _, countWritable⟩ := counts 0 fullObject lookup
  obtain ⟨laterMemory, effect⟩ :=
    RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := 1) read encodes countWritable
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, USize.toNat_one,
      CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have step :
      CertiLean.Runtime.Increment (.heap 0) (1 : USize).toNat false false fullState
        stuckState := by
    rw [USize.toNat_one]
    exact .heap lookup
  exact
    ⟨_, memory, laterMemory, counts, effect, counts.increment_zero relation small step effect, rfl⟩

end CertiLeanTest.Heap.Tracked
