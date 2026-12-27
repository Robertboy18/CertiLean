/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ArrayTie
public import CertiLean.Simulation.Concrete.Heap.NewObject

/-!
# Jumps and allocations at the tie of the array route

The tie of the array route (`GatedRouteTieAt`) takes the counts of the arrays as a parameter: at the
count of each header it is the tie of the calls of the `Array` table (`GatedRouteTie`), and without
counts it is the read tie of a counted body (`ReadTie`). This file proves two laws once for all
counts and both gates.

* `ArrayTieAt.keepsJump`, `StringTie.keepsJump`, `ThunkTie.keepsJump`,
  `GatedRouteTieAt.keepsJump` (at every count) and `GatedRouteTie.keepsJump`: the ties survive a
  step that keeps the heap (`KeepsJump`): the block of each heap object is that of the earlier
  world, and the later memory agrees with the earlier one there.
* `GatedRouteTieAt.keepsInsert`: **the tie survives a new object** that it holds at its block
  (`GatedRouteTieAt.Fresh`), and so its allocation (`GatedRouteTieAt.keepsAllocation`).
* `GatedCountedTie.keepsAllocation`: the same for the tie under the counts, with the counts and
  without them.

All results hold for every world, state, memory and object.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-! ## A step that keeps the heap -/

/-- The array tie at the counts `count` survives a step that keeps the heap (`KeepsJump`): the
block of each array object is that of the earlier world, the later memory agrees with the earlier
one there, and the related elements stay related in the later world. -/
theorem ArrayTieAt.keepsJump [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) :
    KeepsJump (ArrayTieAt count) := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie address object size capacity elements found payload
  rw [sameHeap] at found
  obtain ⟨values, array, related⟩ := tie address object size capacity elements found payload
  have block : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow found)
  refine ⟨values, ?_, fun i he hv => (related i he hv).transport extension⟩
  rw [block]
  exact array.ofAgreesAt (agrees address object found)

/-- The string tie survives a step that keeps the heap (`KeepsJump`): the block of each string
object is that of the earlier world, and the later memory agrees with the earlier one there
(`StringCall.stringRep_holds_ofAgreesAt`). -/
theorem StringTie.keepsJump [ObjectReading] : KeepsJump StringCall.StringTie := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie address object size capacity length bytes found payload
  rw [sameHeap] at found
  obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes found payload
  refine ⟨text, encoded, ?_⟩
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact StringCall.stringRep_holds_ofAgreesAt holds (agrees address object found)

/-- The thunk tie survives a step that keeps the heap (`KeepsJump`): the word at offset 8 of the
block of each forced thunk object loads the same in the later memory, which agrees with the earlier
one at that block, and stays related to the value of the thunk in the later world. -/
theorem ThunkTie.keepsJump : KeepsJump ThunkCall.ThunkTie := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie address object value closure found payload
  rw [sameHeap] at found
  obtain ⟨word, loaded, related⟩ := tie address object value closure found payload
  have block : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow found)
  refine ⟨word, ?_, related.transport extension⟩
  rw [block, ← (agrees address object found).load]
  exact loaded

/-- The tie of the array route at the counts `count`, with the string tie under `strings` and the
thunk tie under `thunks`, survives a step that keeps the heap (`KeepsJump`;
`ArrayTieAt.keepsJump`, `StringTie.keepsJump`, `ThunkTie.keepsJump`). -/
theorem GatedRouteTieAt.keepsJump [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (strings thunks : Prop) : KeepsJump (GatedRouteTieAt count strings thunks) := by
  intro ids reserved allocation laterAllocation source later memory laterMemory relation sameHeap
    extension agrees tie
  exact ⟨ArrayTieAt.keepsJump count relation sameHeap extension agrees tie.1, fun present =>
    ⟨StringTie.keepsJump relation sameHeap extension agrees (tie.2 present).1, fun forced =>
      ThunkTie.keepsJump relation sameHeap extension agrees ((tie.2 present).2 forced)⟩⟩

/-- The tie of the array route survives a step that keeps the heap: `GatedRouteTieAt.keepsJump`
at the count of each header. -/
theorem GatedRouteTie.keepsJump [ObjectReading] (strings thunks : Prop) :
    KeepsJump (GatedRouteTie strings thunks) :=
  GatedRouteTieAt.keepsJump _ strings thunks

/-! ## A new object -/

/-- What the tie of the array route at the counts `count` asks of a new object at its block: an
array has its count, its size, its capacity and slots related to its elements there; when `strings`
holds, a string has its bytes there, and, when `thunks` holds too, a forced thunk a word related to
its value. An object of another kind meets it. -/
def GatedRouteTieAt.Fresh [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) (strings thunks : Prop)
    (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject) (memory : Memory.State)
    (block : Block) : Prop :=
  (∀ size capacity elements, object.payload = .array size capacity elements →
    ∃ values : List Value, ArrayBlock memory block (count object) size capacity values ∧
      ∀ i (he : i < elements.length) (hv : i < values.length),
        allocation.ValueRelation elements[i] values[i]) ∧
  (strings →
    (∀ size capacity length bytes, object.payload = .string size capacity length bytes →
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        ObjectReading.strings.holds memory text (.pointer block Offset.zero)) ∧
    (thunks → ∀ value closure, object.payload = .thunk (some value) closure →
      ∃ word, memory.load .int64 block 8 = some word ∧ allocation.ValueRelation value word))

/-- **The tie of the array route survives a new object** that it holds at its block, at every count
and both gates. -/
theorem GatedRouteTieAt.keepsInsert [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) (strings thunks : Prop) :
    KeepsInsert (GatedRouteTieAt.Fresh count strings thunks)
      (GatedRouteTieAt count strings thunks) :=
  fun _ _ _ _ _ _ heap_eq isFresh tied => by
    refine ⟨fun _ _ _ _ _ found payload => ?_, fun used =>
      ⟨fun _ _ _ _ _ _ found payload => ?_, fun forced _ _ _ _ found payload => ?_⟩⟩
    all_goals
      rw [heap_eq] at found
      rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · exact isFresh.1 _ _ _ payload
    · exact tied.1 _ _ _ _ _ old payload
    · exact (isFresh.2 used).1 _ _ _ _ payload
    · exact (tied.2 used).1 _ _ _ _ _ _ old payload
    · exact (isFresh.2 used).2 forced _ _ payload
    · exact (tied.2 used).2 forced _ _ _ _ old payload

/-- The tie of the array route survives the allocation of an object that it holds at its block. -/
theorem GatedRouteTieAt.keepsAllocation [ObjectReading]
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) (strings thunks : Prop) :
    KeepsAllocation (GatedRouteTieAt.Fresh count strings thunks)
      (GatedRouteTieAt count strings thunks) :=
  (GatedRouteTieAt.keepsInsert count strings thunks).keepsAllocation
    (KeepsJump.up (GatedRouteTieAt.keepsJump count strings thunks))

/-- What the tie under the counts asks of a new object at its block: the condition of the tie of the
array route at the count of the header, and, when `counts` holds, that of the counts. -/
def GatedCountedTie.Fresh [ObjectReading] (counts strings thunks : Prop)
    (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject) (memory : Memory.State)
    (block : Block) : Prop :=
  GatedRouteTieAt.Fresh (·.header.references) strings thunks allocation object memory block ∧
    (counts → CountsReady.Fresh 0 allocation object memory block)

/-- **The tie under the counts survives the allocation of an object** that meets its condition, with
the counts and without them. -/
theorem GatedCountedTie.keepsAllocation [ObjectReading] (counts strings thunks : Prop) :
    KeepsAllocation (GatedCountedTie.Fresh counts strings thunks)
      (GatedCountedTie counts strings thunks) :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh tied =>
    ⟨GatedRouteTieAt.keepsAllocation _ strings thunks relation heap_eq extension frontier agrees
        isFresh.1 tied.1,
      fun used => CountsReady.keepsAllocation 0 relation heap_eq extension frontier agrees
        (isFresh.2 used) (tied.2 used)⟩

end CertiLean.Tactic.Certify.ArrayCall
