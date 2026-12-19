/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.ArrayTie
import CertiLean.Simulation.Concrete.Body.OnceArray

/-! # Clearing a reference count in array memory

The store is a separate operation here. The constructor-only persistence
walk can consume the result but cannot perform this first store on a counted
array, as shown by `Contract.ArrayEmptyAllocates.noMark`.
-/

namespace CertiLean.Tactic.Certify.ArrayCall
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim (arrayDataOffset arrayAllocationMemory_exists)

/-- A successful zero store preserves the block for every nonexclusive
count projection. The header and slots start after the four-byte store. -/
private theorem ArrayBlock.afterCountStore {memory marked : Memory.State} {block : Block}
    {before after : CertiLean.Runtime.RefCount} {size capacity : Nat} {values : List Value}
    (array : ArrayBlock memory block before size capacity values)
    (store : memory.store .int32 block 0 (.int 0) = some marked)
    (nonexclusive : after ≠ .singleThreaded 1) :
    ArrayBlock marked block after size capacity values := by
  refine array.count ?_ ?_ (fun h => (nonexclusive h).elim)
  · intro chunk offset ge
    exact Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize]; omega)
  · intro chunk offset
    rw [Memory.State.validAccess_store store]

/-- Clearing the reference count preserves all array elements, the header,
size, capacity and access rights. Child objects are unchanged by this store. -/
theorem ArrayBlock.clearCount {memory : Memory.State} {block : Block}
    {references : CertiLean.Runtime.RefCount} {size capacity : Nat} {values : List Value}
    (array : ArrayBlock memory block references size capacity values)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    ∃ marked, memory.store .int32 block 0 (.int 0) = some marked ∧
      marked.load .int32 block 0 = some (.int 0) ∧
      ArrayBlock marked block .uncounted size capacity values := by
  obtain ⟨marked, store⟩ := memory.store_exists_of_validAccess _ _ _ (.int 0) writable
  refine ⟨marked, store, ?_, array.afterCountStore store (by intro h; cases h)⟩
  rw [Memory.State.load_store_same store]
  rfl

/-- A fresh empty array has no child obligations. After the count store
the existing persistence walk accepts every subsequent read immediately. -/
theorem clearFreshArray {memory finalMemory : Memory.State} {capacity : Nat}
    (allocated : CertiLean.Source.Claim.arrayAllocationMemory memory capacity = some finalMemory)
    (fits : CertiLean.Source.Claim.arrayDataOffset + 8 * capacity < UInt64.size) :
    ∃ marked, finalMemory.store .int32 memory.nextBlock 0 (.int 0) = some marked ∧
      ArrayBlock marked memory.nextBlock .uncounted 0 capacity [] ∧
      ∀ input, MarkPersistentMemoryRun input [.pointer memory.nextBlock Offset.zero] marked [] marked := by
  obtain ⟨_, allocEq, fields, count, writable, _⟩ := arrayAllocationMemory_exists memory fits
  rw [allocated] at allocEq
  cases allocEq
  have array : ArrayBlock finalMemory memory.nextBlock (.singleThreaded 1) 0 capacity [] :=
    ⟨fields, rfl, fun _ h => by simp at h, writable, fun _ => count⟩
  obtain ⟨marked, store, zero, kept⟩ := array.clearCount (arrayAllocationMemory_countWritable allocated)
  exact ⟨marked, store, kept, fun _ => .tail (.persistent zero) (.refl _ _)⟩

/-- The LeanArray loop in Lean 4.37's lean_mark_persistent (object.cpp:604–608).
Push occupied slots in ascending order, with the top of the stack at the head.
The loop reads the size at offset 8 and never consults the capacity. -/
def pushArrayChildren (memory : Memory.State) (block : Block) (rest : List Value) :
    Option (List Value) := do
  let .long n ← memory.load .int64 block 8 | none
  (List.range n.toNat).foldlM (fun stack i => do
    let child ← memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int)
    return child :: stack) rest

/-- After the first i loads the stack has exactly the reversed prefix above rest.
The array size fits in a machine word because the allocated block fits. -/
theorem ArrayBlock.pushChildren {memory : Memory.State} {block : Block}
    {references : CertiLean.Runtime.RefCount} {size capacity : Nat} {values : List Value}
    (array : ArrayBlock memory block references size capacity values) (rest : List Value) :
    pushArrayChildren memory block rest = some (values.reverse ++ rest) := by
  obtain ⟨⟨_, loaded, _, bound, fits⟩, length, slots, _, _⟩ := array
  have loadedPrefix (n : Nat) (le : n ≤ values.length) :
      (List.range n).foldlM (fun stack i => do
        let child ← memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int)
        return child :: stack) rest = some ((values.take n).reverse ++ rest) := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ, List.foldlM_append, ih (by omega),
        List.take_succ_eq_append_getElem le]
      rw [List.reverse_append]
      simp [-Int.natCast_add, slots i le]
  unfold pushArrayChildren
  rw [loaded]
  have exactSize : (UInt64.ofNat size).toNat = size :=
    UInt64.toNat_ofNat_of_lt' (by unfold arrayDataOffset at fits; omega)
  subst size
  simpa [exactSize] using loadedPrefix values.length (Nat.le_refl _)

/-- Indexed element relations for equal-length arrays also relate their worklists. -/
theorem worklistOfSlots {blocks : SourceAddress → Block}
    {elements : List SourceValue} {values : List Value}
    (length : elements.length = values.length)
    (related : ∀ i (he : i < elements.length) (hv : i < values.length),
      ValueRelation blocks elements[i] values[i]) :
    ObjectWorklistRelation blocks elements values := by
  induction elements generalizing values with
  | nil => cases values <;> simp_all [ObjectWorklistRelation.nil]
  | cons element elements ih =>
    cases values with
    | nil => simp at length
    | cons value values =>
      refine .cons (related 0 (by simp) (by simp)) (ih (by simpa using length) ?_)
      intro i he hv
      exact related (i+1) (by simpa using he) (by simpa using hv)

/-- Clearing the count before loading the occupied slots preserves their values.
The resulting worklist corresponds to the source array's children above the old
stack. This is a property of the loads and store, independent of the walk rules. -/
theorem ArrayTieAt.clearCount_pushChildren
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {size capacity : Nat} {elements sources : List SourceValue} {rest : List Value}
    (tie : ArrayTieAt count allocation state memory)
    (lookup : state.heap address = some object)
    (payload : object.payload = .array size capacity elements)
    (length : elements.length = size)
    (writable : memory.validAccess .int32 (allocation.embedding address) 0 .writable = true)
    (tail : ObjectWorklistRelation allocation.embedding.toBlock sources rest) :
    ∃ marked values,
      ArrayBlock memory (allocation.embedding address) (count object) size capacity values ∧
      memory.store .int32 (allocation.embedding address) 0 (.int 0) = some marked ∧
      marked.load .int32 (allocation.embedding address) 0 = some (.int 0) ∧
      ArrayBlock marked (allocation.embedding address) .uncounted size capacity values ∧
      pushArrayChildren marked (allocation.embedding address) rest = some (values.reverse ++ rest) ∧
      ObjectWorklistRelation allocation.embedding.toBlock (elements.reverse ++ sources)
        (values.reverse ++ rest) := by
  obtain ⟨values, array, related⟩ := tie address object size capacity elements lookup payload
  obtain ⟨marked, store, zero, kept⟩ := array.clearCount writable
  refine ⟨marked, values, array, store, zero, kept, kept.pushChildren rest, ?_⟩
  exact (worklistOfSlots (length.trans array.2.1.symm)
    fun i he hv => (related i he hv).representation).reverse.append tail

/-- The array tie survives a zero count store and the matching source update.
The count projection must not classify the marked object as exclusive, since
that would require the new count word to be one. The allocation relation
separates every other object's block from the store. -/
theorem ArrayTieAt.clearCount
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory marked : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (tie : ArrayTieAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (lookup : state.heap address = some object)
    (store : memory.store .int32 (allocation.embedding address) 0 (.int 0) = some marked)
    (nonexclusive : count (object.withReferences .uncounted) ≠ .singleThreaded 1) :
    ArrayTieAt count allocation (state.replaceObject address (object.withReferences .uncounted))
      marked := by
  have route : GatedRouteTieAt count False False allocation state memory :=
    ⟨tie, False.elim⟩
  refine (route.replaceObject (replacement := object.withReferences .uncounted)
    relation lookup (fun _ ne => Memory.State.store_agreesAt_of_ne ne store)
    ?_ False.elim False.elim).1
  intro size capacity elements payload
  obtain ⟨values, array, related⟩ := tie address object size capacity elements lookup payload
  exact ⟨values, array.afterCountStore store nonexclusive, related⟩

end CertiLean.Tactic.Certify.ArrayCall
