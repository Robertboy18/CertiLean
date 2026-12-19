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
open CertiLean.Source.Claim (arrayAllocationMemory_exists)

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
  refine ⟨marked, store, ?_, array.count ?_ ?_ (by intro h; cases h)⟩
  · rw [Memory.State.load_store_same store]
    rfl
  · intro chunk offset ge
    exact Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize]; omega)
  · intro chunk offset
    rw [Memory.State.validAccess_store store]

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

end CertiLean.Tactic.Certify.ArrayCall
