/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Replicate
public import CertiLean.Tactic.Certify.Array.WriteCall

/-!
# The calls that make an array

`lean_mk_empty_array_with_capacity` and `lean_mk_array` allocate an array with one reference. This
file proves that their contracts refine the source allocations, at every tie that has the laws of a
new array (`NewArrayLaws`).

* `NewArrayLaws.empty`: **the empty array** of `Array.mkEmpty` and `Array.emptyWithCapacity`.
* `NewArrayLaws.replicate`: **the array of `size` copies of a value** of `Array.replicate`, with the
  increment of the count of that value by `size - 1`, so under the counts.

All results hold for every world, state, memory, tie, capacity, size and value.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.NewArrayLaws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (NewArray)
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (arrayAllocationMemory_exists)
open CertiLean.Source.Model (CapacityFits arrayObject)

variable
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {state later : CertiLean.Runtime.State}

/-- **The contract of `lean_mk_empty_array_with_capacity` refines the allocation of an empty
array.** -/
theorem empty (laws : NewArrayLaws fresh good) {capacity : Nat} (fits : CapacityFits capacity) :
    RuleRefines good ids Contract.ArrayEmptyAllocates [.tagged capacity] state
      (state.allocate (arrayObject capacity [])).1 (.heap state.next) := by
  intro reserved allocation memory words relation held reservedValid related
  cases related with
  | cons head rest =>
    cases rest
    obtain ⟨small, rfl⟩ := head.bound_of_tagged
    obtain ⟨laterMemory, allocated, -⟩ := arrayAllocationMemory_exists memory fits
    obtain ⟨steps, pointer⟩ := laws.allocate (elements := []) relation held reservedValid
      (Nat.zero_le _) nofun (NewArray.of_allocation fits allocated)
      (fun _ below => absurd below (Nat.not_lt_zero _)) .nil
    exact ⟨_, _, laterMemory, ⟨capacity, rfl, small, fits, allocated, rfl⟩, steps, pointer⟩

/-- **The contract of `lean_mk_array` refines the allocation of an array of `size` copies of a
value** and the increment of the count of the value by `size - 1`, at every tie that survives an
increment. The value is tagged, or the increment is one that `lean_inc_n` makes in one step
(`LEAN_RC_INC_MAX`). -/
theorem replicate (laws : NewArrayLaws fresh good) (increments : KeepsIncrementZero good)
    {size : Nat} {value : CertiLean.Runtime.Value}
    (fits : CapacityFits size) (object : value.IsObject)
    (bound : (∃ payload, value = .tagged payload) ∨ 0 < size ∧ size - 1 ≤ 0x10000)
    (increment : CertiLean.Runtime.Increment value (size - 1) true false
      (state.allocate (arrayObject size (List.replicate size value))).1 later) :
    RuleRefines (WithCounts 0 good) ids Contract.ArrayReplicate [.tagged size, value] state later
      (.heap state.next) := by
  intro reserved allocation memory words relation held reservedValid related
  cases related with
  | cons head tail =>
    cases tail with
    | @cons _ element _ _ copied rest =>
      cases rest
      obtain ⟨small, rfl⟩ := head.bound_of_tagged
      have objects : CertiLean.Runtime.allObjectValues (List.replicate size value) :=
        fun _ member => by rw [List.eq_of_mem_replicate member]; exact object
      have elements : allocation.ArgumentsRelation (List.replicate size value)
          (List.replicate size element) :=
        .of_getElem (by simp) fun _ _ _ => by simpa using copied
      obtain ⟨allocated, equation, -⟩ := arrayAllocationMemory_exists memory fits
      obtain ⟨pushed, pushes, array, slots⟩ :=
        (NewArray.of_allocation fits equation).pushes (values := []) (List.replicate size element)
          (by simp) (elements.canonical objects) fun _ below => absurd below (Nat.not_lt_zero _)
      obtain ⟨steps, pointer⟩ := laws.withCounts.allocate (capacity := size) relation held
        reservedValid (by simp) objects (by simpa using array) (by simpa using slots) elements
      cases increment with
      | taggedChecked payload =>
        obtain ⟨below, rfl⟩ := copied.bound_of_tagged
        exact ⟨_, _, pushed, ⟨size, _, allocated, pushed, rfl, small, fits, equation, pushes,
          .inl ⟨payload, below, rfl, rfl⟩, rfl⟩, steps, pointer⟩
      | @heap found address _ _ _ lookup =>
        obtain ⟨positive, room⟩ := bound.resolve_left fun ⟨_, same⟩ => by cases same
        have amount : (USize.ofNat (size - 1)).toNat = size - 1 :=
          USize.toNat_ofNat_of_lt_32 (by omega)
        obtain ⟨laterMemory, more, target⟩ := StepsTo.exists_incrementTarget increments
          (amount := USize.ofNat (size - 1)) (value := .heap address)
          (by
            rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX, amount]
            exact room)
          steps.relation steps.tied (by rw [amount]; exact .heap lookup)
        obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp (copied.transport steps.extension)
        exact ⟨_, _, laterMemory, ⟨size, _, allocated, pushed, rfl, small, fits, equation, pushes,
          .inr ⟨_, rfl, positive, target⟩, rfl⟩, steps.trans more, pointer⟩

end CertiLean.CompCert.V318.Concrete.Runtime.NewArrayLaws
