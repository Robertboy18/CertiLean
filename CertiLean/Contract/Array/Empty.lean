/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Contract
import CertiLean.Simulation.Contract.Row
import CertiLean.Source.Claim.ArrayRep

/-!
# The contract of `lean_mk_empty_array_with_capacity`

`Array.mkEmpty` and `Array.emptyWithCapacity` are `lean_mk_empty_array_with_capacity`
(lean.h:1094-1097), a static inline function of `lean.h`: on a scalar capacity it returns
`lean_alloc_array(0, lean_unbox(capacity))` (lean.h:1033-1039), which allocates the object with
`lean_alloc_object` and stores the header, `m_size` and `m_capacity`. `lean_alloc_object` is the
allocator of the runtime, compiled C outside `lean.h`, so this module states the whole allocation
as a contract, as the closure layer states `lean_alloc_closure`: the result is the fresh block of
the memory model `Source.Claim.arrayAllocationMemory`. A non-scalar capacity (the panic branch) and
a capacity whose object size overflows (the checked arithmetic panics) have no admitted result.

* `arrayAllocationMemory_preservesExistingBlocks`: the allocation preserves every block that
  existed before.
* `ArrayEmptyAllocates`: the rule, on the boxed capacity `lean_box(capacity)`.
* `arrayEmptyEntry`: the entry
  `lean_object * lean_mk_empty_array_with_capacity(lean_object *)` with that rule (the rule reads
  no MPZ object, so it ignores the ghost).
* `ArrayEmptyAllocates.det`: the rule is deterministic.
* `arrayEmptyModel`, `arrayEmpty_model`: an implementation that meets the rule, the allocation at
  the unboxed capacity, on every boxed capacity whose object size fits; `includesOf_arrayEmpty`
  says that the runtime extended by the entry includes the contract (`ContractLayer.IncludesOf`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset arrayAllocationMemory arrayAllocationMemory_exists
  taggedWord_injective)

/-- `lean_alloc_array(0, capacity)` in the model `arrayAllocationMemory` preserves every block that
existed before: it allocates a fresh block and stores only into it. -/
theorem arrayAllocationMemory_preservesExistingBlocks {memory finalMemory : Memory.State}
    {capacity : Nat} (allocated : arrayAllocationMemory memory capacity = some finalMemory) :
    memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨blockMemory, mallocEquation, rest⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨counted, countedStore, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨headed, headedStore, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨sized, sizedStore, capacityStore⟩ := Option.bind_eq_some_iff.mp rest
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  exact ((((Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh
    countedStore).store fresh headedStore).store fresh sizedStore).store fresh capacityStore

/-- The `m_rc` field of the fresh array of `arrayAllocationMemory` is a writable 32-bit location:
its store succeeds, and the later stores keep every access permission. -/
theorem arrayAllocationMemory_countWritable {memory finalMemory : Memory.State} {capacity : Nat}
    (allocated : arrayAllocationMemory memory capacity =
      some finalMemory) :
    finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true := by
  simp only [arrayAllocationMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨_, -, counted, countedStore, headed, headedStore, sized, sizedStore, capacityStore⟩ :=
    allocated
  rw [Memory.State.validAccess_store capacityStore, Memory.State.validAccess_store sizedStore,
    Memory.State.validAccess_store headedStore, Memory.State.validAccess_store countedStore]
  exact Memory.State.validAccess_of_store countedStore

/--
The calls of `lean_object * lean_mk_empty_array_with_capacity(b_lean_obj_arg capacity)` that the
contract admits: the argument is `lean_box(capacity)` (`taggedWord`) of a capacity below the
small-natural bound whose object size `arrayDataOffset + 8 * capacity` fits in 64 bits; the final
memory is `arrayAllocationMemory memory capacity`, the empty array of that capacity at the block
`memory.nextBlock`, and the result points to offset 0 of that block.
-/
def ArrayEmptyAllocates (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ capacity, arguments = [.long (taggedWord capacity)] ∧
    capacity < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
    arrayDataOffset + 8 * capacity < UInt64.size ∧
    arrayAllocationMemory memory capacity = some finalMemory ∧
    result = .pointer memory.nextBlock Offset.zero

/-- The registry entry of `lean_object * lean_mk_empty_array_with_capacity(lean_object *)`, with
the rule `ArrayEmptyAllocates` at every ghost. -/
def arrayEmptyEntry : Entry where
  spec :=
    ⟨"lean_mk_empty_array_with_capacity",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayEmptyAllocates

/-- The rule is deterministic: the arguments and the memory fix the result and the final memory
(`taggedWord` is injective below the small-natural bound). -/
theorem ArrayEmptyAllocates.det {arguments : List Value} {memory finalMemory finalMemory' :
    Memory.State} {result result' : Value}
    (call : ArrayEmptyAllocates arguments memory result finalMemory)
    (call' : ArrayEmptyAllocates arguments memory result' finalMemory') :
    result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨capacity, rfl, small, -, allocated, rfl⟩ := call
  obtain ⟨capacity', same, small', -, allocated', rfl⟩ := call'
  obtain rfl : capacity = capacity' := taggedWord_injective small small' (by simpa using same)
  exact ⟨rfl, Option.some.inj (allocated.symm.trans allocated')⟩

/-- A model implementation of `lean_mk_empty_array_with_capacity` on a scalar: the allocation
`arrayAllocationMemory` at the unboxed capacity (the word shifted right by one); the result is the
pointer to the fresh block. -/
def arrayEmptyModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.long word] => (arrayAllocationMemory memory (word.toNat / 2)).map fun final =>
      (.pointer memory.nextBlock Offset.zero, final)
  | _ => none

/-- **NON-VACUITY of `ArrayEmptyAllocates`.** For every memory and every capacity below the
small-natural bound whose object size fits in 64 bits, the model implementation `arrayEmptyModel`
returns a result and a final memory on `lean_box(capacity)`, and the rule admits them. -/
theorem arrayEmpty_model (memory : Memory.State) {capacity : Nat}
    (small : capacity < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (fits : arrayDataOffset + 8 * capacity < UInt64.size) :
    ∃ result finalMemory,
      arrayEmptyModel memory [.long (taggedWord capacity)] = some (result, finalMemory) ∧
        ArrayEmptyAllocates [.long (taggedWord capacity)] memory result finalMemory := by
  obtain ⟨finalMemory, allocated, -⟩ := arrayAllocationMemory_exists memory fits
  have bound : CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 = 2 ^ 63 := rfl
  have unboxed : (taggedWord capacity).toNat / 2 = capacity := by
    rw [bound] at small
    simp only [taggedWord, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨_, finalMemory, by simp [arrayEmptyModel, unboxed, allocated],
    capacity, rfl, small, fits, allocated, rfl⟩

/-- **The extended runtime includes the contract.** The runtime that extends `base` by the calls
of `arrayEmptyEntry` at `ghost` (`ContractLayer.Call`) includes the contract of
`lean_mk_empty_array_with_capacity` at `ghost`, for every base runtime and every ghost. -/
theorem includesOf_arrayEmpty (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [arrayEmptyEntry]
      (externalUnion base (ContractLayer.Call [arrayEmptyEntry] ghost base)) ghost := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact Or.inr (.entry member external_eq trace_eq rule)

/-! The contract row of `lean_mk_empty_array_with_capacity`: the entry `arrayEmptyEntry`, met by
`arrayEmptyModel` (`arrayEmpty_model`), for `Array.mkEmpty` and `Array.emptyWithCapacity`. -/
attribute [contract_row "lean_mk_empty_array_with_capacity" arrayEmpty_model Array.mkEmpty
  Array.emptyWithCapacity] arrayEmptyEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
