/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Empty
public import CertiLean.Contract.Array.Push
public import CertiLean.Simulation.Concrete.Layers.RefCountFunctional

/-!
# The contract of `lean_mk_array`

`Array.replicate n v` is `lean_mk_array(n, v)` (lean.h:1227), compiled C++ of the runtime,
outside `lean.h`, so this module states what it does as a contract, in the style of
`Contract.Entry`. On a scalar size `n` whose object size fits, the C function allocates an array
object of size and capacity `n` (`m_rc = 1`, the tag `LeanArray`), stores `v` into each of its `n`
slots and then, when `v` is a heap object, adds `n - 1` references to it (or releases it at
`n = 0`). The memory after the stores is that of the empty array of capacity `n`
(`Source.Claim.arrayAllocationMemory`) after `n` in-place pushes of `v` (`ArrayPushes`), which
store the same slots and the size word `n`; at a scalar element `lean_box(k)` it is the final
memory, and at a pointer element with `0 < n` the final memory is the count write of
`lean_inc_ref_n(v, n - 1)` on it (`RefCountRuntimeLayer.IncrementMemory`).

* `ArrayPushInPlace.model`, `ArrayPushes.foldlM`, `ArrayPushes.det`: an admitted push is the
  result of the model `arrayPushModel`, so a sequence of admitted pushes is the fold of the
  model, and it is deterministic; `ArrayPushes.validAccess`,
  `ArrayPushes.preservesExistingBlocks`: it keeps every access permission and, on a fresh block,
  every earlier block.
* `ArrayReplicate`: the rule, on `lean_box(size)` with `size` below the small-natural bound and
  `arrayDataOffset + 8 * size` below `2 ^ 64`, and either `lean_box(k)` with `k` below that bound
  or a pointer to offset 0 of a block with `0 < size`, whose count it increments by `size - 1`.
* `arrayReplicateEntry`: the entry `lean_object * lean_mk_array(lean_object *, lean_object *)`
  with that rule (the rule reads no MPZ object, so it ignores the ghost).
* `ArrayReplicate.det`: the rule is deterministic (`IncrementMemory.functional` at a pointer).
* `arrayReplicateModel`, `arrayReplicate_model`: an implementation, the allocation at the unboxed
  size followed by the pushes of the model `arrayPushModel`, meets the rule on every such pair of
  arguments for scalar elements (`lean_box(k)`), and the final array, at the valid block
  `memory.nextBlock`, represents
  `List.replicate size (lean_box k)` (`arrayRep valueRep`) with `m_rc = 1`.
* `arrayReplicate_pointer`: the rule admits a call on a pointer to every valid block whose count
  field holds a count word and is writable, at `0 < size`.

## Not covered

A pointer element at `n = 0` (which the C function releases), a size that is not a scalar or
whose object size overflows (the C function panics) have no admitted result. The model
implementation `arrayReplicateModel` covers the scalar element only; at a pointer element the rule
is met by `arrayReplicate_pointer`, with no model implementation.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArrayWritable arrayRep valueRep
  arrayAllocationMemory taggedWord_injective)

/-- An admitted push is the result of the model implementation `arrayPushModel`. -/
theorem ArrayPushInPlace.model {memory finalMemory : Memory.State} {a x result : Value}
    (call : ArrayPushInPlace [a, x] memory result finalMemory) :
    arrayPushModel memory [a, x] = some (result, finalMemory) := by
  obtain ⟨block, size, capacity, x', same, fields, -, -, -, stores, rfl⟩ := call
  obtain ⟨rfl, rfl⟩ : a = .pointer block Offset.zero ∧ x = x' := by simpa using same
  have sized : (UInt64.ofNat size).toNat = size := by
    obtain ⟨-, -, -, le, fits⟩ := fields
    unfold arrayDataOffset at fits
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  simp [arrayPushModel, fields.2.1, sized, stores]

/-- A sequence of admitted pushes is the fold of the model implementation `arrayPushModel`. -/
theorem ArrayPushes.foldlM {a : Value} {xs : List Value} {memory finalMemory : Memory.State}
    (pushes : ArrayPushes a xs memory finalMemory) :
    xs.foldlM (fun m y => (arrayPushModel m [a, y]).map Prod.snd) memory = some finalMemory := by
  induction pushes with
  | nil => rfl
  | cons call _ rest => simp [List.foldlM_cons, call.model, rest]

/-- A sequence of admitted pushes is deterministic. -/
theorem ArrayPushes.det {a : Value} {xs : List Value} {memory finalMemory finalMemory' :
    Memory.State} (pushes : ArrayPushes a xs memory finalMemory)
    (pushes' : ArrayPushes a xs memory finalMemory') : finalMemory = finalMemory' :=
  Option.some.inj (pushes.foldlM.symm.trans pushes'.foldlM)

/-- A sequence of admitted pushes keeps every access permission. -/
theorem ArrayPushes.validAccess {a : Value} {xs : List Value} {memory finalMemory : Memory.State}
    (pushes : ArrayPushes a xs memory finalMemory) (chunk : Clight.MemoryChunk) (block : Block)
    (offset : Int) (permission : Memory.Permission) :
    finalMemory.validAccess chunk block offset permission =
      memory.validAccess chunk block offset permission := by
  induction pushes with
  | nil => rfl
  | cons call _ rest =>
      obtain ⟨_, _, _, _, -, -, -, -, -, stores, -⟩ := call
      obtain ⟨filled, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
      rw [rest, Memory.State.validAccess_store finalStore,
        Memory.State.validAccess_store filledStore]

/-- Pushes on a block that is not valid in `earlier` keep every block of `earlier` that the
memory they start from keeps. -/
theorem ArrayPushes.preservesExistingBlocks {earlier memory finalMemory : Memory.State}
    {block : Block} {xs : List Value} (fresh : ¬ earlier.validBlock block)
    (pushes : ArrayPushes (.pointer block Offset.zero) xs memory finalMemory)
    (preservation : earlier.PreservesExistingBlocks memory) :
    earlier.PreservesExistingBlocks finalMemory := by
  induction pushes with
  | nil => exact preservation
  | cons call _ rest =>
      obtain ⟨block', _, _, _, same, -, -, -, -, stores, -⟩ := call
      obtain rfl : block = block' := (by simpa using same : block = block' ∧ _).1
      obtain ⟨filled, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
      exact rest ((preservation.store fresh filledStore).store fresh finalStore)

/--
The calls of `lean_object * lean_mk_array(lean_obj_arg n, lean_obj_arg v)` that the contract
admits: `n` is `lean_box(size)` (`taggedWord`) of a size below the small-natural bound whose object
size `arrayDataOffset + 8 * size` fits in 64 bits. The memory `pushed` is the empty array of
capacity `size` at the block `memory.nextBlock` (`arrayAllocationMemory`) after the in-place
pushes of `size` copies of `v` (`ArrayPushes`); the result points to offset 0 of that block. The
final memory is `pushed` when `v` is `lean_box(k)` of `k` below the bound, and, when `v` points to
offset 0 of a block and `0 < size`, that of `lean_inc_ref_n(v, size - 1)` on `pushed`
(`RefCountRuntimeLayer.IncrementMemory`), the `lean_inc_n` with which the C function gives the
array its other `size - 1` references.
-/
def ArrayReplicate (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ size element allocated pushed, arguments = [.long (taggedWord size), element] ∧
    size < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
    arrayDataOffset + 8 * size < UInt64.size ∧
    arrayAllocationMemory memory size = some allocated ∧
    ArrayPushes (.pointer memory.nextBlock Offset.zero) (List.replicate size element) allocated
      pushed ∧
    ((∃ k, k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
        element = .long (taggedWord k) ∧ finalMemory = pushed) ∨
      ∃ block, element = .pointer block Offset.zero ∧ 0 < size ∧
        RefCountRuntimeLayer.IncrementMemory pushed block (USize.ofNat (size - 1)) finalMemory) ∧
    result = .pointer memory.nextBlock Offset.zero

/-- The registry entry of `lean_object * lean_mk_array(lean_object *, lean_object *)`, with the
rule `ArrayReplicate` at every ghost. -/
def arrayReplicateEntry : Entry where
  spec :=
    ⟨"lean_mk_array",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := ArrayReplicate

/-- The rule is deterministic: the arguments and the memory fix the result and the final memory
(`taggedWord` is injective below the small-natural bound, the pushes are deterministic, and so is
the count write, `RefCountRuntimeLayer.IncrementMemory.functional`). -/
theorem ArrayReplicate.det {arguments : List Value} {memory finalMemory finalMemory' :
    Memory.State} {result result' : Value}
    (call : ArrayReplicate arguments memory result finalMemory)
    (call' : ArrayReplicate arguments memory result' finalMemory') :
    result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨size, element, allocated, pushed, rfl, small, -, allocation, pushes, effect, rfl⟩ := call
  obtain ⟨size', element', allocated', pushed', same, small', -, allocation', pushes', effect',
    rfl⟩ := call'
  obtain ⟨sizeSame, rfl⟩ : taggedWord size = taggedWord size' ∧ element = element' := by
    simpa using same
  obtain rfl := taggedWord_injective small small' sizeSame
  obtain rfl := Option.some.inj (allocation.symm.trans allocation')
  obtain rfl := pushes.det pushes'
  refine ⟨rfl, ?_⟩
  rcases effect with ⟨k, -, rfl, rfl⟩ | ⟨block, rfl, -, increment⟩ <;>
    rcases effect' with ⟨k', -, same', rfl⟩ | ⟨block', same', -, increment'⟩
  · rfl
  · cases same'
  · cases same'
  · cases same'
    exact increment.functional increment'

/-- A model implementation of `lean_mk_array` on a scalar size and a scalar element: the
allocation `arrayAllocationMemory` at the unboxed size (the word shifted right by one), then that
many pushes of the element by the model `arrayPushModel`; the result is the pointer to the fresh
block. -/
def arrayReplicateModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.long word, .long x] => (arrayAllocationMemory memory (word.toNat / 2)).bind fun allocated =>
      ((List.replicate (word.toNat / 2) (.long x)).foldlM
          (fun m y => (arrayPushModel m [.pointer memory.nextBlock Offset.zero, y]).map Prod.snd)
          allocated).map fun final => (.pointer memory.nextBlock Offset.zero, final)
  | _ => none

/-- **NON-VACUITY of `ArrayReplicate`.** For every memory, every size below the small-natural
bound whose object size fits in 64 bits and every `k` below that bound, the model implementation
`arrayReplicateModel` returns a result and a final memory on `lean_box(size)` and `lean_box(k)`,
the rule admits them, and the final array at the valid block `memory.nextBlock` represents
`size` copies of `lean_box(k)` by `arrayRep valueRep`, with the fields of size and capacity
`size`, `m_rc = 1` and its size word and slots writable. -/
theorem arrayReplicate_model (memory : Memory.State) {size k : Nat}
    (small : size < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (smallK : k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (fits : arrayDataOffset + 8 * size < UInt64.size) :
    ∃ finalMemory,
      arrayReplicateModel memory [.long (taggedWord size), .long (taggedWord k)] =
          some (.pointer memory.nextBlock Offset.zero, finalMemory) ∧
        ArrayReplicate [.long (taggedWord size), .long (taggedWord k)] memory
          (.pointer memory.nextBlock Offset.zero) finalMemory ∧
        (arrayRep valueRep).holds finalMemory (List.replicate size (.long (taggedWord k)))
          (.pointer memory.nextBlock Offset.zero) ∧
        finalMemory.validBlock memory.nextBlock ∧
        ArrayFields finalMemory memory.nextBlock size size ∧
        finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) ∧
        ArrayWritable finalMemory memory.nextBlock size := by
  obtain ⟨allocated, finalMemory, allocation, pushes, rep, valid, fields, exclusive, writable⟩ :=
    arrayLiteral_exists memory (List.replicate size (.long (taggedWord k)))
      (by rw [List.length_replicate]; exact fits)
      (fun y member => by rw [List.eq_of_mem_replicate member]; trivial)
  rw [List.length_replicate] at allocation fields writable
  have unboxed : (taggedWord size).toNat / 2 = size := by
    rw [MpzGhost.taggedWord_toNat small]
    omega
  refine ⟨finalMemory, ?_, ⟨size, _, allocated, finalMemory, rfl, small, fits, allocation, pushes,
    Or.inl ⟨k, smallK, rfl, rfl⟩, rfl⟩, rep, valid, fields, exclusive, writable⟩
  simp [arrayReplicateModel, unboxed, allocation, pushes.foldlM]

/-- **NON-VACUITY of the pointer case of `ArrayReplicate`.** For every memory, every size below
the small-natural bound with `0 < size` whose object size fits in 64 bits and every valid block
whose `m_rc` field holds a count word and is writable, the rule admits a final memory on
`lean_box(size)` and the pointer to that block: the allocation and the pushes of
`arrayLiteral_exists` keep the block (`ArrayPushes.preservesExistingBlocks`), and the count write of
`lean_inc_ref_n(v, size - 1)` exists (`RefCountRuntimeLayer.exists_incrementMemory`). -/
theorem arrayReplicate_pointer (memory : Memory.State) {size : Nat} {block : Block} {rc : Int32}
    (small : size < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (fits : arrayDataOffset + 8 * size < UInt64.size) (positive : 0 < size)
    (old : memory.validBlock block) (count : DecRef.CountAt memory block Offset.zero rc)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    ∃ finalMemory, ArrayReplicate [.long (taggedWord size), .pointer block Offset.zero] memory
      (.pointer memory.nextBlock Offset.zero) finalMemory := by
  obtain ⟨allocated, pushed, allocation, pushes, -⟩ :=
    arrayLiteral_exists memory (List.replicate size (.pointer block Offset.zero))
      (by rw [List.length_replicate]; exact fits)
      (fun y member => by rw [List.eq_of_mem_replicate member]; trivial)
  rw [List.length_replicate] at allocation
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    unfold Memory.State.validBlock
    omega
  have preservation := pushes.preservesExistingBlocks fresh
    (arrayAllocationMemory_preservesExistingBlocks allocation)
  have count' : DecRef.CountAt pushed block Offset.zero rc := by
    unfold DecRef.CountAt
    rw [← preservation.load old]
    exact count
  have writable' : pushed.validAccess .int32 block 0 .writable = true := by
    rw [← (preservation.agrees block old).validAccess]
    exact writable
  obtain ⟨finalMemory, effect⟩ :=
    RefCountRuntimeLayer.exists_incrementMemory (n := USize.ofNat (size - 1)) count' writable'
  exact ⟨finalMemory, size, _, allocated, pushed, rfl, small, fits, allocation, pushes,
    Or.inr ⟨block, rfl, positive, effect⟩, rfl⟩

/-! The contract row of `lean_mk_array`: the entry `arrayReplicateEntry`, met by
`arrayReplicateModel` (`arrayReplicate_model`), for `Array.replicate`. -/
attribute [contract_row "lean_mk_array" arrayReplicate_model Array.replicate] arrayReplicateEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
