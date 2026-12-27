/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Copy
public import CertiLean.Contract.Array.Pop
public import CertiLean.Contract.Array.Set
public import CertiLean.Contract.Array.Swap

/-!
# What a write into an array in place leaves

Every function of the runtime that writes an array in place stores 8-byte words into its block: the
size at byte 8 and slots from byte 24 on.

* `ArrayStores`: such stores, in any order. They keep the frontier, every other block, and the
  header of the array (`ArrayStores.frontier`, `ArrayStores.agrees`, `ArrayStores.kept`).
* `ArrayWritten block capacity values memory later`: such stores lead from `memory` to `later`, which
  has an array with the slots `values` and the same capacity at `block`.
* `ArrayWritten.exists_set`, `ArrayWritten.exists_resize`: the two stores that the functions are made
  of, a value into a slot and a size, exist on a writable array.
* `ArrayPushInPlace.exists_written`, `ArraySetInPlace.exists_written`,
  `ArrayPopInPlace.exists_written`, `ArraySwapInPlace.exists_written`: **every write in place exists
  on a writable array with one reference**, and leaves the array of the new list of values.
* `DecrementWord`: the effect of `lean_dec` on a word.
* `ArraySetReleases`, `ArrayPopReleases`: **the calls of the store and of the pop on an array with
  one reference, whatever the old element is**: the runtime gives it up with `lean_dec`. A scalar
  object has no count, so the calls in place with a scalar old element are among them
  (`ArraySetInPlace.releases`, `ArrayPopInPlace.releases`).

All results hold for every memory, block, capacity and list of values.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots ArrayWritable)

/-- Stores into the size word (byte 8) and into the slots (from byte 24 on) of the array at
`block`, in any order. -/
inductive ArrayStores (block : Block) : Memory.State → Memory.State → Prop
  | refl (memory : Memory.State) : ArrayStores block memory memory
  | store {memory stored later : Memory.State} {offset : Int} {value : Value} :
      memory.store .int64 block offset value = some stored → offset = 8 ∨ 24 ≤ offset →
        ArrayStores block stored later → ArrayStores block memory later

variable {block : Block} {capacity : Nat} {values : List Value}
  {memory middle later : Memory.State}

namespace ArrayStores

theorem trans (first : ArrayStores block memory middle) (second : ArrayStores block middle later) :
    ArrayStores block memory later := by
  induction first with
  | refl => exact second
  | store stored inside _ ih => exact .store stored inside (ih second)

/-- The stores keep the header of the array: every permission, and the words other than the size
and the slots. -/
theorem kept (stores : ArrayStores block memory later) : ArrayHeaderKept block memory later := by
  induction stores with
  | refl => exact .of_agreesAt (Memory.State.AgreesAt.refl _ _)
  | store stored inside _ ih => exact (ArrayHeaderKept.store stored inside).trans ih

theorem frontier (stores : ArrayStores block memory later) :
    later.nextBlock = memory.nextBlock := by
  induction stores with
  | refl => rfl
  | store stored _ _ ih => exact ih.trans (Memory.State.nextBlock_store stored)

theorem agrees (stores : ArrayStores block memory later) {other : Block}
    (different : other ≠ block) : memory.AgreesAt later other := by
  induction stores with
  | refl => exact Memory.State.AgreesAt.refl _ _
  | store stored _ _ ih => exact (Memory.State.store_agreesAt_of_ne different stored).trans ih

/-- A store into a slot. -/
theorem slot {index : Nat} {value : Value} (stored : memory.store .int64 block
      ((arrayDataOffset + 8 * index : Nat) : Int) value = some later) :
    ArrayStores block memory later :=
  .store stored (.inr (by simp [arrayDataOffset]; omega)) (.refl _)

end ArrayStores

/-- The size word and the slots stay writable. -/
theorem ArrayHeaderKept.writable (kept : ArrayHeaderKept block memory later)
    (writable : ArrayWritable memory block capacity) : ArrayWritable later block capacity :=
  ⟨(kept.validAccess ..).trans writable.1, fun i below =>
    (kept.validAccess ..).trans (writable.2 i below)⟩

/-- **What a write in place leaves**: stores into the size word and the slots lead from `memory` to
`later` (`ArrayStores`), and `block` then holds an array of the capacity `capacity` whose slots hold
`values`. -/
structure ArrayWritten (block : Block) (capacity : Nat) (values : List Value)
    (memory later : Memory.State) : Prop where
  stores : ArrayStores block memory later
  fields : ArrayFields later block values.length capacity
  slots : ArraySlots later block values

/-! ## The two stores -/

/-- The store of a value into a slot below the capacity exists. It keeps the fields and every other
slot. -/
theorem exists_store_slot {size index : Nat} {x : Value}
    (fields : ArrayFields memory block size capacity)
    (writable : ArrayWritable memory block capacity) (below : index < capacity)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    ∃ later,
      memory.store .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) x = some later ∧
        ArrayFields later block size capacity ∧
        later.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) = some x ∧
        ∀ other, other ≠ index →
          later.load .int64 block ((arrayDataOffset + 8 * other : Nat) : Int) =
            memory.load .int64 block ((arrayDataOffset + 8 * other : Nat) : Int) := by
  obtain ⟨later, stored⟩ := Memory.State.store_exists_of_validAccess memory .int64 block _ x
    (writable.2 index below)
  refine ⟨later, stored, (ArrayStores.slot stored).kept.fields fields
      ((Memory.State.load_store_other_same_block stored
        (.inr (by simp [Memory.chunkSize, arrayDataOffset]; omega))).trans fields.2.1)
      fields.2.2.2.1, ?_, fun other different => ?_⟩
  · rw [Memory.State.load_store_same stored, Memory.decode_encode_of_canonical (by rfl) canonical]
  · rcases Nat.lt_or_gt_of_ne different with lower | higher
    · exact Memory.State.load_store_other_same_block stored
        (.inr (by simp [Memory.chunkSize]; omega))
    · exact Memory.State.load_store_other_same_block stored
        (.inl (by simp [Memory.chunkSize]; omega))

/-- **The store of a value into a slot of an array** exists on a writable array, and leaves the
array of the list with that value. -/
theorem ArrayWritten.exists_set {index : Nat} {x : Value}
    (fields : ArrayFields memory block values.length capacity)
    (slots : ArraySlots memory block values) (writable : ArrayWritable memory block capacity)
    (below : index < values.length)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    ∃ later,
      memory.store .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) x = some later ∧
        ArrayWritten block capacity (values.set index x) memory later := by
  obtain ⟨later, stored, laterFields, loaded, others⟩ :=
    exists_store_slot fields writable (Nat.lt_of_lt_of_le below fields.2.2.2.1) canonical
  refine ⟨later, stored, .slot stored, by simpa using laterFields, fun i inside => ?_⟩
  by_cases same : i = index
  · subst same
    rw [loaded, List.getElem_set_self]
  · rw [others i same, List.getElem_set_ne (Ne.symm same)]
    exact slots i (by simpa using inside)

/-- **The store of a size** exists on a writable array, and leaves the array of that size, when the
slots below it hold `values` already. -/
theorem ArrayWritten.exists_resize {size : Nat} (fields : ArrayFields memory block size capacity)
    (writable : ArrayWritable memory block capacity) (slots : ArraySlots memory block values)
    (le : values.length ≤ capacity) :
    ∃ later, memory.store .int64 block 8 (.long (UInt64.ofNat values.length)) = some later ∧
      ArrayWritten block capacity values memory later := by
  obtain ⟨later, stored⟩ := Memory.State.store_exists_of_validAccess memory .int64 block 8
    (.long (UInt64.ofNat values.length)) writable.1
  have stores : ArrayStores block memory later := .store stored (.inl rfl) (.refl _)
  refine ⟨later, stored, stores, stores.kept.fields fields ?_ le, fun i inside => ?_⟩
  · rw [Memory.State.load_store_same stored,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat values.length)) (by rfl) trivial]
  · rw [Memory.State.load_store_other_same_block stored
      (.inl (by simp [Memory.chunkSize, arrayDataOffset]; omega))]
    exact slots i inside

/-! ## The writes -/

section Writes

variable (fields : ArrayFields memory block values.length capacity)
  (slots : ArraySlots memory block values) (writable : ArrayWritable memory block capacity)
  (one : memory.load .int32 block 0 = some (.int Word32.one))
include fields slots writable one

/-- **A push in place** exists on a writable array with one reference and a free slot, and leaves
the list with the pushed value last. -/
theorem ArrayPushInPlace.exists_written {x : Value} (room : values.length < capacity)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    ∃ later, ArrayPushInPlace [.pointer block Offset.zero, x] memory (.pointer block Offset.zero)
        later ∧ ArrayWritten block capacity (values ++ [x]) memory later := by
  obtain ⟨filled, stored, filledFields, last, others⟩ :=
    exists_store_slot fields writable room canonical
  have stores : ArrayStores block memory filled := .slot stored
  obtain ⟨later, sized, written⟩ := ArrayWritten.exists_resize (values := values ++ [x])
    filledFields (stores.kept.writable writable)
    (ArrayPushInPlace.slots ⟨fun i below => others i (Nat.ne_of_lt below), last⟩ slots rfl)
    (by simpa using Nat.succ_le_of_lt room)
  exact ⟨later, ⟨block, _, capacity, x, rfl, fields, room, one, canonical, by
      rw [arrayPushStores, stored]; simpa using sized, rfl⟩,
    stores.trans written.stores, written.fields, written.slots⟩

/-- **A store in place** (`lean_array_fset`, `lean_array_uset`) exists on a writable array with one
reference whose slot of the index holds a scalar object, at every word of the indices that `unword`
reads back. It leaves the list with the stored value at the index. -/
theorem ArraySetInPlace.exists_written {word : Nat → UInt64} {index old : Nat} {x : Value}
    (below : index < values.length) (scalar : values[index] = .long (taggedWord old))
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    ∃ later, ArraySetInPlace word [.pointer block Offset.zero, .long (word index), x] memory
        (.pointer block Offset.zero) later ∧
      ArrayWritten block capacity (values.set index x) memory later := by
  obtain ⟨later, stored, written⟩ :=
    ArrayWritten.exists_set fields slots writable below canonical
  exact ⟨later, ⟨block, _, capacity, index, old, x, rfl, fields, below, one,
    (slots index below).trans (congrArg some scalar), canonical, stored, rfl⟩, written⟩

/-- **A pop in place** exists on a writable array with one reference that is empty or whose last
slot holds a scalar object, and leaves the list without its last value. -/
theorem ArrayPopInPlace.exists_written
    (last : ∀ positive : 0 < values.length, ∃ old,
      values[values.length - 1] = .long (taggedWord old)) :
    ∃ later, ArrayPopInPlace [.pointer block Offset.zero] memory (.pointer block Offset.zero)
        later ∧ ArrayWritten block capacity values.dropLast memory later := by
  rcases Nat.eq_zero_or_pos values.length with empty | positive
  · obtain rfl := List.eq_nil_of_length_eq_zero empty
    exact ⟨memory, ⟨block, 0, capacity, rfl, fields, one, .inl ⟨rfl, rfl⟩, rfl⟩, .refl _, fields,
      slots⟩
  · obtain ⟨old, scalar⟩ := last positive
    obtain ⟨later, sized, written⟩ := ArrayWritten.exists_resize (values := values.dropLast)
      fields writable (fun i inside => by
        rw [List.getElem_dropLast]
        exact slots i (by simp at inside; omega))
      (by have := fields.2.2.2.1; simp; omega)
    exact ⟨later, ⟨block, _, capacity, rfl, fields, one, .inr ⟨old, positive,
      (slots _ (by omega)).trans (congrArg some scalar), by simpa using sized⟩, rfl⟩, written⟩

/-- **A swap in place** (`lean_array_fswap`) exists on a writable array with one reference and two
indices in bounds, whose slots hold values of type `lean_object *`. It leaves the list with the two
values exchanged. -/
theorem ArraySwapInPlace.exists_written {i j : Nat} (hi : i < values.length)
    (hj : j < values.length)
    (canonical : ∀ value ∈ values, Scalar.CanonicalFor
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) value) :
    ∃ later, ArraySwapInPlace
        [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)] memory
        (.pointer block Offset.zero) later ∧
      ArrayWritten block capacity ((values.set i values[j]).set j values[i]) memory later := by
  have canonicalI := canonical _ (List.getElem_mem hi)
  have canonicalJ := canonical _ (List.getElem_mem hj)
  obtain ⟨middle, storedI, first⟩ :=
    ArrayWritten.exists_set fields slots writable hi canonicalJ
  obtain ⟨later, storedJ, second⟩ := ArrayWritten.exists_set (x := values[i]) first.fields
    first.slots (first.stores.kept.writable writable) (by simpa using hj) canonicalI
  exact ⟨later, ⟨block, _, capacity, i, j, _, _, middle, rfl, fields, hi, hj, one, slots i hi,
      slots j hj, canonicalI, canonicalJ, storedI, storedJ, rfl⟩,
    first.stores.trans second.stores, second.fields, second.slots⟩

end Writes

/-! ## The writes that give up an element -/

/-- The memory effect of `lean_dec(o)` (lean.h:750) on the object word `word`: a scalar object
(`lean_is_scalar`) leaves the memory unchanged, and a pointer to offset 0 of a block runs
`lean_dec_ref` on it (`DecRefRuntimeLayer.Release`). -/
def DecrementWord (memory : Memory.State) (word : Value) (later : Memory.State) : Prop :=
  (∃ w : UInt64, word = .long w ∧ w % 2 = 1 ∧ later = memory) ∨
    ∃ block, word = .pointer block Offset.zero ∧ DecRefRuntimeLayer.Release memory block later

/-- **The calls of `lean_array_uset(a, i, v)` (lean.h:1169) and `lean_array_fset(a, i, v)` on an
array with one reference**, at the word `word index` of the index. `a` points to offset 0 of an array
object (`ArrayFields`) whose `m_rc` (the `int32` at 0) is 1, the index is below its size, and `v` is
a value of type `lean_object *`. The runtime gives up the old element (`lean_dec`, `DecrementWord`)
and then stores `v` into its slot. The result is `a`. -/
def ArraySetReleases (word : Nat → UInt64) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity index old x released,
    arguments = [.pointer block Offset.zero, .long (word index), x] ∧
    ArrayFields memory block size capacity ∧ index < size ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    memory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) = some old ∧
    Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x ∧
    DecrementWord memory old released ∧
    released.store .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) x =
      some finalMemory ∧
    result = .pointer block Offset.zero

/-- **The calls of `lean_array_pop(a)` (lean.h:1192) on an array with one reference.** `a` points to
offset 0 of an array object (`ArrayFields`) whose `m_rc` (the `int32` at 0) is 1. If its size is 0,
the memory is kept. Otherwise the runtime stores the size less one and then gives up the last element
(`lean_dec`, `DecrementWord`). The result is `a`. -/
def ArrayPopReleases (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity, arguments = [.pointer block Offset.zero] ∧
    ArrayFields memory block size capacity ∧
    memory.load .int32 block 0 = some (.int Word32.one) ∧
    (size = 0 ∧ finalMemory = memory ∨
      ∃ last stored, 0 < size ∧
        memory.load .int64 block ((arrayDataOffset + 8 * (size - 1) : Nat) : Int) = some last ∧
        memory.store .int64 block 8 (.long (UInt64.ofNat (size - 1))) = some stored ∧
        DecrementWord stored last finalMemory) ∧
    result = .pointer block Offset.zero

/-- `lean_dec` on a scalar object. -/
theorem DecrementWord.tagged (memory : Memory.State) (payload : Nat) :
    DecrementWord memory (.long (taggedWord payload)) memory :=
  .inl ⟨_, rfl, taggedWord_mod_two payload, rfl⟩

/-- A store in place over a scalar object gives nothing up. -/
theorem ArraySetInPlace.releases {word : Nat → UInt64} {arguments : List Value} {result : Value}
    (call : ArraySetInPlace word arguments memory result later) :
    ArraySetReleases word arguments memory result later := by
  obtain ⟨block, size, capacity, index, old, x, rfl, fields, below, one, scalar, canonical, stored,
    rfl⟩ := call
  exact ⟨block, size, capacity, index, _, x, memory, rfl, fields, below, one, scalar, canonical,
    .tagged _ _, stored, rfl⟩

/-- A pop in place of a scalar object gives nothing up. -/
theorem ArrayPopInPlace.releases {arguments : List Value} {result : Value}
    (call : ArrayPopInPlace arguments memory result later) :
    ArrayPopReleases arguments memory result later := by
  obtain ⟨block, size, capacity, rfl, fields, one, empty | ⟨old, positive, scalar, stored⟩, rfl⟩ :=
    call
  · exact ⟨block, size, capacity, rfl, fields, one, .inl empty, rfl⟩
  · exact ⟨block, size, capacity, rfl, fields, one,
      .inr ⟨_, later, positive, scalar, stored, .tagged _ _⟩, rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
