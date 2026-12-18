/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.ArrayGet
import CertiLean.Runtime.Contract.ArrayPush

/-!
# The copying branches of `lean_array_push`

`lean_array_push(a, v)` (Lean 4.37 `object.cpp`) writes in place only on an exclusive array with
a free slot; that branch is `ArrayPushInPlace` (`arrayPushEntry`). On every other array it first
copies `a` into a fresh array of capacity `(m_capacity + 1) * 2` (`lean_copy_expand_array(a,
true)`, or `lean_copy_expand_array_nonlinear(a, true)`, which on an array with `m_other = 0`, as
every array of `Source.Claim.ArrayFields` has, is the same call), then stores `v` in slot
`m_size` of the copy and increments its `m_size`. The copy:

* allocates `lean_alloc_array(m_size, (m_capacity + 1) * 2)`;
* on an exclusive array (`m_rc = 1`, so here a full one, `m_size = m_capacity`) copies the slots
  (`memcpy`) and frees `a` (`lean_dealloc`, `Memory.State.mallocFree`);
* on a shared array copies every slot and runs `lean_inc` on it, then `lean_dec(a)`.

This module states these branches as a second contract with the same C signature, under its own
entry `arrayPushCopyEntry`, so the meaning of `arrayPushEntry` and of every claim that uses it is
unchanged. The contract leaves out a thread-shared array (`m_rc < 0`, whose `lean_dec` is the
atomic `lean_dec_ref_cold`): a call on it has no admitted result.

* `expandedCapacity`: `(capacity + 1) * 2`.
* `ArrayCopySlots`: the copy loop, slot by slot, with or without `lean_inc` (`IncrementWord`).
* `ArrayPushCopy`: the rule. The allocation is `Source.Claim.arrayAllocationMemory` at the
  expanded capacity, whose `m_size = 0` the final `m_size = size + 1` overwrites, as it
  overwrites the `m_size = size` of `lean_alloc_array`.
* `arrayPushCopyEntry`: the entry `lean_object * lean_array_push(lean_object *, lean_object *)`
  with that rule.
* `ArrayPushCopy.result_rep`: **the meaning of the rule**: if the argument represents `xs` by
  `arrayRep E`, the pushed value represents `y` by `E`, every value that `E` relates is a C
  object pointer value and the call keeps `E`, the result represents `xs ++ [y]`, for every
  element representation `E`, every array and every heap image.
* `ArrayPushCopy.exclusive_exists`, `ArrayPushCopy.shared_exists`: **non-vacuity**: the rule
  admits a call on every full exclusive array whose block is freeable, and on every shared array
  (`m_rc > 1`, or a persistent one, `m_rc = 0`) with a writable count word whose elements are
  tagged scalar words or pointers to other valid blocks with readable and writable count words
  (`IncrementReady`, the words `lean_inc` runs on).
* `ArrayPushCopy.result_rep_nat`: the premises of `result_rep` hold for the tagged natural
  numbers (`MemRep.nat`).
* `includesOf_arrayPushCopy`: a runtime extended by the entry includes the contract.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots ArrayWritable arrayRep MemRep
  arrayAllocationMemory arrayAllocationMemory_exists)

/-- `(capacity + 1) * 2`, the capacity of the copy that `lean_copy_expand_array(a, true)`
allocates. -/
def expandedCapacity (capacity : Nat) : Nat := (capacity + 1) * 2

/-- The copy loop of `lean_copy_expand_array` into the array at `block`, from slot `index` on:
each value of `xs` in turn is stored into the next slot (offset `arrayDataOffset + 8 * index`),
then, when `inc` holds, `lean_inc` runs on it (`IncrementWord`). -/
inductive ArrayCopySlots (block : Block) (inc : Bool) :
    Nat → List Value → Memory.State → Memory.State → Prop
  | nil (index : Nat) (memory : Memory.State) : ArrayCopySlots block inc index [] memory memory
  | cons {index : Nat} {x : Value} {xs : List Value}
      {memory stored counted finalMemory : Memory.State} :
      memory.store .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) x = some stored →
      cond inc (IncrementWord stored x counted) (counted = stored) →
      ArrayCopySlots block inc (index + 1) xs counted finalMemory →
      ArrayCopySlots block inc index (x :: xs) memory finalMemory

/--
The calls of `lean_object * lean_array_push(lean_obj_arg a, lean_obj_arg v)` that copy `a`: `a`
points to offset 0 of an array object in a valid block, of size `size` and capacity `capacity`
(`ArrayFields`) whose slots hold `elements`, and `v` is a value of type `lean_object *`. The
runtime allocates the array of capacity `expandedCapacity capacity` at `memory.nextBlock`
(`arrayAllocationMemory`), and either

* `a` is exclusive (`m_rc = 1`) and full: the slots are copied without `lean_inc` and the block
  of `a` is freed (`Memory.State.mallocFree`), or
* `a` is not exclusive: the slots are copied with `lean_inc`, and `lean_dec(a)` then stores
  `rc - 1` on a count `rc > 1` or leaves a persistent count `0`;

then the stores `arrayPushStores` push `v` on the copy, and the result is the copy.
-/
def ArrayPushCopy (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ block size capacity x elements allocated copied released,
    arguments = [.pointer block Offset.zero, x] ∧ memory.validBlock block ∧
    ArrayFields memory block size capacity ∧ ArraySlots memory block elements ∧
    elements.length = size ∧
    Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x ∧
    arrayDataOffset + 8 * expandedCapacity capacity < UInt64.size ∧
    arrayAllocationMemory memory (expandedCapacity capacity) = some allocated ∧
    ((DecRef.CountAt memory block Offset.zero 1 ∧ size = capacity ∧
        ArrayCopySlots memory.nextBlock false 0 elements allocated copied ∧
        copied.mallocFree block = some released) ∨
      (¬ DecRef.CountAt memory block Offset.zero 1 ∧
        ArrayCopySlots memory.nextBlock true 0 elements allocated copied ∧
        ((∃ rc : Int32, DecRef.CountAt copied block Offset.zero rc ∧ 1 < rc ∧
            copied.store .int32 block 0 (.int (rc - 1).toUInt32) = some released) ∨
          (DecRef.CountAt copied block Offset.zero 0 ∧ released = copied)))) ∧
    arrayPushStores released memory.nextBlock size x = some finalMemory ∧
    result = .pointer memory.nextBlock Offset.zero

/-- The registry entry of `lean_object * lean_array_push(lean_object *, lean_object *)` with the
rule `ArrayPushCopy` at every ghost: the branches that `arrayPushEntry` leaves out. -/
def arrayPushCopyEntry : Entry where
  spec := arrayPushEntry.spec
  rule _ := ArrayPushCopy

/-- A store of an `int32` at offset 0 of a block, the count word, keeps every load at offset 4 or
above, in every block. -/
theorem load_store_count {memory stored : Memory.State} {block : Block} {value : Value}
    (store : memory.store .int32 block 0 value = some stored) (other : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset) :
    stored.load chunk other offset = memory.load chunk other offset := by
  by_cases same : other = block
  · subst same
    exact Memory.State.load_store_other_same_block store
      (Or.inl (by simp [Memory.chunkSize]; omega))
  · exact ((Memory.State.store_agreesAt_of_ne same store).load chunk offset).symm

/-- `lean_inc` (`IncrementWord`) keeps every load at offset 4 or above, in every block. -/
theorem IncrementWord.load_eq {memory finalMemory : Memory.State} {word : Value}
    (increment : IncrementWord memory word finalMemory) (other : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset) :
    finalMemory.load chunk other offset = memory.load chunk other offset := by
  rcases increment with ⟨-, -, -, rfl⟩ | ⟨block, -, step⟩
  · rfl
  · unfold RefCountRuntimeLayer.IncrementMemory at step
    rcases step with ⟨rc, -, store | ⟨-, rfl⟩⟩
    · exact load_store_count store other chunk above
    · rfl

/-- **What the copy loop leaves.** The copy of `xs` from slot `index` on keeps every load of
`block` between offset 4 and slot `index`, and slot `index + j` holds the `j`-th of `xs`, when
every value of `xs` is a value of type `lean_object *`. -/
theorem ArrayCopySlots.loads {block : Block} {inc : Bool} {index : Nat} {xs : List Value}
    {memory finalMemory : Memory.State}
    (copy : ArrayCopySlots block inc index xs memory finalMemory)
    (canonical : ∀ x ∈ xs,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    (∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
        offset + Int.ofNat (Memory.chunkSize chunk) ≤ ((arrayDataOffset + 8 * index : Nat) : Int) →
        finalMemory.load chunk block offset = memory.load chunk block offset) ∧
      ∀ j (h : j < xs.length),
        finalMemory.load .int64 block ((arrayDataOffset + 8 * (index + j) : Nat) : Int) =
          some xs[j] := by
  induction copy with
  | nil => exact ⟨fun _ _ _ _ => rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | @cons index x xs memory stored counted finalMemory store step rest ih =>
    obtain ⟨below, slots⟩ := ih fun y mem => canonical y (List.mem_cons_of_mem _ mem)
    have counts : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
        counted.load chunk block offset = stored.load chunk block offset := by
      intro chunk offset above
      cases inc
      · have same : counted = stored := step
        rw [same]
      · exact IncrementWord.load_eq step block chunk above
    have d : arrayDataOffset = 24 := rfl
    refine ⟨fun chunk offset above lower => ?_, fun j h => ?_⟩
    · rw [below chunk offset above (by rw [d] at lower ⊢; push_cast at lower ⊢; omega),
        counts chunk offset above,
        Memory.State.load_store_other_same_block store (Or.inr lower)]
    · cases j with
      | zero =>
        rw [below .int64 _ (by rw [d]; push_cast; omega)
            (by rw [d]; simp [Memory.chunkSize]; omega),
          counts _ _ (by rw [d]; push_cast; omega), Nat.add_zero,
          Memory.State.load_store_same store,
          Memory.decode_encode_of_canonical (by rfl) (canonical x List.mem_cons_self)]
        rfl
      | succ j =>
        have slot := slots j (by simp at h; omega)
        rw [show index + 1 + j = index + (j + 1) by omega] at slot
        simpa using slot

/-- **What the stores of a push leave.** After `arrayPushStores` on `block` at size `size` with
a value `x` of type `lean_object *`, the size word holds `size + 1`, the loads that end by offset
8 and the `int64` loads between offset 16 and slot `size` are kept, and slot `size` holds `x`. -/
theorem arrayPushStores_loads {memory finalMemory : Memory.State} {block : Block} {size : Nat}
    {x : Value} (stores : arrayPushStores memory block size x = some finalMemory)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    finalMemory.load .int64 block 8 = some (.long (UInt64.ofNat (size + 1))) ∧
      (∀ (chunk : Clight.MemoryChunk) (offset : Int),
        offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8 →
          finalMemory.load chunk block offset = memory.load chunk block offset) ∧
      (∀ offset : Int, 16 ≤ offset → offset + 8 ≤ ((arrayDataOffset + 8 * size : Nat) : Int) →
        finalMemory.load .int64 block offset = memory.load .int64 block offset) ∧
      finalMemory.load .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) = some x := by
  obtain ⟨filled, filledStore, finalStore⟩ : ∃ filled,
      memory.store .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) x = some filled ∧
        filled.store .int64 block 8 (.long (UInt64.ofNat (size + 1))) = some finalMemory := by
    simpa [arrayPushStores, Option.bind_eq_some_iff] using stores
  refine ⟨?_, fun chunk offset below => ?_, fun offset above below => ?_, ?_⟩
  · rw [Memory.State.load_store_same finalStore,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat (size + 1))) (by rfl) trivial]
  · rw [Memory.State.load_store_other_same_block finalStore (Or.inr below),
      Memory.State.load_store_other_same_block filledStore
        (Or.inr (by simp [arrayDataOffset] at below ⊢; omega))]
  · rw [Memory.State.load_store_other_same_block finalStore
        (Or.inl (by simp [Memory.chunkSize]; omega)),
      Memory.State.load_store_other_same_block filledStore
        (Or.inr (by simpa [Memory.chunkSize] using below))]
  · rw [Memory.State.load_store_other_same_block finalStore
        (Or.inl (by simp [Memory.chunkSize, arrayDataOffset]; omega)),
      Memory.State.load_store_same filledStore,
      Memory.decode_encode_of_canonical (by rfl) canonical]

/-- The memory of `arrayAllocationMemory` agrees with the memory before it at every block other
than the fresh one. -/
theorem arrayAllocationMemory_agreesAt {memory allocated : Memory.State} {capacity : Nat}
    (allocation : arrayAllocationMemory memory capacity = some allocated) {block : Block}
    (different : block ≠ memory.nextBlock) : memory.AgreesAt allocated block := by
  simp only [arrayAllocationMemory, Option.bind_eq_some_iff] at allocation
  obtain ⟨mallocked, mallocEquation, counted, countedStore, headed, headedStore, sized,
    sizedStore, finalStore⟩ := allocation
  have mallocAgrees : memory.AgreesAt mallocked block :=
    (memory.allocate_agreesAt_of_ne _ _ block different).trans
      (Memory.State.store_agreesAt_of_ne different mallocEquation)
  exact (((mallocAgrees.trans (Memory.State.store_agreesAt_of_ne different countedStore)).trans
    (Memory.State.store_agreesAt_of_ne different headedStore)).trans
    (Memory.State.store_agreesAt_of_ne different sizedStore)).trans
    (Memory.State.store_agreesAt_of_ne different finalStore)

namespace ArrayPushCopy

variable {arguments : List Value} {memory finalMemory : Memory.State} {result : Value}

/-- **A copying push represents the list with the pushed entry last.** If the array argument
represents `xs` by `arrayRep E`, the pushed value represents `y` by `E`, every value that `E`
relates in `memory` is a value of type `lean_object *`, and the call keeps `E` (every entry a
value represents in `memory` it represents in `finalMemory`), the result represents `xs ++ [y]`
by `arrayRep E` in `finalMemory`, for every element representation `E`. -/
theorem result_rep {B : Type} {E : MemRep B} {a x : Value} {xs : List B} {y : B}
    (call : ArrayPushCopy [a, x] memory result finalMemory)
    (array : (arrayRep E).holds memory xs a) (element : E.holds memory y x)
    (words : ∀ {z w}, E.holds memory z w →
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) w)
    (keeps : ∀ {z w}, E.holds memory z w → E.holds finalMemory z w) :
    (arrayRep E).holds finalMemory (xs ++ [y]) result := by
  obtain ⟨block, size, capacity, x', elements', allocated, copied, released, same, valid, fields,
    slots', length', canonical, fits, allocation, branch, stores, rfl⟩ := call
  obtain ⟨block', capacity', elements, rfl, fields', length, slots, all⟩ := array
  obtain ⟨first, rest⟩ := List.cons.inj same
  obtain rfl : block = block' := (Value.pointer.inj first).1.symm
  obtain rfl : x = x' := (List.cons.inj rest).1
  obtain rfl := fields'.size_eq fields
  obtain rfl := slots.unique slots' (by omega)
  have objects : ∀ e ∈ elements,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) e := by
    intro e mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact words (all i (by omega) hi)
  have fresh : block ≠ memory.nextBlock := by
    intro equal
    rw [equal] at valid
    exact Nat.lt_irrefl _ valid
  obtain ⟨allocated', allocated_eq, allocatedFields, -, -, -⟩ :=
    arrayAllocationMemory_exists memory fits
  obtain rfl := Option.some.inj (allocated_eq.symm.trans allocation)
  obtain ⟨inc, copy, release⟩ : ∃ inc,
      ArrayCopySlots memory.nextBlock inc 0 elements allocated' copied ∧
        ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
          released.load chunk memory.nextBlock offset =
            copied.load chunk memory.nextBlock offset := by
    rcases branch with ⟨-, -, copy, freeing⟩ | ⟨-, copy, ⟨rc, -, -, store⟩ | ⟨-, rfl⟩⟩
    · exact ⟨false, copy, fun chunk offset _ =>
        ((Memory.State.mallocFree_agreesAt_of_ne fresh.symm freeing).load chunk offset).symm⟩
    · exact ⟨true, copy, fun chunk offset above => load_store_count store _ chunk above⟩
    · exact ⟨true, copy, fun _ _ _ => rfl⟩
  obtain ⟨kept, copiedSlots⟩ := copy.loads objects
  obtain ⟨sized, low, high, last⟩ := arrayPushStores_loads stores canonical
  have d : arrayDataOffset = 24 := rfl
  obtain ⟨⟨carrier, headed⟩, -, held, le, -⟩ := allocatedFields
  refine ⟨memory.nextBlock, expandedCapacity capacity, elements ++ [x], rfl,
    ⟨⟨carrier, ?_⟩, by simpa [length] using sized, ?_, ?_, fits⟩, by simp [length], ?_, ?_⟩
  · rw [low .int32 4 (by simp [Memory.chunkSize]), release .int32 4 (by omega),
      kept .int32 4 (by omega) (by simp [Memory.chunkSize, d])]
    exact headed
  · rw [high 16 (Int.le_refl _) (by rw [d]; push_cast; omega), release .int64 16 (by omega),
      kept .int64 16 (by omega) (by simp [Memory.chunkSize, d])]
    exact held
  · obtain ⟨-, -, -, room, -⟩ := fields
    simp [expandedCapacity]
    omega
  · intro i hi
    by_cases old : i < xs.length
    · rw [high _ (by rw [d]; push_cast; omega) (by rw [d]; push_cast; omega),
        release .int64 _ (by rw [d]; push_cast; omega), List.getElem_append_left (by omega)]
      simpa using copiedSlots i (by omega)
    · have at_end : i = xs.length := by simp at hi; omega
      subst at_end
      rw [List.getElem_concat_length length.symm]
      simpa [length] using last
  · intro i hx he
    by_cases old : i < xs.length
    · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
      exact keeps (all i old (by omega))
    · have at_end : i = xs.length := by simp at hx; omega
      subst at_end
      rw [List.getElem_concat_length rfl, List.getElem_concat_length length.symm]
      exact keeps element

end ArrayPushCopy

/-- The calls of `Memory.State.mallocFree` on a block where two memories agree: when one frees it,
the other does. -/
theorem mallocFree_of_agreesAt {memory other freed : Memory.State} {block : Block}
    (agreement : memory.AgreesAt other block) (freeing : memory.mallocFree block = some freed) :
    ∃ otherFreed, other.mallocFree block = some otherFreed := by
  obtain ⟨size, word, freeEquation⟩ := Memory.State.mallocFree_eq_some freeing
  rw [Memory.State.mallocFree_eq_free ((agreement.load .int64 (-8)).symm.trans word)]
  unfold Memory.State.free at freeEquation ⊢
  rw [← agreement.rangePermission .current (-8) (Int.ofNat size.toNat) .freeable]
  split at freeEquation
  · rename_i freeable
    simpa using freeable
  · cases freeEquation

/-- The stores `arrayPushStores` succeed on a writable slot and size word. -/
theorem arrayPushStores_exists {memory : Memory.State} {block : Block} {size : Nat} (x : Value)
    (slotWritable :
      memory.validAccess .int64 block ((arrayDataOffset + 8 * size : Nat) : Int) .writable = true)
    (sizeWritable : memory.validAccess .int64 block 8 .writable = true) :
    ∃ finalMemory, arrayPushStores memory block size x = some finalMemory := by
  obtain ⟨filled, filledStore⟩ := Memory.State.store_exists_of_validAccess memory .int64 block _ x
    slotWritable
  obtain ⟨final, finalStore⟩ := Memory.State.store_exists_of_validAccess filled .int64 block 8
    (.long (UInt64.ofNat (size + 1)))
    (by rw [Memory.State.validAccess_store filledStore]; exact sizeWritable)
  exact ⟨final, by rw [arrayPushStores, filledStore]; exact finalStore⟩

/-- The count word at offset 0 of `block` survives a store at another block or at offset 4 or
above. -/
theorem countAt_store {memory stored : Memory.State} {chunk : Clight.MemoryChunk}
    {storedBlock block : Block} {offset : Int} {value : Value} {rc : Int32}
    (store : memory.store chunk storedBlock offset value = some stored)
    (apart : block ≠ storedBlock ∨ 4 ≤ offset)
    (count : DecRef.CountAt memory block Offset.zero rc) :
    DecRef.CountAt stored block Offset.zero rc := by
  unfold DecRef.CountAt at count ⊢
  by_cases same : block = storedBlock
  · subst same
    have above : 4 ≤ offset := apart.resolve_left (fun no => no rfl)
    rw [Memory.State.load_store_other_same_block store
      (Or.inr (by simp [Memory.chunkSize, Offset.zero]; omega))]
    exact count
  · rw [← (Memory.State.store_agreesAt_of_ne same store).load]
    exact count

/-- A word that `lean_inc` can run on in `memory`: a tagged scalar word, or a pointer to offset 0
of a block other than `block` whose count word is readable and writable. -/
def IncrementReady (memory : Memory.State) (block : Block) (word : Value) : Prop :=
  (∃ w : UInt64, word = .long w ∧ w % 2 = 1) ∨
    ∃ element rc, word = .pointer element Offset.zero ∧ element ≠ block ∧
      DecRef.CountAt memory element Offset.zero rc ∧
      memory.validAccess .int32 element 0 .writable = true

/-- `IncrementReady` survives a store that keeps every count word: one at `block` at offset 4 or
above, or an `int32` count store at offset 0 of any block. -/
theorem IncrementReady.of_store {memory stored : Memory.State} {block : Block} {word : Value}
    (ready : IncrementReady memory block word)
    (keeps : ∀ element rc, DecRef.CountAt memory element Offset.zero rc →
      ∃ rc', DecRef.CountAt stored element Offset.zero rc')
    (access : ∀ chunk other offset permission, stored.validAccess chunk other offset permission =
      memory.validAccess chunk other offset permission) :
    IncrementReady stored block word := by
  rcases ready with scalar | ⟨element, rc, rfl, different, count, writable⟩
  · exact Or.inl scalar
  · obtain ⟨rc', count'⟩ := keeps element rc count
    exact Or.inr ⟨element, rc', rfl, different, count', by rw [access]; exact writable⟩

/-- **The copy loop runs** on writable slots: from slot `index` on, the copy of `xs` without
`lean_inc`, or with it when `lean_inc` can run on every value of `xs` (`IncrementReady`), succeeds;
it keeps every access permission and agrees at every block other than `block` that no value of
`xs` points to (with `lean_inc`) or at every block other than `block` (without). -/
theorem ArrayCopySlots.exists_of_writable {block : Block} (inc : Bool) :
    ∀ (xs : List Value) (index : Nat) (memory : Memory.State),
      (∀ j < xs.length, memory.validAccess .int64 block
        ((arrayDataOffset + 8 * (index + j) : Nat) : Int) .writable = true) →
      (inc = true → ∀ x ∈ xs, IncrementReady memory block x) →
      ∃ finalMemory, ArrayCopySlots block inc index xs memory finalMemory ∧
        (∀ chunk other offset permission, finalMemory.validAccess chunk other offset permission =
          memory.validAccess chunk other offset permission) ∧
        ∀ other, other ≠ block → (inc = true → ∀ x ∈ xs, x ≠ .pointer other Offset.zero) →
          memory.AgreesAt finalMemory other
  | [], index, memory, _, _ =>
    ⟨memory, .nil index memory, fun _ _ _ _ => rfl, fun _ _ _ => Memory.State.AgreesAt.refl _ _⟩
  | x :: xs, index, memory, writable, ready => by
    obtain ⟨stored, store⟩ := Memory.State.store_exists_of_validAccess memory .int64 block _ x
      (by simpa using writable 0 (by simp))
    have slotAbove : (4 : Int) ≤ ((arrayDataOffset + 8 * index : Nat) : Int) := by
      simp [arrayDataOffset]; omega
    have storedKeeps : ∀ element rc, DecRef.CountAt memory element Offset.zero rc →
        DecRef.CountAt stored element Offset.zero rc := fun _ _ count =>
      countAt_store store (Or.inr slotAbove) count
    obtain ⟨counted, step, countedAccess, countedKeeps, countedAgrees⟩ : ∃ counted,
        cond inc (IncrementWord stored x counted) (counted = stored) ∧
        (∀ chunk other offset permission, counted.validAccess chunk other offset permission =
          stored.validAccess chunk other offset permission) ∧
        (∀ element rc, DecRef.CountAt stored element Offset.zero rc →
          ∃ rc', DecRef.CountAt counted element Offset.zero rc') ∧
        ∀ other, (inc = true → x ≠ .pointer other Offset.zero) → stored.AgreesAt counted other := by
      cases inc
      · exact ⟨stored, rfl, fun _ _ _ _ => rfl, fun _ rc count => ⟨rc, count⟩,
          fun other _ => Memory.State.AgreesAt.refl _ _⟩
      · rcases ready rfl x List.mem_cons_self with
          ⟨w, same, odd⟩ | ⟨element, rc, rfl, different, count, countWritable⟩
        · exact ⟨stored, Or.inl ⟨w, same, odd, rfl⟩, fun _ _ _ _ => rfl,
            fun _ rc count => ⟨rc, count⟩, fun other _ => Memory.State.AgreesAt.refl _ _⟩
        · have storedCount := countAt_store store (Or.inl different) count
          obtain ⟨counted, countStore⟩ := Memory.State.store_exists_of_validAccess stored .int32
            element 0 (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32)
            (by rw [Memory.State.validAccess_store store]; exact countWritable)
          refine ⟨counted, Or.inr ⟨element, rfl, rc, storedCount, Or.inl countStore⟩,
            fun chunk other offset permission =>
              Memory.State.validAccess_store countStore chunk other offset permission,
            fun other rc' count' => ?_, fun other apart => ?_⟩
          · by_cases same : other = element
            · subst same
              exact ⟨_, DecRef.CountAt.of_store countStore⟩
            · exact ⟨rc', countAt_store countStore (Or.inl same) count'⟩
          · have different' : other ≠ element := by
              intro same
              exact apart rfl (by rw [same])
            exact Memory.State.store_agreesAt_of_ne different' countStore
    obtain ⟨finalMemory, rest, access, agrees⟩ := ArrayCopySlots.exists_of_writable inc xs
      (index + 1) counted
      (fun j below => by
        rw [countedAccess, Memory.State.validAccess_store store,
          show index + 1 + j = index + (j + 1) by omega]
        exact writable (j + 1) (by simp; omega))
      (fun yes y mem => (ready yes y (List.mem_cons_of_mem _ mem)).of_store
        (fun element rc count => countedKeeps element rc (storedKeeps element rc count))
        (fun chunk other offset permission => by
          rw [countedAccess, Memory.State.validAccess_store store]))
    refine ⟨finalMemory, .cons store step rest, fun chunk other offset permission => by
        rw [access, countedAccess, Memory.State.validAccess_store store],
      fun other different apart =>
        ((Memory.State.store_agreesAt_of_ne different store).trans
          (countedAgrees other fun yes => apart yes x List.mem_cons_self)).trans
          (agrees other different fun yes y mem => apart yes y (List.mem_cons_of_mem _ mem))⟩

namespace ArrayPushCopy

variable {memory : Memory.State}

/-- **NON-VACUITY of the exclusive branch.** On every full array (`ArrayFields` of size and
capacity `capacity`) in a valid block whose slots hold its elements, with `m_rc = 1` and a block
that `Memory.State.mallocFree` frees, and every value of type `lean_object *` such that the
expanded object size fits in 64 bits, the rule admits a call, whose result is the fresh array
at `memory.nextBlock`. -/
theorem exclusive_exists {block : Block} {capacity : Nat} {elements : List Value} {x : Value}
    {freed : Memory.State} (valid : memory.validBlock block)
    (fields : ArrayFields memory block capacity capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = capacity) (exclusive : DecRef.CountAt memory block Offset.zero 1)
    (freeable : memory.mallocFree block = some freed)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (fits : arrayDataOffset + 8 * expandedCapacity capacity < UInt64.size) :
    ∃ finalMemory, ArrayPushCopy [.pointer block Offset.zero, x] memory
      (.pointer memory.nextBlock Offset.zero) finalMemory := by
  have fresh : block ≠ memory.nextBlock := by
    intro equal
    rw [equal] at valid
    exact Nat.lt_irrefl _ valid
  obtain ⟨allocated, allocation, -, -, ⟨sizeWritable, slotsWritable⟩, -⟩ :=
    arrayAllocationMemory_exists memory fits
  obtain ⟨copied, copy, access, agrees⟩ := ArrayCopySlots.exists_of_writable false elements 0
    allocated (fun j below => slotsWritable _ (by simp [expandedCapacity]; omega))
    (fun no => nomatch no)
  obtain ⟨released, freeing⟩ := mallocFree_of_agreesAt
    ((arrayAllocationMemory_agreesAt allocation fresh).trans
      (agrees block fresh fun no => nomatch no)) freeable
  have kept := Memory.State.mallocFree_agreesAt_of_ne fresh.symm freeing
  obtain ⟨finalMemory, stores⟩ := arrayPushStores_exists (size := capacity) x
    (by
      rw [← kept.validAccess, access]
      exact slotsWritable _ (by simp [expandedCapacity]; omega))
    (by rw [← kept.validAccess, access]; exact sizeWritable)
  exact ⟨finalMemory, block, capacity, capacity, x, elements, allocated, copied, released, rfl,
    valid, fields, slots, length, canonical, fits, allocation,
    Or.inl ⟨exclusive, rfl, copy, freeing⟩, stores, rfl⟩

/-- **NON-VACUITY of the shared branch.** On every array (`ArrayFields`) in a valid block whose
slots hold its elements, each a tagged scalar word or a pointer to a valid block other than the
array's own with a readable and writable count word (`IncrementReady`), with a count `rc > 1` or a
persistent count `0` in a writable count word, and every value of type `lean_object *` such that
the expanded object size fits in 64 bits, the rule admits a call, whose result is the fresh array
at `memory.nextBlock`. -/
theorem shared_exists {block : Block} {size capacity : Nat} {elements : List Value} {x : Value}
    {rc : Int32} (valid : memory.validBlock block)
    (fields : ArrayFields memory block size capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = size)
    (ready : ∀ e ∈ elements, IncrementReady memory block e)
    (validElements : ∀ element, .pointer element Offset.zero ∈ elements →
      memory.validBlock element)
    (count : DecRef.CountAt memory block Offset.zero rc) (shared : 1 < rc ∨ rc = 0)
    (countWritable : memory.validAccess .int32 block 0 .writable = true)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (fits : arrayDataOffset + 8 * expandedCapacity capacity < UInt64.size) :
    ∃ finalMemory, ArrayPushCopy [.pointer block Offset.zero, x] memory
      (.pointer memory.nextBlock Offset.zero) finalMemory := by
  have frontier : ∀ {other}, memory.validBlock other → other ≠ memory.nextBlock := by
    intro other inside equal
    rw [equal] at inside
    exact Nat.lt_irrefl _ inside
  have fresh := frontier valid
  obtain ⟨allocated, allocation, -, -, ⟨sizeWritable, slotsWritable⟩, -⟩ :=
    arrayAllocationMemory_exists memory fits
  have room : size ≤ capacity := fields.2.2.2.1
  have allocatedReady : ∀ e ∈ elements, IncrementReady allocated memory.nextBlock e := by
    intro e mem
    rcases ready e mem with scalar | ⟨element, rc, rfl, -, count, writable⟩
    · exact Or.inl scalar
    · have outside := frontier (validElements element mem)
      have agreement := arrayAllocationMemory_agreesAt allocation outside
      refine Or.inr ⟨element, rc, rfl, outside, ?_,
        by rw [← agreement.validAccess]; exact writable⟩
      unfold DecRef.CountAt at count ⊢
      rw [← agreement.load]
      exact count
  obtain ⟨copied, copy, access, agrees⟩ := ArrayCopySlots.exists_of_writable true elements 0
    allocated (fun j below => slotsWritable _ (by simp [expandedCapacity]; omega))
    (fun _ => allocatedReady)
  have toCopied := (arrayAllocationMemory_agreesAt allocation fresh).trans
    (agrees block fresh fun _ e mem same => by
      rcases ready e mem with ⟨w, rfl, -⟩ | ⟨element, rc, rfl, different, -, -⟩
      · cases same
      · exact different (Value.pointer.inj same).1)
  have copiedCount : DecRef.CountAt copied block Offset.zero rc := by
    unfold DecRef.CountAt at count ⊢
    rw [← toCopied.load]
    exact count
  have notOne : ¬ DecRef.CountAt memory block Offset.zero 1 := by
    intro one
    obtain rfl := count.unique one
    rcases shared with above | zero
    · exact absurd above (by decide)
    · exact absurd zero (by decide)
  obtain ⟨released, release, kept⟩ : ∃ released,
      ((∃ rc : Int32, DecRef.CountAt copied block Offset.zero rc ∧ 1 < rc ∧
          copied.store .int32 block 0 (.int (rc - 1).toUInt32) = some released) ∨
        (DecRef.CountAt copied block Offset.zero 0 ∧ released = copied)) ∧
      ∀ chunk offset permission, released.validAccess chunk memory.nextBlock offset permission =
        copied.validAccess chunk memory.nextBlock offset permission := by
    rcases shared with above | rfl
    · obtain ⟨released, store⟩ := Memory.State.store_exists_of_validAccess copied .int32 block 0
        (.int (rc - 1).toUInt32) (by rw [← toCopied.validAccess]; exact countWritable)
      exact ⟨released, Or.inl ⟨rc, copiedCount, above, store⟩, fun chunk offset permission =>
        Memory.State.validAccess_store store chunk _ offset permission⟩
    · exact ⟨copied, Or.inr ⟨copiedCount, rfl⟩, fun _ _ _ => rfl⟩
  obtain ⟨finalMemory, stores⟩ := arrayPushStores_exists (size := size) x
    (by
      rw [kept, access]
      exact slotsWritable _ (by simp [expandedCapacity]; omega))
    (by rw [kept, access]; exact sizeWritable)
  exact ⟨finalMemory, block, size, capacity, x, elements, allocated, copied, released, rfl,
    valid, fields, slots, length, canonical, fits, allocation,
    Or.inr ⟨notOne, copy, release⟩, stores, rfl⟩

/-- **NON-VACUITY of `result_rep`.** Its premises hold for the tagged natural numbers
(`MemRep.nat`), whose values are tagged words in every memory: every value that `MemRep.nat`
relates is a value of type `lean_object *`, and every call keeps `MemRep.nat`. -/
theorem result_rep_nat {result : Value} {finalMemory : Memory.State}
    {a x : Value} {ns : List Nat} {n : Nat}
    (call : ArrayPushCopy [a, x] memory result finalMemory)
    (array : (arrayRep Source.Claim.MemRep.nat).holds memory ns a)
    (element : Source.Claim.MemRep.nat.holds memory n x) :
    (arrayRep Source.Claim.MemRep.nat).holds finalMemory (ns ++ [n]) result :=
  call.result_rep array element (fun holds => by obtain ⟨-, rfl⟩ := holds; trivial) fun holds =>
    holds

end ArrayPushCopy

/-- **The extended runtime includes the copying contract.** The runtime that extends `base` by
the calls of `arrayPushCopyEntry` at `ghost` (`ContractLayer.Call`) includes that contract at
`ghost` (`ContractLayer.IncludesOf`), for every base runtime and every ghost. -/
theorem includesOf_arrayPushCopy (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [arrayPushCopyEntry]
      (externalUnion base (ContractLayer.Call [arrayPushCopyEntry] ghost base)) ghost := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact Or.inr (.entry member external_eq trace_eq rule)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
