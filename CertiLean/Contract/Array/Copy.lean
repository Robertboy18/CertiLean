/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Empty
public import CertiLean.Contract.Array.Push
public import CertiLean.Contract.RunsBeside

/-!
# The copy of an array

The code of Lean 4.37 (`object.cpp:2828-2851`), without its assertions:

    extern "C" LEAN_EXPORT obj_res lean_copy_expand_array(obj_arg a, bool expand) {
        size_t sz      = lean_array_size(a);
        size_t cap     = lean_array_capacity(a);
        if (expand) cap = (cap + 1) * 2;
        object * r     = lean_alloc_array(sz, cap);
        if (lean_array_is_marked_linear(a)) lean_array_mark_linear_core(r);
        object ** it   = lean_array_cptr(a);
        object ** end  = it + sz;
        object ** dest = lean_array_cptr(r);
        if (lean_is_exclusive(a)) {
            // transfer ownership of elements directly instead of inc+dec
            memcpy(dest, it, sz * sizeof(object *));
            lean_dealloc(a, lean_array_byte_size(a));
        } else {
            for (; it != end; ++it, ++dest) {
                *dest = *it;
                lean_inc(*it);
            }
            lean_dec(a);
        }
        return r;
    }

Every function of the runtime that writes an array runs it on an array that has other references:
`lean_array_push` itself, and the others through `lean_ensure_exclusive_array`. `lean_array_push`
also runs it on a full array.

* `ArrayCopySlots`: the copy loop, slot by slot, with or without `lean_inc` (`IncrementWord`).
* `ArrayCopies`: the memory effect of the function, at the capacity of the copy.
* `NewArray memory later capacity size`: `later` is `memory` with one block more, an array with one
  reference that can be written and freed. `NewArray.of_allocation`: an allocation gives one.
  `NewArray.push`, `NewArray.pushes`: pushes in place on it.
* `ArrayCopies.fields`, `ArrayCopies.slots`: the copy is an array with the elements of the old one.
* `TakesElementsBeside`: what the function does to the old objects, in the memory without the copy:
  the free of an array with one reference, and otherwise the increments of the elements and the drop
  of one reference of the array. `ArrayCopies.exists_beside`: the function runs whenever these parts
  do, and leaves the new array beside them.
* `CopyRule`: which arrays a function of the runtime copies and with which capacity.
  `CopyRule.write` is the rule of `lean_ensure_exclusive_array` (lean.h:1153).
* `AfterCopy rule inPlace`: **the calls of a function that copies the array first**, by the rule
  `rule`, and then runs the write `inPlace` on the copy. `Entry.afterCopy`: the entry of the
  function with these calls. `AfterCopy.exists_beside`: they exist whenever the changes of the old
  objects run and the write runs on the copy.

An array that `markLinear` has marked is left out: its header has another word. So is an array
shared between threads whose last reference is given up (`m_rc = -1`): the function has then no
result here.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots ArrayWritable arrayRep MemRep
  arrayAllocationMemory arrayAllocationMemory_exists)

/-! ## What a write into an array keeps -/

/-- **What a write into the array at `block` keeps there**: every permission, and every load of the
words other than the size and the slots, which are the size word of `malloc` at byte `-8`, the count,
the header and the capacity. -/
structure ArrayHeaderKept (block : Block) (memory later : Memory.State) : Prop where
  load : ∀ (chunk : Clight.MemoryChunk) {offset : Int},
    offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8 ∨
        16 ≤ offset ∧ offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 →
      later.load chunk block offset = memory.load chunk block offset
  rangePermission : ∀ (kind : Memory.PermissionKind) (low high : Int)
    (permission : Memory.Permission), later.rangePermission kind block low high permission =
      memory.rangePermission kind block low high permission

namespace ArrayHeaderKept

variable {block : Block} {memory middle later : Memory.State}

theorem trans (first : ArrayHeaderKept block memory middle)
    (second : ArrayHeaderKept block middle later) : ArrayHeaderKept block memory later :=
  ⟨fun chunk _ outside => (second.load chunk outside).trans (first.load chunk outside),
    fun kind low high permission =>
      (second.rangePermission kind low high permission).trans
        (first.rangePermission kind low high permission)⟩

theorem of_agreesAt (agrees : memory.AgreesAt later block) : ArrayHeaderKept block memory later :=
  ⟨fun chunk offset _ => (agrees.load chunk offset).symm, fun kind low high permission =>
    (agrees.rangePermission kind low high permission).symm⟩

/-- A store into the size word or into a slot. -/
theorem store {offset : Int} {value : Value}
    (stored : memory.store .int64 block offset value = some later)
    (inside : offset = 8 ∨ 24 ≤ offset) : ArrayHeaderKept block memory later :=
  ⟨fun chunk position outside => Memory.State.load_store_other_same_block stored (by
      have eight : Int.ofNat (Memory.chunkSize .int64) = 8 := rfl
      omega),
    fun kind low high permission => Memory.State.rangePermission_store stored kind block low high
      permission⟩

theorem validAccess (kept : ArrayHeaderKept block memory later) (chunk : Clight.MemoryChunk)
    (offset : Int) (permission : Memory.Permission) :
    later.validAccess chunk block offset permission =
      memory.validAccess chunk block offset permission := by
  unfold Memory.State.validAccess
  rw [kept.rangePermission]

/-- The fields of the array, at the size that its word holds afterwards. -/
theorem fields (kept : ArrayHeaderKept block memory later) {oldSize size capacity : Nat}
    (fields : ArrayFields memory block oldSize capacity)
    (sized : later.load .int64 block 8 = some (.long (UInt64.ofNat size)))
    (le : size ≤ capacity) : ArrayFields later block size capacity :=
  let ⟨⟨carrier, header⟩, _, held, _, fits⟩ := fields
  ⟨⟨carrier, (kept.load .int32 (.inl (by decide))).trans header⟩, sized,
    (kept.load .int64 (.inr (by decide))).trans held, le, fits⟩

end ArrayHeaderKept

/-! ## A new array -/

/-- `lean_alloc_array(0, capacity)` in the model `arrayAllocationMemory` is the allocation of one
object. -/
theorem arrayAllocationMemory_transition {memory later : Memory.State} {capacity : Nat}
    (fits : arrayDataOffset + 8 * capacity < UInt64.size)
    (allocated : arrayAllocationMemory memory capacity = some later) :
    ObjectAllocationMemory memory later := by
  obtain ⟨_, equation, -, -, -, valid⟩ := arrayAllocationMemory_exists memory fits
  cases allocated.symm.trans equation
  refine ⟨arrayAllocationMemory_preservesExistingBlocks allocated, valid, ?_⟩
  simp only [arrayAllocationMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨_, mallocEquation, _, countedStore, _, headedStore, _, sizedStore, capacityStore⟩ :=
    allocated
  rw [Memory.State.nextBlock_store capacityStore, Memory.State.nextBlock_store sizedStore,
    Memory.State.nextBlock_store headedStore, Memory.State.nextBlock_store countedStore,
    Memory.State.nextBlock_malloc mallocEquation]

/-- **`later` is `memory` with a new array**: it has one block more, the first free one of `memory`,
which holds an array of size `size` and capacity `capacity`. The permissions of the block and its
words other than the size and the slots are those that `lean_alloc_array` leaves
(`arrayAllocationMemory`). So the array has one reference (`one`), and it can be written (`writable`,
`countWritable`) and freed. -/
structure NewArray (memory later : Memory.State) (capacity size : Nat) : Prop where
  transition : ObjectAllocationMemory memory later
  fields : ArrayFields later memory.nextBlock size capacity
  kept : ∃ before after, before.nextBlock = memory.nextBlock ∧
    arrayAllocationMemory before capacity = some after ∧ ArrayHeaderKept memory.nextBlock after later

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

namespace NewArray

variable {memory middle later : Memory.State} {capacity size : Nat}

/-- The array has one reference. -/
theorem one (array : NewArray memory later capacity size) :
    later.load .int32 memory.nextBlock 0 = some (.int Word32.one) := by
  obtain ⟨before, after, frontier, allocated, kept⟩ := array.kept
  obtain ⟨_, equation, -, one, -⟩ := arrayAllocationMemory_exists before array.fields.2.2.2.2
  cases allocated.symm.trans equation
  rw [kept.load .int32 (.inl (by decide)), ← frontier]
  exact one

/-- The size word and the slots of the array are writable. -/
theorem writable (array : NewArray memory later capacity size) :
    ArrayWritable later memory.nextBlock capacity := by
  obtain ⟨before, after, frontier, allocated, kept⟩ := array.kept
  obtain ⟨_, equation, -, -, writable, -⟩ :=
    arrayAllocationMemory_exists before array.fields.2.2.2.2
  cases allocated.symm.trans equation
  rw [frontier] at writable
  exact ⟨(kept.validAccess ..).trans writable.1, fun i below =>
    (kept.validAccess ..).trans (writable.2 i below)⟩

/-- The count word of the array is writable. -/
theorem countWritable (array : NewArray memory later capacity size) :
    later.validAccess .int32 memory.nextBlock 0 .writable = true := by
  obtain ⟨before, after, frontier, allocated, kept⟩ := array.kept
  rw [kept.validAccess, ← frontier]
  exact arrayAllocationMemory_countWritable allocated

/-- **A push in place on a new array with a free slot** gives a new array with one value more. -/
theorem push (array : NewArray memory middle capacity size) (room : size < capacity)
    {x : Value} (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x) :
    ∃ later, ArrayPushInPlace [.pointer memory.nextBlock Offset.zero, x] middle
        (.pointer memory.nextBlock Offset.zero) later ∧
      NewArray memory later capacity (size + 1) ∧
      ∀ values, values.length = size → ArraySlots middle memory.nextBlock values →
        ArraySlots later memory.nextBlock (values ++ [x]) := by
  obtain ⟨later, stores⟩ := arrayPushStores_exists (size := size) x
    (array.writable.2 _ room) array.writable.1
  have call : ArrayPushInPlace [.pointer memory.nextBlock Offset.zero, x] middle
      (.pointer memory.nextBlock Offset.zero) later :=
    ⟨_, _, _, _, rfl, array.fields, room, array.one, canonical, stores, rfl⟩
  have contents := call.after array.fields
  obtain ⟨filled, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
  have further : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have frontier : later.nextBlock = middle.nextBlock :=
    (Memory.State.nextBlock_store finalStore).trans (Memory.State.nextBlock_store filledStore)
  obtain ⟨before, after, same, allocated, kept⟩ := array.kept
  have transition : ObjectAllocationMemory memory later :=
    ⟨(array.transition.preservesExistingBlocks.store further filledStore).store further finalStore,
      by
        unfold Memory.State.validBlock
        rw [frontier]
        exact array.transition.freshBlockValid,
      frontier.trans array.transition.nextBlock⟩
  exact ⟨later, call, ⟨transition, contents.1, before, after, same, allocated,
      (kept.trans (.store filledStore (.inr (by simp [arrayDataOffset]; omega)))).trans
        (.store finalStore (.inl rfl))⟩,
    fun _ length slots => ArrayPushInPlace.slots contents.2.2.2 slots length⟩

/-- **`lean_alloc_array(0, capacity)` gives a new empty array.** -/
theorem of_allocation (fits : arrayDataOffset + 8 * capacity < UInt64.size)
    (allocated : arrayAllocationMemory memory capacity = some later) :
    NewArray memory later capacity 0 := by
  obtain ⟨_, equation, fields, -⟩ := arrayAllocationMemory_exists memory fits
  cases allocated.symm.trans equation
  exact ⟨arrayAllocationMemory_transition fits allocated, fields, memory, later, rfl, allocated,
    .of_agreesAt (Memory.State.AgreesAt.refl _ _)⟩

/-- **Pushes in place on a new array with enough free slots** (`ArrayPushes`) give a new array with
these values after its own. -/
theorem pushes (added : List Value) {values : List Value}
    (array : NewArray memory middle capacity values.length)
    (room : values.length + added.length ≤ capacity)
    (canonical : ∀ x ∈ added,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (slots : ArraySlots middle memory.nextBlock values) :
    ∃ later, ArrayPushes (.pointer memory.nextBlock Offset.zero) added middle later ∧
      NewArray memory later capacity (values ++ added).length ∧
      ArraySlots later memory.nextBlock (values ++ added) := by
  induction added generalizing middle values with
  | nil => exact ⟨middle, .nil middle, by simpa using array, by simpa using slots⟩
  | cons x added ih =>
    obtain ⟨pushed, call, after, filled⟩ := array.push (by simp at room; omega)
      (canonical x List.mem_cons_self)
    obtain ⟨later, calls, final, holds⟩ := ih (values := values ++ [x]) (by simpa using after)
      (by simp at room ⊢; omega) (fun y member => canonical y (List.mem_cons_of_mem _ member))
      (filled values rfl slots)
    exact ⟨later, .cons call calls, by simpa using final, by simpa using holds⟩

end NewArray

/-! ## The copy loop -/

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

/-- `lean_inc` (`IncrementWord`) keeps every load at offset 4 or above, in every block. -/
theorem IncrementWord.load_eq {memory finalMemory : Memory.State} {word : Value}
    (increment : IncrementWord memory word finalMemory) (other : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset) :
    finalMemory.load chunk other offset = memory.load chunk other offset := by
  rcases increment with ⟨-, -, -, rfl⟩ | ⟨block, -, step⟩
  · rfl
  · unfold RefCountRuntimeLayer.IncrementMemory at step
    rcases step with ⟨rc, -, store | ⟨-, rfl⟩⟩
    · exact Memory.State.load_store_count store other chunk above
    · rfl

/-- The copy loop from slot `index` on keeps every load of `block` between offset 4 and that slot. -/
theorem ArrayCopySlots.loads_below {block : Block} {inc : Bool} {index : Nat} {xs : List Value}
    {memory finalMemory : Memory.State}
    (copy : ArrayCopySlots block inc index xs memory finalMemory) :
    ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ ((arrayDataOffset + 8 * index : Nat) : Int) →
        finalMemory.load chunk block offset = memory.load chunk block offset := by
  induction copy with
  | nil => exact fun _ _ _ _ => rfl
  | @cons index x xs memory stored counted finalMemory store step rest ih =>
    intro chunk offset above lower
    have counts : counted.load chunk block offset = stored.load chunk block offset := by
      cases inc
      · have same : counted = stored := step
        rw [same]
      · exact IncrementWord.load_eq step block chunk above
    rw [ih chunk offset above (by push_cast at lower ⊢; omega), counts,
      Memory.State.load_store_other_same_block store (Or.inr lower)]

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
  refine ⟨copy.loads_below, ?_⟩
  induction copy with
  | nil => exact fun j h => absurd h (Nat.not_lt_zero _)
  | @cons index x xs memory stored counted finalMemory store step rest ih =>
    intro j h
    cases j with
    | zero =>
      have counts : counted.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) =
          stored.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) := by
        cases inc
        · have same : counted = stored := step
          rw [same]
        · exact IncrementWord.load_eq step block .int64 (by simp [arrayDataOffset]; omega)
      rw [Nat.add_zero, rest.loads_below .int64 _ (by simp [arrayDataOffset]; omega)
          (by simp [Memory.chunkSize]; omega), counts, Memory.State.load_store_same store,
        Memory.decode_encode_of_canonical (by rfl) (canonical x List.mem_cons_self)]
      rfl
    | succ j =>
      have slot := ih (fun y member => canonical y (List.mem_cons_of_mem _ member)) j
        (by simp at h; omega)
      rw [show index + 1 + j = index + (j + 1) by omega] at slot
      simpa using slot

/-- **The copy loop runs beside the old objects.** The count changes of `elements` lead from `memory`
to `counted` (`IncrementsBeside`). In every memory `inner` with the blocks of `memory`, the loop runs
that copies `elements` into a further block `block`, from slot `index` on, when these slots are
writable. It leads to a memory with the blocks of `counted`. It allocates nothing and keeps the
permissions, the count, the header and the capacity of the copy. -/
theorem ArrayCopySlots.exists_beside {block : Block} {inc : Bool} {elements : List Value}
    {memory counted : Memory.State} (steps : IncrementsBeside inc elements memory counted)
    (further : ¬ memory.validBlock block) {index : Nat} {inner : Memory.State}
    (preserved : memory.PreservesExistingBlocks inner)
    (writable : ∀ j < elements.length, inner.validAccess .int64 block
      ((arrayDataOffset + 8 * (index + j) : Nat) : Int) .writable = true) :
    ∃ copied, ArrayCopySlots block inc index elements inner copied ∧
      counted.PreservesExistingBlocks copied ∧ copied.nextBlock = inner.nextBlock ∧
      ArrayHeaderKept block inner copied := by
  induction steps generalizing index inner with
  | nil memory =>
    exact ⟨inner, .nil _ _, preserved, rfl, .of_agreesAt (Memory.State.AgreesAt.refl _ _)⟩
  | @cons word words memory middle counted step _ ih =>
    obtain ⟨stored, store⟩ := Memory.State.store_exists_of_validAccess inner .int64 block _ word
      (by simpa using writable 0 (by simp))
    have written : ArrayHeaderKept block inner stored :=
      .store store (.inr (by simp [arrayDataOffset]; omega))
    obtain ⟨next, ran, keptNext, frontier, agrees⟩ :=
      step.beside stored (preserved.store further store)
    have same := written.trans (.of_agreesAt (agrees block further))
    obtain ⟨copied, copy, keptCopied, copiedFrontier, kept⟩ :=
      ih (fun valid => further (step.validBlock_iff.mp valid)) (index := index + 1) keptNext
        fun j below => by
          rw [same.validAccess, show index + 1 + j = index + (j + 1) by omega]
          exact writable (j + 1) (by simp; omega)
    exact ⟨copied, .cons store ran copy, keptCopied, by
      rw [copiedFrontier, frontier, Memory.State.nextBlock_store store], same.trans kept⟩

/-! ## The copy -/

/-- **`lean_copy_expand_array(a, _)`** on the array `a` at `block` whose slots hold `elements`, with
the capacity `capacity` of the copy. The runtime allocates an array of that capacity at
`memory.nextBlock` (`arrayAllocationMemory`) and stores its size. Then

* if `a` is exclusive (`m_rc = 1`), the slots are copied without `lean_inc` and the block of `a` is
  freed (`Memory.State.mallocFree`);
* otherwise the slots are copied with `lean_inc`, and `lean_dec(a)` gives up one reference of `a`,
  which has another one (`KeptDrop`). -/
def ArrayCopies (block : Block) (capacity : Nat) (elements : List Value)
    (memory later : Memory.State) : Prop :=
  ∃ empty allocated copied,
    arrayAllocationMemory memory capacity = some empty ∧
    empty.store .int64 memory.nextBlock 8 (.long (UInt64.ofNat elements.length)) =
      some allocated ∧
    ((DecRef.CountAt memory block Offset.zero 1 ∧
        ArrayCopySlots memory.nextBlock false 0 elements allocated copied ∧
        copied.mallocFree block = some later) ∨
      (¬ DecRef.CountAt memory block Offset.zero 1 ∧
        ArrayCopySlots memory.nextBlock true 0 elements allocated copied ∧
        KeptDrop copied block later))

namespace ArrayCopies

variable {block : Block} {capacity : Nat} {elements : List Value} {memory later : Memory.State}

/-- The copy loop runs in the memory with the new array of the size of the old one, and the end of
the old array keeps what the loop leaves in the new block from offset 4 on. -/
private theorem parts (copy : ArrayCopies block capacity elements memory later)
    (valid : memory.validBlock block) :
    ∃ empty allocated copied inc, arrayAllocationMemory memory capacity = some empty ∧
      empty.store .int64 memory.nextBlock 8 (.long (UInt64.ofNat elements.length)) =
        some allocated ∧
      ArrayCopySlots memory.nextBlock inc 0 elements allocated copied ∧
      ∀ (chunk : Clight.MemoryChunk) {offset : Int}, 4 ≤ offset →
        later.load chunk memory.nextBlock offset =
          copied.load chunk memory.nextBlock offset := by
  obtain ⟨empty, allocated, copied, allocation, sized, ⟨-, loop, freed⟩ | ⟨-, loop, drop⟩⟩ := copy
  · exact ⟨empty, allocated, copied, false, allocation, sized, loop, fun chunk offset _ =>
      ((Memory.State.mallocFree_agreesAt_of_ne (memory.validBlock_ne_nextBlock block valid).symm
        freed).load chunk offset).symm⟩
  · exact ⟨empty, allocated, copied, true, allocation, sized, loop,
      fun chunk _ above => drop.load_eq _ chunk above⟩

/-- **The new block holds an array** of the given capacity and of the size of the old one. -/
theorem fields (copy : ArrayCopies block capacity elements memory later)
    (valid : memory.validBlock block) (fits : arrayDataOffset + 8 * capacity < UInt64.size)
    (room : elements.length ≤ capacity) :
    ArrayFields later memory.nextBlock elements.length capacity := by
  obtain ⟨empty, allocated, copied, inc, allocation, sized, loop, last⟩ := copy.parts valid
  obtain ⟨_, equation, emptyFields, -⟩ := arrayAllocationMemory_exists memory fits
  cases allocation.symm.trans equation
  have header (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset)
      (inside : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24) :
      later.load chunk memory.nextBlock offset = allocated.load chunk memory.nextBlock offset :=
    (last chunk above).trans
      (loop.loads_below chunk offset above (by simpa [arrayDataOffset] using inside))
  obtain ⟨⟨carrier, tag⟩, sizeWord, held, le, -⟩ :=
    (ArrayHeaderKept.store sized (.inl rfl)).fields emptyFields
      ((Memory.State.load_store_same sized).trans (congrArg some
        (Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
          (value := .long (UInt64.ofNat elements.length)) (by rfl) trivial))) room
  exact ⟨⟨carrier, (header .int32 (by decide) (by decide)).trans tag⟩,
    (header .int64 (by decide) (by decide)).trans sizeWord,
    (header .int64 (by decide) (by decide)).trans held, le, fits⟩

/-- **The slots of the new array hold the elements of the old one**, when these are values of type
`lean_object *`. -/
theorem slots (copy : ArrayCopies block capacity elements memory later)
    (valid : memory.validBlock block)
    (canonical : ∀ element ∈ elements,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        element) :
    ArraySlots later memory.nextBlock elements := by
  obtain ⟨_, _, _, _, -, -, loop, last⟩ := copy.parts valid
  exact fun i inside => (last .int64 (by simp [arrayDataOffset]; omega)).trans (by
    simpa using (loop.loads canonical).2 i inside)

/-- **The copy of an exclusive array has one reference**: the loop then runs no `lean_inc`. -/
theorem one (copy : ArrayCopies block capacity elements memory later)
    (valid : memory.validBlock block) (fits : arrayDataOffset + 8 * capacity < UInt64.size)
    (exclusive : DecRef.CountAt memory block Offset.zero 1) :
    later.load .int32 memory.nextBlock 0 = some (.int Word32.one) := by
  obtain ⟨empty, allocated, copied, allocation, sized, ⟨-, loop, freed⟩ | ⟨shared, -⟩⟩ := copy
  · obtain ⟨_, equation, -, one, -⟩ := arrayAllocationMemory_exists memory fits
    cases allocation.symm.trans equation
    have kept : ∀ {index : Nat} {words : List Value} {start stop : Memory.State},
        ArrayCopySlots memory.nextBlock false index words start stop →
          ArrayHeaderKept memory.nextBlock start stop := by
      intro index words start stop loop
      induction loop with
      | nil => exact .of_agreesAt (Memory.State.AgreesAt.refl _ _)
      | cons store same _ ih =>
        cases same
        exact (ArrayHeaderKept.store store (.inr (by simp [arrayDataOffset]; omega))).trans ih
    rw [← (Memory.State.mallocFree_agreesAt_of_ne
        (memory.validBlock_ne_nextBlock block valid).symm freed).load,
      (kept loop).load .int32 (.inl (by decide)),
      (ArrayHeaderKept.store sized (.inl rfl)).load .int32 (.inl (by decide))]
    exact one
  · exact absurd exclusive shared

end ArrayCopies

/-- **What a copy does to the old objects**, from `memory` to `later` in the memory without the copy.
An array with one reference is freed. The elements of any other array get one reference more, and
the array loses one of its references and keeps another one. Each part also runs beside further
blocks (`RunsBeside`). -/
def TakesElementsBeside (block : Block) (elements : List Value) (memory later : Memory.State) :
    Prop :=
  (DecRef.CountAt memory block Offset.zero 1 ∧
      RunsBeside (fun start stop => start.mallocFree block = some stop) memory later) ∨
    (¬ DecRef.CountAt memory block Offset.zero 1 ∧ ∃ counted,
      IncrementsBeside true elements memory counted ∧ RunsBeside (KeptDrop · block ·) counted later)

/-- **A copy exists when its parts do** (`TakesElementsBeside`), at every capacity that holds the
elements and whose object size fits in 64 bits, and it leaves a new array beside these parts. Its
slots are those of `ArrayCopies.slots`. -/
theorem ArrayCopies.exists_beside {block : Block} {capacity : Nat} {elements : List Value}
    {memory later : Memory.State} (valid : memory.validBlock block)
    (fits : arrayDataOffset + 8 * capacity < UInt64.size) (room : elements.length ≤ capacity)
    (takes : TakesElementsBeside block elements memory later) :
    ∃ copy, ArrayCopies block capacity elements memory copy ∧
      later.nextBlock = memory.nextBlock ∧ NewArray later copy capacity elements.length := by
  obtain ⟨empty, allocation, -, -, writable, -⟩ := arrayAllocationMemory_exists memory fits
  have transition := arrayAllocationMemory_transition fits allocation
  have further : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  obtain ⟨allocated, sized⟩ := Memory.State.store_exists_of_validAccess empty .int64
    memory.nextBlock 8 (.long (UInt64.ofNat elements.length)) writable.1
  have sizedKept : ArrayHeaderKept memory.nextBlock empty allocated := .store sized (.inl rfl)
  have preserved := transition.preservesExistingBlocks.store further sized
  have slotsWritable : ∀ j < elements.length, allocated.validAccess .int64 memory.nextBlock
      ((arrayDataOffset + 8 * (0 + j) : Nat) : Int) .writable = true := fun j below => by
    rw [sizedKept.validAccess, Nat.zero_add]
    exact writable.2 j (by omega)
  obtain ⟨copied, copy, run, frontier, kept, keptBlocks, copyFrontier⟩ : ∃ copied copy,
      ArrayCopies block capacity elements memory copy ∧ later.nextBlock = memory.nextBlock ∧
        ArrayHeaderKept memory.nextBlock allocated copy ∧ later.PreservesExistingBlocks copy ∧
          copy.nextBlock = allocated.nextBlock := by
    rcases takes with ⟨one, freed⟩ | ⟨notOne, counted, steps, drop⟩
    · obtain ⟨copied, loop, keptBlocks, frontier, kept⟩ :=
        ArrayCopySlots.exists_beside (.none elements memory) further preserved slotsWritable
      obtain ⟨copy, ran, laterKept, copyFrontier, agrees⟩ := freed.beside copied keptBlocks
      exact ⟨copied, copy, ⟨empty, allocated, copied, allocation, sized, .inl ⟨one, loop, ran⟩⟩,
        freed.frontier, kept.trans (.of_agreesAt (agrees _ further)), laterKept,
        copyFrontier.trans frontier⟩
    · obtain ⟨copied, loop, keptBlocks, frontier, kept⟩ :=
        ArrayCopySlots.exists_beside steps further preserved slotsWritable
      obtain ⟨copy, ran, laterKept, copyFrontier, agrees⟩ := drop.beside copied keptBlocks
      exact ⟨copied, copy,
        ⟨empty, allocated, copied, allocation, sized, .inr ⟨notOne, loop, ran⟩⟩,
        drop.frontier.trans steps.frontier,
        kept.trans (.of_agreesAt (agrees _ fun inside => further (steps.validBlock_iff.mp inside))),
        laterKept, copyFrontier.trans frontier⟩
  have next : copy.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
    rw [copyFrontier, Memory.State.nextBlock_store sized, transition.nextBlock]
  refine ⟨copy, run, frontier, ⟨keptBlocks, ?_, by rw [next, frontier]⟩,
    frontier ▸ run.fields valid fits room, memory, empty, frontier.symm, allocation,
    frontier ▸ sizedKept.trans kept⟩
  unfold Memory.State.validBlock
  rw [frontier, next, FrontendHelpers.positiveSucc_toNat]
  omega

/-! ## A write after a copy -/

/-- **How the runtime copies an array before a function writes it.** The copy of an array with
`size` elements and capacity `old` has the capacity `capacity size old`, which holds the elements
(`room`). An array with one reference is copied only if `exclusive size old`, and written in place
otherwise. -/
structure CopyRule where
  capacity : Nat → Nat → Nat
  exclusive : Nat → Nat → Prop
  room : ∀ {size old : Nat}, size ≤ old → size ≤ capacity size old

/-- The copies of `lean_ensure_exclusive_array` (lean.h:1153): an array with one reference is not
copied, and the copy has the capacity of the array. -/
def CopyRule.write : CopyRule := ⟨fun _ old => old, fun _ _ => False, id⟩

/-- **The calls of a function that copies its array argument first**, by the rule `rule`, and then
writes the copy in place, by the rule `inPlace`. The first argument points to offset 0 of an array
in a valid block, whose slots hold `elements`. If the array has one reference (`m_rc = 1`), the rule
copies it at its size and capacity. The object size of the copy fits in 64 bits. The runtime makes
the copy at `memory.nextBlock` (`ArrayCopies`), and the write runs on the copy and the other
arguments. -/
def AfterCopy (rule : CopyRule)
    (inPlace : List Value → Memory.State → Value → Memory.State → Prop) (arguments : List Value)
    (memory : Memory.State) (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ block old elements rest copy,
    arguments = .pointer block Offset.zero :: rest ∧ memory.validBlock block ∧
    ArrayFields memory block elements.length old ∧ ArraySlots memory block elements ∧
    arrayDataOffset + 8 * rule.capacity elements.length old < UInt64.size ∧
    (DecRef.CountAt memory block Offset.zero 1 → rule.exclusive elements.length old) ∧
    ArrayCopies block (rule.capacity elements.length old) elements memory copy ∧
    inPlace (.pointer memory.nextBlock Offset.zero :: rest) copy result finalMemory

/-- The entry of the C function of `entry` with the calls that copy the array first by the rule
`rule` and then run the write of `entry` on the copy. -/
def Entry.afterCopy (rule : CopyRule) (entry : Entry) : Entry where
  spec := entry.spec
  rule ghost := AfterCopy rule (entry.rule ghost)

/-- **A copy for a write exists when the changes of the old objects run** (`TakesElementsBeside`,
from `memory` to `later`). It leaves a new array beside them (`NewArray`), whose slots hold the
elements when these are values of type `lean_object *`. Every write in place on it completes a call
that copies the array first. -/
theorem AfterCopy.exists_beside {rule : CopyRule}
    {inPlace : List Value → Memory.State → Value → Memory.State → Prop} {block : Block} {old : Nat}
    {elements : List Value} {memory later : Memory.State} (valid : memory.validBlock block)
    (fields : ArrayFields memory block elements.length old)
    (slots : ArraySlots memory block elements)
    (fits : arrayDataOffset + 8 * rule.capacity elements.length old < UInt64.size)
    (exclusive : DecRef.CountAt memory block Offset.zero 1 → rule.exclusive elements.length old)
    (takes : TakesElementsBeside block elements memory later) :
    ∃ copy, later.nextBlock = memory.nextBlock ∧
      NewArray later copy (rule.capacity elements.length old) elements.length ∧
      ((∀ element ∈ elements, Scalar.CanonicalFor
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) element) →
        ArraySlots copy memory.nextBlock elements) ∧
      ∀ rest result finalMemory,
        inPlace (.pointer memory.nextBlock Offset.zero :: rest) copy result finalMemory →
          AfterCopy rule inPlace (.pointer block Offset.zero :: rest) memory result finalMemory := by
  obtain ⟨copy, copies, frontier, array⟩ :=
    ArrayCopies.exists_beside valid fits (rule.room fields.2.2.2.1) takes
  exact ⟨copy, frontier, array, copies.slots valid, fun rest _ _ write =>
    ⟨block, old, elements, rest, copy, rfl, valid, fields, slots, fits, exclusive, copies, write⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
