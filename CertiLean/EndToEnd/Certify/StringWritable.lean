/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.StringCall
public import CertiLean.Contract.ObjectsTie

/-!
# The writable string bytes

`String.Pos.Raw.set` is `lean_string_utf8_set`, which on an exclusive string writes one data byte
in place (`Contract.StringUtf8Set`). The string tie `StringCall.StringTie` gives the bytes of every
string object as readable only; `StringWritableAt count` is the tie of the source heap to the
permissions of the memory at these bytes: every data byte of every string object of the source
heap is writable at offset `stringDataOffset` of the block of its address when its count
`count object` is single-threaded (`StringWritableObject count`, at every object through
`ObjectsTie`).

* `StringWritableAt.uncounted`: the tie at no single-threaded count holds of every state.
* `StringWritableAt.keeps`: the laws of `TieKeeps` (`ObjectsTie.keeps`), so the tie goes beside the
  array, string and thunk ties.
* `StringWritableAt.replaceObject`, `StringWritableAt.allocate`: the tie survives the replacement of
  an object by one that is no string and the allocation of an object that is no string
  (`ObjectsTie.replace`, `ObjectsTie.allocate`).
* `StringWritableAt.replaceBytes`: the in-place write of the bytes of a string by bytes of the
  same length (the byte store of `lean_string_utf8_set`); `StringWritableAt.increment`: an
  increment with its count write, at the count of each header.
* `StringBytesWritable.stringAllocation`, `StringWritableAt.allocateString`: the fresh block of
  `stringAllocationMemory` (`lean_mk_string_unchecked`) has its data bytes and terminator
  writable, and the tie survives the allocation of a fresh string object at a block with writable
  bytes.
* `StringWritableAt.initialSourceOf`, `StringWritableAt.initialSource`: the tie at the source state
  of static objects whose writable bytes are given, and at the ground initial source state at the
  count of each header, whose string objects are uncounted.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- An increment leaves a count single-threaded only from a single-threaded count. -/
theorem RefCount.singleThreaded_of_increment {references : RefCount} {count m : Nat}
    (incremented : references.increment count = .singleThreaded m) :
    ∃ k, references = .singleThreaded k := by
  cases references with
  | singleThreaded k => exact ⟨k, rfl⟩
  | uncounted => cases incremented
  | stuck => cases incremented
  | multiThreaded current =>
      simp only [RefCount.increment] at incremented
      split at incremented <;> cases incremented

/-- A non-final decrement leaves a count single-threaded only from a single-threaded count. -/
theorem RefCount.singleThreaded_of_decrementNonfinal {references : RefCount} {m : Nat}
    (decremented : references.decrementNonfinal = some (.singleThreaded m)) :
    ∃ k, references = .singleThreaded k := by
  cases references with
  | singleThreaded k => exact ⟨k, rfl⟩
  | uncounted => cases decremented
  | stuck => cases decremented
  | multiThreaded current => rcases current with _ | _ | current <;> cases decremented

end CertiLean.Runtime

namespace CertiLean.Tactic.Certify.StringCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

variable {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}

/-- `StringBytesWritable memory block count`: the `count` data bytes from offset
`stringDataOffset` of `block` are writable bytes of `memory`. -/
def StringBytesWritable (memory : Memory.State) (block : Block) (count : Nat) : Prop :=
  ∀ k, k < count →
    memory.validAccess .int8Unsigned block ((stringDataOffset + k : Nat) : Int) .writable = true

/-- `StringWritableObject count object memory block`: when `object` is a string with the bytes
`bytes` and its count `count object` is single-threaded, its `bytes.length` data bytes are
writable at `block` in `memory` (`StringBytesWritable`). -/
def StringWritableObject (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (object : CertiLean.Runtime.HeapObject) (memory : Memory.State) (block : Block) : Prop :=
  ∀ size capacity length bytes, object.payload = .string size capacity length bytes →
    (∃ n, count object = .singleThreaded n) → StringBytesWritable memory block bytes.length

/-- The writable bytes of a string object read the memory only at its block. -/
theorem StringWritableObject.stable : ObjectsTie.Stable (StringWritableObject count) :=
  fun _ _ _ _ good agreement size capacity length bytes payload single k inside => by
    rw [← agreement.validAccess]; exact good size capacity length bytes payload single k inside

/-- An object that is no string has its writable bytes at every block. -/
theorem StringWritableObject.notString {object : CertiLean.Runtime.HeapObject}
    {memory : Memory.State} {block : Block}
    (notString :
      ∀ size capacity length bytes, object.payload ≠ .string size capacity length bytes) :
    StringWritableObject count object memory block :=
  fun size capacity length bytes payload _ => absurd payload (notString size capacity length bytes)

/-- **The writable string bytes at the counts `count`.** Every string object of the source heap of
`state`, with the bytes `bytes`, whose count `count object` is single-threaded has its
`bytes.length` data bytes writable at the block of its address in the world `allocation`. At
`count := fun _ => .uncounted` (the routes that write no string) it holds of every state, and the
uncounted strings (the ground strings) are left out at every count. The runtime writes into a
string in place only at the count word 1, which the counts give. -/
def StringWritableAt (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  ObjectsTie (StringWritableObject count)

/-- At no single-threaded count the writable string bytes hold of every state and memory. -/
theorem StringWritableAt.uncounted {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} :
    StringWritableAt (fun _ => .uncounted) allocation state memory :=
  fun _ _ _ _ _ _ _ _ ⟨_, single⟩ => nomatch single

/-- The writable string bytes have the laws of `TieKeeps`: a constructor object is no string. -/
theorem StringWritableAt.keeps
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (StringWritableAt count) :=
  ObjectsTie.keeps projectionIds StringWritableObject.stable fun _ _ _ _ =>
    StringWritableObject.notString fun _ _ _ _ same => by
      simp [CertiLean.Runtime.HeapObject.initialConstructor] at same

/-- The writable string bytes survive the replacement of the object at a source address `a` by
one with a payload that is no string, in every memory that agrees with `memory` at every block
other than that of `a`. -/
theorem StringWritableAt.replaceObject {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {payload : CertiLean.Runtime.Payload}
    (tie : StringWritableAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (notString : ∀ size capacity length bytes, payload ≠ .string size capacity length bytes)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    StringWritableAt count allocation (state.replaceObject a { o with payload := payload })
      later :=
  ObjectsTie.replace StringWritableObject.stable tie relation found agree
    (StringWritableObject.notString notString)

/-- The writable string bytes survive the allocation of an object whose payload is no string, in
every memory that preserves the existing blocks of `memory` and every world that extends
`allocation`. -/
theorem StringWritableAt.allocate {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (tie : StringWritableAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (notString :
      ∀ size capacity length bytes, object.payload ≠ .string size capacity length bytes) :
    StringWritableAt count laterAllocation (state.allocate object).1 later :=
  ObjectsTie.allocate StringWritableObject.stable tie relation preservation extension
    (StringWritableObject.notString notString)

/-- **The writable string bytes survive the in-place write of the bytes of a string.** The
replacement of the bytes `bytes` of the string object `o` at `a` by bytes `bytes'` of the same
length, at the same count, keeps the writable string bytes in every memory `later` that agrees with
`memory` at every block other than that of `a` and grants the writes `memory` grants at that
block (the byte store of `lean_string_utf8_set`). -/
theorem StringWritableAt.replaceBytes {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity length : Nat} {bytes bytes' : List UInt8}
    (tie : StringWritableAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (payload : o.payload = .string size capacity length bytes)
    (sameCount : count { o with payload := .string size capacity length bytes' } = count o)
    (sameLength : bytes'.length = bytes.length)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (writable :
      ∀ (chunk : Clight.MemoryChunk) (offset : Int),
        later.validAccess chunk (allocation.embedding a) offset .writable =
          memory.validAccess chunk (allocation.embedding a) offset .writable) :
    StringWritableAt count allocation
      (state.replaceObject a { o with payload := .string size capacity length bytes' }) later :=
  ObjectsTie.replace StringWritableObject.stable tie relation found agree
    fun _ _ _ _ same single k inside => by
      cases same
      rw [writable]
      exact tie a o found size capacity length bytes payload (sameCount ▸ single) k
        (sameLength ▸ inside)

/-- **The writable string bytes at the count of each header survive an increment**
(`lean_inc_ref_n`) of the heap object `o` at `a`: the count write `IncrementMemory` at the block of
`a` keeps every write permission and every other block, and an increment leaves a count
single-threaded only from a single-threaded count (`RefCount.singleThreaded_of_increment`). -/
theorem StringWritableAt.increment {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n : USize}
    (tie : StringWritableAt (·.header.references) allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding a) n later) :
    StringWritableAt (·.header.references) allocation
      (state.replaceObject a (o.withReferences (o.header.references.increment n.toNat))) later := by
  obtain ⟨rc, -, effect⟩ := effect
  refine ObjectsTie.replace StringWritableObject.stable tie relation found
    (fun block different => ?_) fun size capacity length bytes payload single k inside => ?_
  · rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.store_agreesAt_of_ne different stored
    · exact Memory.State.AgreesAt.refl _ _
  · obtain ⟨m, incremented⟩ := single
    have counted := CertiLean.Runtime.RefCount.singleThreaded_of_increment incremented
    have held := tie a o found size capacity length bytes payload counted k inside
    rcases effect with stored | ⟨-, rfl⟩
    · rw [Memory.State.validAccess_store stored]; exact held
    · exact held

/-- The fresh block of `stringAllocationMemory` (`lean_mk_string_unchecked` of `byteCount` bytes)
has its `byteCount` data bytes and the terminator after them writable: the `malloc` grants them
and the stores and the copy keep the permissions. -/
theorem StringBytesWritable.stringAllocation {memory finalMemory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    StringBytesWritable finalMemory memory.nextBlock (byteCount + 1) := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, _,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  intro k inside
  rw [Memory.State.validAccess_store terminatorStore, Memory.State.validAccess_storeBytes copyStore,
    Memory.State.validAccess_store lengthStore, Memory.State.validAccess_store capacityStore,
    Memory.State.validAccess_store sizedStore, Memory.State.validAccess_store headedStore,
    Memory.State.validAccess_store countedStore, Memory.State.validAccess_malloc mallocEquation]
  exact memory.allocate_validAccess (-8) (stringAllocationBytes byteCount) .int8Unsigned _
    .writable (by omega)
    (by simp only [Memory.chunkSize, stringAllocationBytes, stringDataOffset,
      Int.ofNat_eq_natCast]; omega)
    (by simp [Memory.aligned, Memory.chunkAlignment])

/-- The writable string bytes survive the allocation of a fresh string object of `text`
(`HeapObject.initialString text`), in every memory that preserves the existing blocks of `memory`
and every world that extends `allocation` and maps the new address to a block whose
`text.utf8ByteSize + 1` data bytes are writable in the later memory
(`StringBytesWritable.stringAllocation`). -/
theorem StringWritableAt.allocateString {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State} {text : String}
    {block : Block}
    (tie : StringWritableAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (mapped : laterAllocation.embedding allocation.sourceNext = block)
    (writable : StringBytesWritable later block (text.utf8ByteSize + 1)) :
    StringWritableAt count laterAllocation
      (state.allocate (CertiLean.Runtime.HeapObject.initialString text)).1 later :=
  ObjectsTie.allocate StringWritableObject.stable tie relation preservation extension
    fun size capacity length bytes payload _ => by
      simp only [CertiLean.Runtime.HeapObject.initialString] at payload
      injection payload with _ _ _ encoded
      rw [← encoded, CertiLean.Runtime.stringRuntimeBytes_length, relation.sourceNext_eq,
        mapped]
      exact writable

/-- **The writable string bytes at a source state of static objects.** The source state
`GroundStatics.initialSourceOf sourceNext objects` has the writable string bytes at the counts
`count` when every object below `sourceNext` has its writable bytes at the block of its address
(`StringWritableObject`). -/
theorem StringWritableAt.initialSourceOf {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (writable : ∀ address, address < sourceNext →
      StringWritableObject count (objects address) memory (allocation.embedding address)) :
    StringWritableAt count allocation (GroundStatics.initialSourceOf sourceNext objects)
      memory := by
  intro address object found
  by_cases below : address < sourceNext
  · rw [GroundStatics.initialSourceOf_heap below] at found
    cases found
    exact writable address below
  · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at found

/-- The ground string objects are uncounted, so the source state
`GroundStatics.initialSource sourceNext text` has the writable string bytes at the count of each
header. -/
theorem StringWritableAt.initialSource {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {text : SourceAddress → String} :
    StringWritableAt (·.header.references) allocation
      (GroundStatics.initialSource sourceNext text) memory :=
  StringWritableAt.initialSourceOf fun _ _ _ _ _ _ _ ⟨_, single⟩ => by
    first
      | cases single
      | simp [CertiLean.Runtime.HeapObject.groundString,
          CertiLean.Runtime.HeapObject.withReferences] at single

end CertiLean.Tactic.Certify.StringCall
