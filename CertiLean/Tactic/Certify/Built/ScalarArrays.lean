/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRangeJoin
public import CertiLean.Contract.Closing.GroundStringTie
public import CertiLean.Runtime.Concrete.CtorData
public import CertiLean.Tactic.Certify.Built.Objects

/-!
# Scalar arrays in a held heap

* `ScalarBlock`: the block of a scalar array with elements of any width, as its allocation leaves
  it.
* `exists_scalarArrayBlock`: from every memory, the block of `lean_alloc_sarray(elementBytes, size,
  capacity)` with a store of each byte.
* `HeapHeld.exists_scalarArray`: from every held heap a later one has one more scalar array, a
  `ByteArray` or a `FloatArray` for example, with any elements.

With the theorems of `Built/Objects.lean` every kind of object that a single-threaded release frees
can be placed beside every held heap.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Adjacent unsigned byte loads recover the corresponding byte range. -/
theorem State.loadedBytes {memory : State} {block : Block} {offset : Int} {bytes : List UInt8}
    (read : ∀ (i : Nat) b, bytes[i]? = some b →
      memory.load .int8Unsigned block (offset + i) = some (.int b.toUInt32)) :
    memory.loadBytes block offset bytes.length = some (injectBytes bytes) := by
  induction bytes generalizing offset with
  | nil => simp [State.loadBytes, State.rangePermission, allOffsets, getCells, injectBytes]
  | cons x xs ih =>
    have first : memory.loadBytes block offset 1 = some [.byte x] := by
      have h := read 0 x rfl
      simp only [Int.natCast_zero, Int.add_zero, State.load, State.validAccess,
        chunkSize, getCells, Int.ofNat_eq_natCast, Int.natCast_one] at h
      split at h
      · rename_i ok
        have perm := (Bool.and_eq_true _ _).mp ok |>.1
        simp only [State.loadBytes, perm, ↓reduceIte, Int.toNat_one, getCells]
        cases hc : memory.contents block offset <;> rw [hc] at h
        · simp [decode, projectBytes] at h
        · rename_i b
          rw [decode_byte] at h
          have eq := congrArg UInt32.toUInt8 (Value.int.inj (Option.some.inj h))
          simp only [UInt8.toUInt8_toUInt32] at eq
          rw [eq]
        · simp [decode, projectBytes] at h
      · contradiction
    have rest := ih (offset := offset + 1) fun i b h => by
      rw [show offset + 1 + i = offset + ((i + 1 : Nat) : Int) by omega]
      exact read (i + 1) b h
    have both := State.loadBytes_append (count := 1) (extra := xs.length) first rest
    simpa [injectBytes, Nat.add_comm] using both

/-- Each aligned group of eight bytes loads as a double with exactly those bits. -/
theorem State.floatOfBytes {memory : State} {block : Block} {bytes : List UInt8}
    (read : ∀ (i : Nat) b, bytes[i]? = some b →
      memory.load .int8Unsigned block (Int.ofNat (24 + i)) = some (.int b.toUInt32))
    (i : Nat) (within : 8 * i + 8 ≤ bytes.length) :
    memory.load .float64 block (Int.ofNat (24 + 8 * i)) =
      some (.float (UInt64.ofNat (natOfBytes ((bytes.drop (8 * i)).take 8)))) := by
  have all := State.loadedBytes (offset := 24) (block := block) (memory := memory)
    (bytes := bytes) fun j b h => by simpa using read j b h
  have sub := State.loadBytes_of_loadBytes_sub (offset := 24) (n := bytes.length) all within
  have alignedAt : aligned .float64 (24 + ((8 * i : Nat) : Int)) = true := by
    simp [aligned, chunkAlignment]
  have loaded := State.load_of_loadBytes sub alignedAt
  have eq : (injectBytes bytes |>.drop (8 * i) |>.take 8) = injectBytes ((bytes.drop (8 * i)).take 8) := by
    simp only [injectBytes, List.map_take, List.map_drop]
  rw [eq] at loaded
  simpa [decode, projectBytes_injectBytes] using loaded

/-- Binary64 element lookup in the little-endian list agrees with its load. -/
theorem State.floatElements {memory : State} {block : Block} {bytes : List UInt8}
    (read : ∀ i b, bytes[i]? = some b →
      memory.load .int8Unsigned block (Int.ofNat (24 + i)) = some (.int b.toUInt32))
    (i : Nat) (x : UInt64) (found :
      (CertiLean.Source.Model.ScalarKind.float.elements bytes)[i]? = some x) :
    memory.load .float64 block (Int.ofNat (24 + 8 * i)) = some (.float x) := by
  simp only [CertiLean.Source.Model.ScalarKind.elements] at found
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at lt
  exact State.floatOfBytes read i (by omega)
end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **The block of a scalar array** with elements of `width` bytes and the capacity `cap`, as
`lean_alloc_sarray` leaves it: its header has the width and no linear mark, and it has its capacity,
the size word of `malloc` and the permissions of the allocation, for writes and for the release. -/
structure ScalarBlock (width : Nat) (memory : Memory.State) (block : Block) (cap : Nat) :
    Prop where
  header : ∃ bytes, memory.load .int32 block 4 = some (.int (setHeaderTagOther
    (sizeFieldCarrier bytes) (CertiLean.Runtime.SpecialTag.encode .scalarArray) width))
  capacity : memory.load .int64 block 16 = some (.long (UInt64.ofNat cap))
  fits : 24 + width * cap < 2 ^ 64
  allocation : memory.load .int64 block (-8) =
    some (.long (Offset.ofInt (Int.ofNat (24 + width * cap))))
  free : memory.rangePermission .current block (-8) (Int.ofNat (24 + width * cap)) .freeable =
    true

namespace ScalarBlock

variable {width cap : Nat} {memory : Memory.State} {block : Block}

/-- Every part of the block after the word of `malloc` can be written. -/
theorem writable (held : ScalarBlock width memory block cap) {low high : Int} (start : -8 ≤ low)
    (ordered : low ≤ high) (inside : high ≤ Int.ofNat (24 + width * cap)) :
    memory.rangePermission .current block low high .writable = true :=
  memory.rangePermission_of_subrange _ _ _ _ _ _ _
    (Memory.State.rangePermission_of_freeable held.free .writable)
    (Int.le_trans start (Int.le_trans ordered inside)) start inside ordered

/-- The block of a byte array has what the writes of bytes ask for. -/
theorem bytes (held : ScalarBlock 1 memory block cap) :
    ByteSpace memory block cap ∧ ByteOwner memory block cap := by
  have write := held.writable (low := 0) (by decide) (Int.natCast_nonneg _) (Int.le_refl _)
  obtain ⟨header, capacity, fits, allocation, free⟩ := held
  rw [Nat.one_mul] at fits allocation free write
  exact ⟨⟨header, capacity, fits⟩, allocation, free, write⟩

end ScalarBlock

/-- The block that `lean_alloc_sarray` and a store of each byte leave has the contents of the array
and the storage of its allocation, at every width of an element. -/
theorem exists_scalarArrayStorage (memory : Memory.State) {elementBytes size capacity : Nat}
    {bytes : List UInt8} (element : elementBytes < 128)
    (room : bytes.length ≤ elementBytes * capacity)
    (fits : 24 + elementBytes * capacity < 2 ^ 64) :
    ∃ laterMemory, ScalarBlock elementBytes laterMemory memory.nextBlock capacity ∧
      ObjectAllocationMemory memory laterMemory ∧
      DecRef.CountAt laterMemory memory.nextBlock Offset.zero 1 ∧
      laterMemory.validAccess .int32 memory.nextBlock 0 .writable = true ∧
      SpecialHeader .scalarArray laterMemory memory.nextBlock ∧
      laterMemory.load .int64 memory.nextBlock 8 = some (.long (UInt64.ofNat size)) ∧
      ∀ index byte, bytes[index]? = some byte →
        laterMemory.load .int8Unsigned memory.nextBlock (Int.ofNat (24 + index)) =
          some (.int byte.toUInt32) := by
  obtain ⟨start, malloc⟩ :=
    memory.malloc_exists (Int.ofNat (24 + elementBytes * capacity)) (Int.natCast_nonneg _)
  have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have writable (chunk : Clight.MemoryChunk) (offset : Nat)
      (inside : offset + Memory.chunkSize chunk ≤ 24 + elementBytes * capacity)
      (aligned : Memory.aligned chunk (Int.ofNat offset) = true) :
      start.validAccess chunk memory.nextBlock (Int.ofNat offset) .writable = true := by
    rw [Memory.State.validAccess_malloc malloc]
    exact memory.allocate_validAccess (-8) _ chunk _ .writable
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega) aligned
  -- The stores: two words of 32 bits, two of 64 bits, and the bytes.
  let header := setHeaderTagOther 0 CertiLean.Runtime.SpecialTag.scalarArray.encode elementBytes
  let first := storeSlots memory.nextBlock .int32 (fun index => 4 * index) 0
    [.int 1, .int header] start
  let second := storeSlots memory.nextBlock .int64 (fun index => 8 + 8 * index) 0
    [.long (UInt64.ofNat size), .long (UInt64.ofNat capacity)] first
  let last := storeSlots memory.nextBlock .int8Unsigned (fun index => 24 + index) 0
    (bytes.map fun byte => .int byte.toUInt32) second
  have below {chunk : Clight.MemoryChunk} {offset : Nat}
      (inside : offset + Memory.chunkSize chunk ≤ 24) :
      last.load chunk memory.nextBlock (Int.ofNat offset) =
        second.load chunk memory.nextBlock (Int.ofNat offset) :=
    load_storeSlots_below _ _ _ fun _ _ => Nat.le_trans inside (Nat.le_add_right _ _)
  have half {index : Nat} {word : UInt32}
      (found : [Value.int 1, .int header][index]? = some (.int word)) (small : index < 2) :
      last.load .int32 memory.nextBlock (Int.ofNat (4 * index)) = some (.int word) := by
    rw [below (by simp only [Memory.chunkSize]; omega)]
    refine (load_storeSlots_below _ _ _ fun _ _ => by
      simp only [Memory.chunkSize]; omega).trans ?_
    have read := load_storeSlots_self (block := memory.nextBlock) (chunk := .int32)
      (offset := fun index => 4 * index) 0 index _ start _ found
      (by
        rw [Nat.zero_add]
        exact writable .int32 _ (by simp only [Memory.chunkSize]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega))
      fun later above => by simp only [Memory.chunkSize]; omega
    rwa [Nat.zero_add, Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.signedIntType) (chunk := .int32) (value := .int word)
      (by rfl) (by rfl)] at read
  have full {index : Nat} {word : UInt64}
      (found : [Value.long (UInt64.ofNat size), .long (UInt64.ofNat capacity)][index]? =
        some (.long word)) (small : index < 2) :
      last.load .int64 memory.nextBlock (Int.ofNat (8 + 8 * index)) = some (.long word) := by
    rw [below (by simp only [Memory.chunkSize]; omega)]
    have read := load_storeSlots_self (block := memory.nextBlock) (chunk := .int64)
      (offset := fun index => 8 + 8 * index) 0 index _ first _ found
      (by
        rw [Nat.zero_add]
        exact validAccess_storeSlots _ _ _ (writable .int64 _
          (by simp only [Memory.chunkSize]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega)))
      fun later above => by simp only [Memory.chunkSize]; omega
    rwa [Nat.zero_add, Memory.decode_encode_of_canonical
      (type := ProjectionHeaderClight.uint64Type) (chunk := .int64) (value := .long word)
      (by rfl) trivial] at read
  -- No store changes the word of `malloc` before the block or a permission.
  have kept (P : Memory.State → Prop)
      (store : ∀ (chunk : Clight.MemoryChunk) (offset : Nat) (value : Value)
        (earlier stored : Memory.State), P earlier →
          earlier.store chunk memory.nextBlock (Int.ofNat offset) value = some stored → P stored)
      (holds : P start) : P last :=
    storeSlots_induction P _ _ _ (fun _ _ _ _ _ _ => store _ _ _ _ _) <|
      storeSlots_induction P _ _ _ (fun _ _ _ _ _ _ => store _ _ _ _ _) <|
        storeSlots_induction P _ _ _ (fun _ _ _ _ _ _ => store _ _ _ _ _) holds
  have word : last.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (Int.ofNat (24 + elementBytes * capacity)))) :=
    kept (fun later => later.load .int64 memory.nextBlock (-8) = _)
      (fun _ offset _ _ _ holds store => (Memory.State.load_store_other_same_block store
        (.inr (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))).trans holds)
      (Memory.State.load_malloc malloc)
  have freeable : last.rangePermission .current memory.nextBlock (-8)
      (Int.ofNat (24 + elementBytes * capacity)) .freeable = true :=
    kept (fun later => later.rangePermission .current memory.nextBlock (-8) _ .freeable = true)
      (fun _ _ _ _ _ holds store => (Memory.State.rangePermission_store store ..).trans holds)
      ((Memory.State.rangePermission_store malloc ..).trans
        (memory.allocate_rangePermission (-8) _ .freeable))
  have frontier : last.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock :=
    kept (fun later => later.nextBlock = _)
      (fun _ _ _ _ _ holds store => (Memory.State.nextBlock_store store).trans holds)
      (Memory.State.nextBlock_malloc malloc)
  have headerRead : last.load .int32 memory.nextBlock 4 = some (.int header) :=
    half (index := 1) rfl (by decide)
  refine ⟨last, ⟨⟨0, headerRead⟩, full (index := 1) rfl (by decide), fits, word, freeable⟩,
    ⟨?_, ?_, frontier⟩, half (index := 0) rfl (by decide), ?_, ⟨?_, ?_, ?_⟩,
    full (index := 0) rfl (by decide), fun index byte found => ?_⟩
  · exact kept (fun later => memory.PreservesExistingBlocks later)
      (fun _ _ _ _ _ holds store => holds.store fresh store)
      (Memory.State.malloc_preservesExistingBlocks malloc)
  · unfold Memory.State.validBlock
    rw [frontier]
    exact memory.allocate_validBlock_new (-8) 0
  · exact kept (fun later => later.validAccess .int32 memory.nextBlock 0 .writable = true)
      (fun _ _ _ _ _ holds store => (Memory.State.validAccess_store store ..).trans holds)
      (writable .int32 0 (by simp only [Memory.chunkSize]; omega) (by decide))
  · have read := dereference_headerField (position := 24) (width := 8) headerRead (by decide)
      (by decide)
    rwa [extractBitfield_setHeaderTagOther _ _ _ (by decide)] at read
  · refine ⟨_, word, ?_⟩
    rwa [Offset.intOfNat_toNat_ofInt (value := Int.ofNat (24 + elementBytes * capacity))
      (Int.natCast_nonneg _) (by simp only [Int.ofNat_eq_natCast]; omega)]
  · refine ⟨UInt32.ofNat elementBytes, UInt64.ofNat capacity, ?_,
      full (index := 1) rfl (by decide), word.trans ?_⟩
    · have read := dereference_headerField (position := 16) (width := 8) headerRead (by decide)
        (by decide)
      rwa [extractBitfield_otherByte_setHeaderTagOther _ _ _ (by omega)] at read
    · have masked : (UInt32.ofNat elementBytes &&& 0x7f).toUInt64 = UInt64.ofNat elementBytes := by
        apply UInt64.toNat.inj
        have mask := Nat.and_two_pow_sub_one_eq_mod elementBytes 7
        simp only [UInt32.toNat_toUInt64, UInt32.toNat_and, UInt32.toNat_ofNat',
          UInt64.toNat_ofNat', UInt32.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact mask.trans (Nat.mod_eq_of_lt element)
      rw [masked, Offset.ofInt_natCast, UInt64.ofNat_add, UInt64.ofNat_mul]
      rfl
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    have read := load_storeSlots_self (block := memory.nextBlock) (chunk := .int8Unsigned)
      (offset := fun index => 24 + index) 0 index (bytes.map fun byte => .int byte.toUInt32)
      second (.int byte.toUInt32) (by simp [found])
      (by
        rw [Nat.zero_add]
        exact validAccess_storeSlots _ _ _ (validAccess_storeSlots _ _ _ (writable .int8Unsigned _
          (by simp only [Memory.chunkSize]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment]))))
      fun later above => by simp only [Memory.chunkSize]; omega
    rw [Nat.zero_add] at read
    refine read.trans ?_
    simp only [Memory.encode, Memory.injectBytes, Memory.bytesOfNat_uint8, List.map_cons,
      List.map_nil, Memory.decode_byte]

/-- **The block of a scalar array.** From every memory, `malloc` of the size of the array, the
stores of `lean_alloc_sarray` (the count 1, the header with the tag 248 and the size of an element,
the size and the capacity) and a store of each byte give a memory that keeps every older block. The
new block has these contents, its count can be written, and it has the header that a release
reads. -/
theorem exists_scalarArrayBlock (memory : Memory.State) {elementBytes size capacity : Nat}
    {bytes : List UInt8} (element : elementBytes < 128)
    (room : bytes.length ≤ elementBytes * capacity)
    (fits : 24 + elementBytes * capacity < 2 ^ 64) :
    ∃ laterMemory, ObjectAllocationMemory memory laterMemory ∧
      DecRef.CountAt laterMemory memory.nextBlock Offset.zero 1 ∧
      laterMemory.validAccess .int32 memory.nextBlock 0 .writable = true ∧
      SpecialHeader .scalarArray laterMemory memory.nextBlock ∧
      laterMemory.load .int64 memory.nextBlock 8 = some (.long (UInt64.ofNat size)) ∧
      ∀ index byte, bytes[index]? = some byte →
        laterMemory.load .int8Unsigned memory.nextBlock (Int.ofNat (24 + index)) =
          some (.int byte.toUInt32) := by
  obtain ⟨m, _, rest⟩ := exists_scalarArrayStorage memory (size := size) element room fits
  exact ⟨m, rest⟩

open CertiLean.Source.Model (ScalarKind)

/-- The exact block produced by the scalar allocator is fresh for the
requested route, including readers and writers at width one. -/
theorem RouteTie.Fresh.scalarStorage {need : RouteConfig} {code : Lean.Name → Value}
    {strings : Prop} {ghost : MpzGhost} {w : BlockAllocation} {m : Memory.State} {b : Block}
    {elementBytes size capacity : Nat} {bytes : List UInt8}
    (length : bytes.length = elementBytes * size) (room : size ≤ capacity)
    (fits : 24 + elementBytes * capacity < 2 ^ 64)
    (storage : ScalarBlock elementBytes m b capacity)
    (header : SpecialHeader .scalarArray m b)
    (sized : m.load .int64 b 8 = some (.long (UInt64.ofNat size)))
    (read : ∀ i byte, bytes[i]? = some byte →
      m.load .int8Unsigned b (Int.ofNat (24 + i)) = some (.int byte.toUInt32)) :
    RouteTie.Fresh need code strings ghost w ⟨⟨.singleThreaded 1, 248, elementBytes⟩,
      .scalarArray elementBytes size capacity bytes⟩ m b :=
  { released := fun _ => .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .scalarArray,
      .inr (.inl ⟨rfl, _, _, _, _, rfl⟩)⟩))))
    scalarHeaders := fun _ kind select _ => by
      rcases select with ⟨_, _, _, _, _, same⟩ | ⟨rfl, -⟩ | ⟨_, _, _, same, _⟩
      · cases same
      · exact header
      · cases same
    others := fun _ _ valid => ⟨valid, (by decide : 248 < UInt32.size), header.tagRead⟩
    byteSpace := fun _ _ _ _ payload => by cases payload; exact storage.bytes.1
    byteOwner := fun _ _ _ _ _ payload => by cases payload; exact storage.bytes.2
    byteArrays := fun _ _ _ _ payload => by
      cases payload
      refine ⟨_, rfl, ?_, ?_, read⟩
      · simp only [CertiLean.Source.Claim.arrayDataOffset, ScalarKind.offset, UInt64.size]
        omega
      · rw [length, Nat.one_mul]
        exact sized
    floatArrays := fun _ _ _ _ payload => by
      cases payload
      have len := ScalarKind.length (k := .float) length
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [len]
        simp only [CertiLean.Source.Claim.arrayDataOffset, ScalarKind.offset, UInt64.size]
        simp only [ScalarKind.width] at fits
        omega
      · rw [len]
        exact sized
      · intro i x found
        exact Memory.State.floatElements read i x found }

/-- Place a scalar array, with the storage of its allocation, which a later write needs. -/
theorem HeapHeld.exists_scalarArrayStorage {need : RouteNeeds} {strings : Prop} {code : Lean.Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (held : HeapHeld need code strings reserved allocation state memory)
    {elementBytes size capacity : Nat} {bytes : List UInt8} (element : elementBytes < 128)
    (length : bytes.length = elementBytes * size) (room : size ≤ capacity)
    (fits : 24 + elementBytes * capacity < 2 ^ 64) :
    ∃ laterMemory, ScalarBlock elementBytes laterMemory memory.nextBlock capacity ∧
      memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocate ⟨⟨.singleThreaded 1, 248, elementBytes⟩,
          .scalarArray elementBytes size capacity bytes⟩).1 laterMemory ∧
      laterMemory.load .int64 memory.nextBlock 8 = some (.long (UInt64.ofNat size)) ∧
      ∀ index byte, bytes[index]? = some byte →
        laterMemory.load .int8Unsigned memory.nextBlock (Int.ofNat (24 + index)) =
          some (.int byte.toUInt32) := by
  have inside : bytes.length ≤ elementBytes * capacity :=
    length ▸ Nat.mul_le_mul_left elementBytes room
  obtain ⟨laterMemory, storage, allocated, count, writable, header, sized, read⟩ :=
    Runtime.exists_scalarArrayStorage memory (size := size) element inside fits
  refine ⟨laterMemory, storage, allocated.1, ?_, sized, read⟩
  exact (held.place (object := ⟨⟨.singleThreaded 1, 248, elementBytes⟩,
      .scalarArray elementBytes size capacity bytes⟩) ⟨Nat.one_pos, rfl, .inl rfl, element, room, length⟩
    (fun _ _ _ => nofun) allocated
    ⟨⟨1, count, by decide, by decide⟩, (by decide : 1 + 0 < 2 ^ 31), fun _ => writable⟩
    (containers := false)
    (RouteTie.Fresh.scalarStorage length room fits storage header sized read)).2

/-- **From every held heap a later one has one more scalar array**, with elements of `elementBytes`
bytes, any bytes and any capacity whose size fits in 64 bits: the object of
`lean_alloc_sarray` after the stores of its elements. Every older block is kept. -/
theorem HeapHeld.exists_scalarArrayWithContents {need : RouteNeeds} {strings : Prop} {code : Lean.Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (held : HeapHeld need code strings reserved allocation state memory)
    {elementBytes size capacity : Nat} {bytes : List UInt8} (element : elementBytes < 128)
    (length : bytes.length = elementBytes * size) (room : size ≤ capacity)
    (fits : 24 + elementBytes * capacity < 2 ^ 64) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocate ⟨⟨.singleThreaded 1, 248, elementBytes⟩,
          .scalarArray elementBytes size capacity bytes⟩).1 laterMemory ∧
      laterMemory.load .int64 memory.nextBlock 8 = some (.long (UInt64.ofNat size)) ∧
      ∀ index byte, bytes[index]? = some byte →
        laterMemory.load .int8Unsigned memory.nextBlock (Int.ofNat (24 + index)) =
          some (.int byte.toUInt32) := by
  obtain ⟨m, _, rest⟩ := held.exists_scalarArrayStorage element length room fits
  exact ⟨m, rest⟩

/-- **From every held heap a later one has one more scalar array**, with elements of `elementBytes`
bytes, any bytes and any capacity whose size fits in 64 bits: the object of
`lean_alloc_sarray` after the stores of its elements. Every older block is kept. -/
theorem HeapHeld.exists_scalarArray {need : RouteNeeds} {strings : Prop} {code : Lean.Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (held : HeapHeld need code strings reserved allocation state memory)
    {elementBytes size capacity : Nat} {bytes : List UInt8} (element : elementBytes < 128)
    (length : bytes.length = elementBytes * size) (room : size ≤ capacity)
    (fits : 24 + elementBytes * capacity < 2 ^ 64) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocate ⟨⟨.singleThreaded 1, 248, elementBytes⟩,
          .scalarArray elementBytes size capacity bytes⟩).1 laterMemory := by
  obtain ⟨later, kept, placed, -⟩ := held.exists_scalarArrayWithContents element length room fits
  exact ⟨later, kept, placed⟩

end CertiLean.CompCert.V318.Concrete.Runtime
