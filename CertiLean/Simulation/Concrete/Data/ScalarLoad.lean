/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarAlloc
public import CertiLean.Simulation.Concrete.Data.ScalarSetCall

/-!
# Typed loads from the scalar area of a constructor block

The memory half of `sproj` and `uproj` on the concrete model, for every CompCert chunk and so for
every scalar width at once (the getters `lean_ctor_get_uint8` to `lean_ctor_get_uint64`,
`lean_ctor_get_float`, `lean_ctor_get_float32` and `lean_ctor_get_usize` end in one typed load):

* `Memory.State.cell_of_load_int8Unsigned`: a cell that loads with `Mint8unsigned` as the zero
  extension of a byte holds that concrete byte and has current readable permission;
* `Memory.State.load_of_byteLoads`: when every byte of `bytes` loads with `Mint8unsigned` at
  `offset + index`, the load of any chunk of size `bytes.length` at an `offset` aligned for the
  chunk decodes `bytes`;
* `ConstructorScalarRelation.load`: in a block whose `size_t` and scalar area is related
  (`ConstructorScalarRelation`), the load of any chunk at the scalar offset `offset`, a multiple
  of the chunk size inside the scalar bytes, decodes the scalar bytes at `offset`;
  `ConstructorScalarRelation.load_encoded` returns the value `value` itself when those bytes are
  `encode chunk value` and `value` is canonical for a Clight type accessed by that chunk
  (`decode_encode_of_canonical`);
* `EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad`: when every constructor object
  has its scalar area related (`EmbeddedConstructorScalarHeapRelation`, the invariant that
  `ScalarLocatedRecursive` carries), the load of the chunk of a field type at byte
  `8 + 8 * wordIndex + offset` of the block of a little-endian source `ScalarProjection`
  returns the target value of the projected scalar, for all six field types by one proof;
* `EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad`: the `Mint64` load at byte
  `8 + 8 * index` of the block of a source `USizeProjection` returns its word;
* `EmbeddedConstructorScalarHeapRelation.scalarProjectionDereference` and
  `usizeProjectionDereference`: the same reads as the Clight dereference of the typed pointer that
  the getters end in, at any pointer offset whose value is that byte;
* `ConstructorScalarRelation.load_ofConstructorAllocation`: the premises of
  `ConstructorScalarRelation.load` are met together from every memory, by the block of
  `lean_alloc_ctor` with four scalar bytes, whose 32-bit scalar word at offset `0` loads as zero;
  `EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad_satisfiable`: the premises of
  `scalarProjectionLoad` and `scalarProjectionDereference` are met together from every memory,
  by the source and target allocation of a constructor with one scalar byte and its `UInt8`
  projection at offset `0`; `EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad_satisfiable`:
  the premises of `usizeProjectionLoad` and `usizeProjectionDereference` are met together from
  every memory, by the allocation of a constructor with one `size_t` field, the store of its zero
  word and its projection at index `0`.

Every statement is over all blocks, layouts, offsets and chunks, so for every program. The base
heap relation of the simulation (`EmbeddedConstructorBlockRelation`) does not relate the scalar
area; these loads take the scalar heap relation as a premise. The offset of a scalar load is a
multiple of its width (CompCert's alignment of the chunk) by premise.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A cell that loads with `Mint8unsigned` as the zero extension of `byte` holds `byte`, with
current readable permission. -/
theorem State.cell_of_load_int8Unsigned {memory : State} {block : Block} {offset : Int}
    {byte : UInt8}
    (loaded : memory.load .int8Unsigned block offset = some (.int byte.toUInt32)) :
    memory.contents block offset = .byte byte ∧
      memory.hasPermission .current block offset .readable = true := by
  unfold State.load at loaded
  split at loaded
  · rename_i valid
    simp only [Option.some.injEq, chunkSize, getCells] at loaded
    simp only [State.validAccess, Bool.and_eq_true, chunkSize, Int.ofNat_eq_natCast] at valid
    have permission := (memory.rangePermission_eq_true_iff .current block offset
      (offset + ((1 : Nat) : Int)) .readable (by omega)).mp valid.1 offset (Int.le_refl _)
      (by omega)
    refine ⟨?_, permission⟩
    generalize memory.contents block offset = cell at loaded
    cases cell with
    | byte found =>
        rw [decode_byte] at loaded
        simp only [Value.int.injEq] at loaded
        exact congrArg MemValue.byte (UInt8.toUInt32_inj.mp loaded)
    | _ => simp [decode, projectBytes] at loaded
  · contradiction

/-- The cells at `offset` are the concrete bytes `bytes` when the cell at `offset + index` is
`bytes[index]` for every index. -/
theorem getCells_of_bytes (contents : Int → MemValue) (offset : Int) (bytes : List UInt8)
    (cells : ∀ (index : Nat) (byte : UInt8), bytes[index]? = some byte →
      contents (offset + index) = .byte byte) :
    getCells contents offset bytes.length = injectBytes bytes := by
  induction bytes generalizing offset with
  | nil => rfl
  | cons first rest inductionHypothesis =>
      simp only [List.length_cons, getCells, injectBytes, List.map_cons]
      have head := cells 0 first rfl
      rw [show offset + ((0 : Nat) : Int) = offset by omega] at head
      rw [head]
      congr 1
      refine inductionHypothesis (offset + 1) fun index byte entry => ?_
      have shifted := cells (index + 1) byte (by simpa using entry)
      rw [show offset + 1 + (index : Int) = offset + ((index + 1 : Nat) : Int) by omega]
      exact shifted

/-- When every byte of `bytes` loads with `Mint8unsigned` at `offset + index`, the load of a chunk
of size `bytes.length` at an `offset` aligned for it decodes `bytes`. -/
theorem State.load_of_byteLoads {memory : State} {block : Block} {offset : Int}
    {bytes : List UInt8} (chunk : Clight.MemoryChunk)
    (size : bytes.length = chunkSize chunk)
    (alignedAt : aligned chunk offset = true)
    (loads : ∀ (index : Nat) (byte : UInt8), bytes[index]? = some byte →
      memory.load .int8Unsigned block (offset + index) = some (.int byte.toUInt32)) :
    memory.load chunk block offset = some (decode chunk (injectBytes bytes)) := by
  have valid : memory.validAccess chunk block offset .readable = true := by
    simp only [State.validAccess, Bool.and_eq_true, Int.ofNat_eq_natCast]
    refine ⟨(memory.rangePermission_eq_true_iff .current block offset _ .readable
      (by omega)).mpr fun current lower upper => ?_, alignedAt⟩
    have inside : (current - offset).toNat < bytes.length := by omega
    have entry : bytes[(current - offset).toNat]? = some bytes[(current - offset).toNat] :=
      List.getElem?_eq_getElem inside
    have cell := State.cell_of_load_int8Unsigned (loads _ _ entry)
    rw [show offset + ((current - offset).toNat : Int) = current by omega] at cell
    exact cell.2
  unfold State.load
  simp only [valid, ite_true]
  rw [← size, getCells_of_bytes _ _ _ fun index byte entry =>
    (State.cell_of_load_int8Unsigned (loads index byte entry)).1]

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence

/-- In a block whose scalar area is related, the load of any chunk at scalar offset `offset`, a
multiple of the chunk size, decodes the `chunkSize chunk` scalar bytes at `offset`. -/
theorem ConstructorScalarRelation.load
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {memory : Memory.State} {block : Block}
    (relation : ConstructorScalarRelation objectFields usizeFields scalarBytes memory block)
    (chunk : Clight.MemoryChunk) {offset : Nat}
    (alignedOffset : offset % Memory.chunkSize chunk = 0)
    (inside : offset + Memory.chunkSize chunk ≤ scalarBytes.length) :
    memory.load chunk block
        (Int.ofNat (8 + 8 * (objectFields.length + usizeFields.length) + offset)) =
      some (Memory.decode chunk
        (Memory.injectBytes ((scalarBytes.drop offset).take (Memory.chunkSize chunk)))) := by
  have length :
      ((scalarBytes.drop offset).take (Memory.chunkSize chunk)).length =
        Memory.chunkSize chunk := by
    simp only [List.length_take, List.length_drop]
    omega
  apply Memory.State.load_of_byteLoads chunk length
  · simp only [Memory.aligned, decide_eq_true_eq, Int.ofNat_eq_natCast]
    cases chunk <;>
      simp only [Memory.chunkSize, Memory.chunkAlignment] at alignedOffset ⊢ <;> omega
  · intro index byte entry
    have bound : index < Memory.chunkSize chunk := by
      have := (List.getElem?_eq_some_iff.mp entry).1
      simp at this
      omega
    have reading := relation.scalarRead (offset + index) byte (by
      simpa [List.getElem?_take, bound, List.getElem?_drop] using entry)
    rw [← reading]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    omega

/-- In a block whose scalar area is related, the load of a chunk at a scalar offset whose bytes
are `encode chunk value`, for a value canonical for a Clight type accessed by that chunk, returns
the value. -/
theorem ConstructorScalarRelation.load_encoded
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {memory : Memory.State} {block : Block}
    (relation : ConstructorScalarRelation objectFields usizeFields scalarBytes memory block)
    {type : Clight.CType} {chunk : Clight.MemoryChunk} {value : Value} {offset : Nat}
    (access : accessMode type = .byValue chunk)
    (canonical : Scalar.CanonicalFor type value)
    (alignedOffset : offset % Memory.chunkSize chunk = 0)
    (inside : offset + Memory.chunkSize chunk ≤ scalarBytes.length)
    (encoded : Memory.encode chunk value =
      Memory.injectBytes ((scalarBytes.drop offset).take (Memory.chunkSize chunk))) :
    memory.load chunk block
        (Int.ofNat (8 + 8 * (objectFields.length + usizeFields.length) + offset)) =
      some value := by
  rw [relation.load chunk alignedOffset inside, ← encoded,
    Memory.decode_encode_of_canonical access canonical]

open Lean.Compiler.LCNF in
/-- When every constructor object has its scalar area related, the load that
`lean_ctor_get_<type>(o, 8 * wordIndex + offset)` ends in (the chunk of the field type `fieldType`
at byte `8 + 8 * wordIndex + offset` of the block of `o`) returns the target value of the scalar
that a little-endian source `ScalarProjection` reads, at every field type and every aligned
offset. -/
theorem EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {blocks : SourceAddress → Block}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {wordIndex offset : Nat} {type : Lean.Expr} {scalar : SourceScalar}
    {fieldType : ScalarFieldType} {target : Value}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (projection : CertiLean.Runtime.ScalarProjection .little wordIndex offset type
      (.heap address) source source (.scalar scalar))
    (typed : fieldType.supported.expr = type)
    (relation : ValueRelation blocks (.scalar scalar) target)
    (alignedOffset :
      offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0) :
    memory.load (ScalarSetRuntimeLayer.valueChunk fieldType) (embedding address)
        (Int.ofNat (8 + 8 * wordIndex + offset)) =
      some target := by
  cases projection with
  | constructor lookup payload index typeMatch stored bound slice =>
    subst index
    have fieldTyped : scalar.impureType = fieldType.supported.expr := typeMatch.trans typed.symm
    have encoded := relation.encode_storedBytes fieldTyped stored
    have size :=
      (Memory.encode_length (ScalarSetRuntimeLayer.valueChunk fieldType) target).symm.trans
        (congrArg List.length encoded)
    simp only [Memory.injectBytes, List.length_map] at size
    rw [← size] at slice bound
    exact (scalarHeap address _ _ _ _ lookup payload).load_encoded
      (by cases fieldType <;> rfl) (relation.canonical_clightValueType fieldTyped)
      alignedOffset bound (by rw [slice]; exact encoded)

/-- When every constructor object has its `size_t` area related, the `Mint64` load that
`lean_ctor_get_usize(o, index)` ends in (byte `8 + 8 * index` of the block of `o`) returns the
word that a source `USizeProjection` reads. -/
theorem EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {index : Nat} {word : UInt64}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (projection : CertiLean.Runtime.USizeProjection index (.heap address) source source
      (.scalar (.usize word))) :
    memory.load .int64 (embedding address) (Int.ofNat (8 + 8 * index)) = some (.long word) := by
  cases projection with
  | constructor lookup payload below field =>
      have reading := (scalarHeap address _ _ _ _ lookup payload).usizeRead _ word field
      rwa [show _ + (index - _) = index by omega] at reading

/-- The read of `scalarProjectionLoad` as the Clight dereference `*(T *)p` that the scalar
getters end in: at a pointer offset `fieldOffset` whose value is byte `8 + 8 * wordIndex + offset`
and that leaves room for the chunk below `2 ^ 64`, the full dereference at the field's Clight
type is the related target value. -/
theorem EmbeddedConstructorScalarHeapRelation.scalarProjectionDereference
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {blocks : SourceAddress → Block}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {wordIndex offset : Nat} {type : Lean.Expr} {scalar : SourceScalar}
    {fieldType : ScalarFieldType} {target : Value} {fieldOffset : Offset}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (projection : CertiLean.Runtime.ScalarProjection .little wordIndex offset type
      (.heap address) source source (.scalar scalar))
    (typed : fieldType.supported.expr = type)
    (relation : ValueRelation blocks (.scalar scalar) target)
    (alignedOffset :
      offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (located : fieldOffset.toNat = 8 + 8 * wordIndex + offset)
    (fits : 8 + 8 * wordIndex + offset +
      Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) ≤ 2 ^ 64) :
    Memory.dereference (ScalarSetHeaderClight.clightValueType fieldType) memory
      (embedding address) fieldOffset .full target := by
  have access : accessMode (ScalarSetHeaderClight.clightValueType fieldType) =
      .byValue (ScalarSetRuntimeLayer.valueChunk fieldType) := by
    cases fieldType <;> rfl
  unfold Memory.dereference Memory.dereferenceLocation
  rw [access]
  simp only [Memory.State.loadPointer, located, fits, ite_true]
  exact scalarHeap.scalarProjectionLoad projection typed relation alignedOffset

/-- The read of `usizeProjectionLoad` as the Clight dereference `*(size_t *)p` that
`lean_ctor_get_usize` ends in: at a pointer offset whose value is byte `8 + 8 * index` and that
leaves room for eight bytes below `2 ^ 64`, the full dereference at `uint64_t` is the word. -/
theorem EmbeddedConstructorScalarHeapRelation.usizeProjectionDereference
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {source : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {index : Nat} {word : UInt64} {fieldOffset : Offset}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (projection : CertiLean.Runtime.USizeProjection index (.heap address) source source
      (.scalar (.usize word)))
    (located : fieldOffset.toNat = 8 + 8 * index)
    (fits : 8 + 8 * index + 8 ≤ 2 ^ 64) :
    Memory.dereference ScalarClight.uint64Type memory (embedding address) fieldOffset .full
      (.long word) := by
  unfold Memory.dereference Memory.dereferenceLocation
  simp only [show accessMode ScalarClight.uint64Type = .byValue .int64 from rfl,
    Memory.State.loadPointer, located, Memory.chunkSize, fits, ite_true]
  exact scalarHeap.usizeProjectionLoad projection

/--
The premises of `ConstructorScalarRelation.load` are met together from every memory: after
`lean_alloc_ctor` of a constructor with the object fields `objectFields`, no `size_t` field and
four scalar bytes, the fresh block relates its scalar area to four zero bytes, and its `Mint32`
load at the scalar offset `0`, aligned and inside the scalar bytes, is the zero word.
-/
theorem ConstructorScalarRelation.load_ofConstructorAllocation (memory : Memory.State)
    (tag : Nat) (objectFields : List SourceValue) :
    ∃ finalMemory,
      ConstructorScalarRelation objectFields (List.replicate 0 0) (List.replicate 4 0)
          finalMemory memory.nextBlock ∧
        finalMemory.load .int32 memory.nextBlock
            (Int.ofNat (8 + 8 * (objectFields.length + (List.replicate 0 (0 : UInt64)).length) +
              0)) =
          some (.int 0) := by
  obtain ⟨finalMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition memory tag objectFields.length 0 4
  have relation := ConstructorScalarRelation.ofConstructorAllocation transition (by decide)
  refine ⟨finalMemory, relation, ?_⟩
  rw [relation.load .int32 (by decide) (by simp [Memory.chunkSize])]
  rfl

open Lean.Compiler.LCNF in
/--
The premises of `EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad` are met together
from every memory: allocating, from the empty source state and in the world with no object, a
constructor with no object or `size_t` field and one scalar byte, together with
`lean_alloc_ctor` of its block, gives the scalar heap relation, the little-endian `UInt8`
projection at word `0` and offset `0` of the zero byte, the related target `0`, an offset
aligned for `Mint8unsigned`, and the pointer offset `8` of that byte, with room for the chunk
below `2 ^ 64`: the premises of `scalarProjectionDereference` too.
-/
theorem EmbeddedConstructorScalarHeapRelation.scalarProjectionLoad_satisfiable
    (memory : Memory.State) :
    ∃ (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
        (finalMemory : Memory.State) (address : SourceAddress),
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap finalMemory ∧
        CertiLean.Runtime.ScalarProjection .little 0 0 ScalarFieldType.uint8.supported.expr
          (.heap address) source source (.scalar (.uint8 0)) ∧
        ValueRelation allocation.embedding.toBlock (.scalar (.uint8 0)) (.int 0) ∧
        0 % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk .uint8) = 0 ∧
        (8 : Offset).toNat = 8 + 8 * 0 + 0 ∧
        8 + 8 * 0 + 0 + Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk .uint8) ≤ 2 ^ 64 := by
  let info : CtorInfo := { name := .anonymous, cidx := 0, size := 0, usize := 0, ssize := 1 }
  let entry : BlockAllocation := {
    sourceNext := 0
    targetNext := memory.nextBlock
    embedding := {
      toBlock := fun _ => .one
      maps_below := fun below => absurd below (Nat.not_lt_zero _)
      injective_below := fun below => absurd below (Nat.not_lt_zero _) }
    digits := .witness }
  obtain ⟨finalMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition memory info.cidx info.size info.usize
      info.ssize
  refine ⟨entry.extend, (CertiLean.Runtime.State.empty.allocateConstructor info []).1,
    finalMemory, CertiLean.Runtime.State.empty.next, ?_, ?_, .uint8 0, rfl, rfl, by decide⟩
  · refine EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation (allocation := entry)
      (fun _ _ _ _ _ lookup _ => ?_) (fun _ _ lookup => ?_) rfl rfl transition rfl rfl
      (by decide)
    · simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup
    · simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup
  · exact .constructor (CertiLean.Runtime.State.allocateConstructor_lookup _ _ _) rfl rfl rfl
      rfl (by decide) rfl

open Lean.Compiler.LCNF in
/--
The premises of `EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad` are met together
from every memory: allocating, from the empty source state and in the world with no object, a
constructor with one `size_t` field and nothing else, together with `lean_alloc_ctor` of its
block and the `Mint64` store of the zero word at byte `8`, gives the scalar heap relation, the
projection of that field at index `0`, and the pointer offset `8` of that word, with room for it
below `2 ^ 64`: the premises of `usizeProjectionDereference` too.
-/
theorem EmbeddedConstructorScalarHeapRelation.usizeProjectionLoad_satisfiable
    (memory : Memory.State) :
    ∃ (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
        (finalMemory : Memory.State) (address : SourceAddress),
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap finalMemory ∧
        CertiLean.Runtime.USizeProjection 0 (.heap address) source source
          (.scalar (.usize 0)) ∧
        (8 : Offset).toNat = 8 + 8 * 0 ∧ 8 + 8 * 0 + 8 ≤ 2 ^ 64 := by
  let info : CtorInfo := { name := .anonymous, cidx := 0, size := 0, usize := 1, ssize := 0 }
  let entry : BlockAllocation := {
    sourceNext := 0
    targetNext := memory.nextBlock
    embedding := {
      toBlock := fun _ => .one
      maps_below := fun below => absurd below (Nat.not_lt_zero _)
      injective_below := fun below => absurd below (Nat.not_lt_zero _) }
    digits := .witness }
  obtain ⟨headerMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition memory info.cidx info.size info.usize
      info.ssize
  have writable := ConstructorAllocationMemory.scalarSuffixWritable transition .int64 0
    (by decide) (by decide)
  obtain ⟨finalMemory, stored⟩ :=
    headerMemory.store_exists_of_validAccess .int64 memory.nextBlock (Int.ofNat (8 + 8 * 0 + 0))
      (.long 0) writable
  have relation : ConstructorScalarRelation [] [0] [] finalMemory memory.nextBlock := {
    usizeRead := fun index word field => by
      obtain ⟨rfl, rfl⟩ : index = 0 ∧ word = 0 := by
        cases index with
        | zero => exact ⟨rfl, (Option.some.inj field).symm⟩
        | succ index => simp at field
      change finalMemory.load .int64 memory.nextBlock (Int.ofNat (8 + 8 * 0 + 0)) = _
      rw [Memory.State.load_store_same stored]
      rfl
    scalarRead := fun _ _ field => by simp at field }
  refine ⟨entry.extend, (CertiLean.Runtime.State.empty.allocateConstructor info []).1,
    finalMemory, CertiLean.Runtime.State.empty.next, ?_,
    .constructor (CertiLean.Runtime.State.allocateConstructor_lookup _ _ _) rfl
      (Nat.le_refl _) rfl, rfl, by decide⟩
  intro address object objectFields usizeFields scalarBytes lookup payload
  by_cases same : address = 0
  · subst same
    simp only [Option.some.injEq, CertiLean.Runtime.State.allocateConstructor,
      CertiLean.Runtime.State.allocate,
      CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.insert_self] at lookup
    subst lookup
    simp only [CertiLean.Runtime.HeapObject.initialConstructor] at payload
    cases payload
    exact relation
  · simp [CertiLean.Runtime.State.allocateConstructor, CertiLean.Runtime.State.allocate,
      CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.insert_other _ _ _ _ same,
      CertiLean.Runtime.Heap.empty] at lookup

end CertiLean.CompCert.V318.Concrete.Runtime
