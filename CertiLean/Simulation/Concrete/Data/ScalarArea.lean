/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad
public import CertiLean.Runtime.Concrete.CtorData
public import CertiLean.Simulation.Concrete.Data.ScalarStore

/-!
# The `size_t` and scalar area of a constructor block

`lean_alloc_ctor` leaves the `size_t` and scalar area of a fresh constructor
undefined, except that it zeroes the last 8-byte word of a block whose size is
not a multiple of 8 (lean.h 4.37, `lean_alloc_ctor_memory` under
`LEAN_MIMALLOC`, which the 4.37 `config.h` defines; `Data/ScalarAlloc.lean`
uses this); the setter calls the emitter places after the allocation fill it.
This module relates that area and says how the setters fill it:

* `ConstructorScalarRelation` is the `size_t` and scalar readback
  (`usizeRead`, `scalarRead`) carried next to `EmbeddedConstructorBlockRelation`
  (whose fields stay as they are); `ConstructorScalarRelation.toDataRelation`
  combines both into `EmbeddedConstructorDataRelation`.
* `BytesRead` and `WordsRead` record which bytes and `size_t` slots of a block
  are known; `overwriteBytes`, `eraseWords` and `setWord` are their updates for
  one store.
* `ScalarInitRun` is a sequence of `lean_ctor_set_<type>` and
  `lean_ctor_set_usize` assignments (in any order, each past the object fields),
  as `ScalarSetRuntimeLayer.Call` performs them. `ScalarInitRun.read` gives the
  bytes and words it leaves, `ScalarInitRun.blockRelation` shows it keeps the
  represented block, and `ScalarInitRun.scalarRelation` turns a run that covers
  every `size_t` field and scalar byte into `ConstructorScalarRelation`;
  `ScalarInitRun.dataRelation` combines both into
  `EmbeddedConstructorDataRelation`.
* `ConstructorScalarRelation.scalarAssignment` and `.usizeAssignment` update
  the relation for one later `sset` or `uset` store: the scalar store writes
  its encoding into the scalar bytes (`writeBytes`), the `size_t` store sets
  its field.
* `writeBytes_eq_replaceRange` and `withScalarBytes_payload` identify
  `writeBytes` with the source `ScalarSet` update
  (`HeapObject.withScalarBytes`, `replaceRange`) inside the scalar area.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence

/--
The target block `block` holds the `size_t` fields `usizeFields` and the scalar
bytes `scalarBytes` of a constructor with `objectFields` object fields:

* `usizeRead`: `size_t` field `i` is the 8-byte word at
  `8 + 8 * (objectFields.length + i)`;
* `scalarRead`: scalar byte `i` is the unsigned byte at
  `8 + 8 * (objectFields.length + usizeFields.length) + i`.
-/
structure ConstructorScalarRelation
    (objectFields : List SourceValue)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (memory : Memory.State)
    (block : Block) : Prop where
  usizeRead :
    ∀ (index : Nat) (word : UInt64),
      usizeFields[index]? = some word →
        memory.load .int64 block
            (Int.ofNat (8 + 8 * (objectFields.length + index))) =
          some (.long word)
  scalarRead :
    ∀ (index : Nat) (byte : UInt8),
      scalarBytes[index]? = some byte →
        memory.load .int8Unsigned block
            (Int.ofNat
              (8 + 8 * (objectFields.length + usizeFields.length) + index)) =
          some (.int byte.toUInt32)

/--
A represented constructor block whose `m_other` fits in a byte and whose
`size_t` and scalar area is related satisfies
`EmbeddedConstructorDataRelation`.
-/
theorem ConstructorScalarRelation.toDataRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory : Memory.State}
    {block : Block}
    (scalar :
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory
        block)
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (otherFits : header.other < 256) :
    EmbeddedConstructorDataRelation header objectFields usizeFields
      scalarBytes memory block where
  rcRead := relation.headerRead.rcRead
  otherRead := relation.headerRead.otherRead otherFits
  usizeRead := scalar.usizeRead
  scalarRead := scalar.scalarRead

/--
The bytes `written` names are the unsigned bytes of `block` at those
positions.
-/
def BytesRead (memory : Memory.State) (block : Block)
    (written : Nat → Option UInt8) : Prop :=
  ∀ (position : Nat) (byte : UInt8),
    written position = some byte →
      memory.load .int8Unsigned block (Int.ofNat position) =
        some (.int byte.toUInt32)

/--
The words `words` names are the 64-bit words of `block` at the `size_t` slots:
slot `index` is at byte `8 + 8 * index`.
-/
def WordsRead (memory : Memory.State) (block : Block)
    (words : Nat → Option UInt64) : Prop :=
  ∀ (index : Nat) (word : UInt64),
    words index = some word →
      memory.load .int64 block (Int.ofNat (8 + 8 * index)) =
        some (.long word)

/-- `written` after the bytes `bytes` are stored at `start`. -/
def overwriteBytes (written : Nat → Option UInt8) (start : Nat)
    (bytes : List UInt8) : Nat → Option UInt8 :=
  fun position =>
    if start ≤ position ∧ position < start + bytes.length then
      bytes[position - start]?
    else
      written position

/-- `words` without the slots that overlap the bytes `[start, start + size)`. -/
def eraseWords (words : Nat → Option UInt64) (start size : Nat) :
    Nat → Option UInt64 :=
  fun index =>
    if start < 16 + 8 * index ∧ 8 + 8 * index < start + size then
      none
    else
      words index

/-- `words` with slot `index` set to `word`. -/
def setWord (words : Nat → Option UInt64) (index : Nat) (word : UInt64) :
    Nat → Option UInt64 :=
  fun slot => if slot = index then some word else words slot

/-- Nothing is known about a block. -/
theorem BytesRead.none (memory : Memory.State) (block : Block) :
    BytesRead memory block fun _ => none := by
  intro position byte entry
  cases entry

/-- No slot is known in a block. -/
theorem WordsRead.none (memory : Memory.State) (block : Block) :
    WordsRead memory block fun _ => none := by
  intro index word entry
  cases entry

/-- A store whose encoding is the concrete bytes `bytes` overwrites them. -/
theorem BytesRead.store
    {memory stored : Memory.State}
    {block : Block}
    {written : Nat → Option UInt8}
    {chunk : Clight.MemoryChunk}
    {start : Nat}
    {value : Value}
    {bytes : List UInt8}
    (read : BytesRead memory block written)
    (storedEquation :
      memory.store chunk block (Int.ofNat start) value = some stored)
    (encoded : Memory.encode chunk value = Memory.injectBytes bytes) :
    BytesRead stored block (overwriteBytes written start bytes) := by
  have size : Memory.chunkSize chunk = bytes.length := by
    rw [← Memory.encode_length chunk value, encoded]
    simp [Memory.injectBytes]
  intro position byte entry
  unfold overwriteBytes at entry
  split at entry
  · rename_i inside
    obtain ⟨indexFits, byteEquation⟩ := List.getElem?_eq_some_iff.mp entry
    have shifted :
        Int.ofNat position = Int.ofNat start + ((position - start : Nat) : Int) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [shifted, Memory.State.load_int8Unsigned_store storedEquation encoded
      (position - start) indexFits, byteEquation]
  · rename_i outside
    have byteSize : Memory.chunkSize .int8Unsigned = 1 := rfl
    rw [Memory.State.load_store_other_same_block storedEquation
      (by
        rw [size, byteSize]
        simp only [Int.ofNat_eq_natCast]
        omega)]
    exact read position byte entry

/-- A store over `[start, start + chunkSize chunk)` forgets the slots it overlaps. -/
theorem WordsRead.store
    {memory stored : Memory.State}
    {block : Block}
    {words : Nat → Option UInt64}
    {chunk : Clight.MemoryChunk}
    {start : Nat}
    {value : Value}
    (read : WordsRead memory block words)
    (storedEquation :
      memory.store chunk block (Int.ofNat start) value = some stored) :
    WordsRead stored block (eraseWords words start (Memory.chunkSize chunk)) := by
  intro index word entry
  unfold eraseWords at entry
  split at entry
  · cases entry
  · rename_i outside
    have wordSize : Memory.chunkSize .int64 = 8 := rfl
    rw [Memory.State.load_store_other_same_block storedEquation
      (by
        rw [wordSize]
        simp only [Int.ofNat_eq_natCast]
        omega)]
    exact read index word entry

/-- The 64-bit store of `word` at slot `index` sets that slot. -/
theorem WordsRead.storeWord
    {memory stored : Memory.State}
    {block : Block}
    {words : Nat → Option UInt64}
    {index : Nat}
    {word : UInt64}
    (read : WordsRead memory block words)
    (storedEquation :
      memory.store .int64 block (Int.ofNat (8 + 8 * index)) (.long word) =
        some stored) :
    WordsRead stored block (setWord words index word) := by
  intro slot slotWord entry
  unfold setWord at entry
  split at entry
  · rename_i sameSlot
    subst sameSlot
    cases entry
    rw [Memory.State.load_store_same storedEquation]
    rw [Memory.decode_encode_of_canonical
      (type := RuntimeHeaderClight.uint64Type) (value := .long word) rfl
      trivial]
  · rename_i otherSlot
    have wordSize : Memory.chunkSize .int64 = 8 := rfl
    rw [Memory.State.load_store_other_same_block storedEquation
      (by
        rw [wordSize]
        simp only [Int.ofNat_eq_natCast]
        omega)]
    exact read slot slotWord entry

/--
A run of constructor setter assignments into `block`, each past the
`objectCount` object fields, from `memory` with known slots `words` and bytes
`bytes` to `final` with `finalWords` and `finalBytes`:

* `scalar`: `lean_ctor_set_<type>(o, offset, v)` assigns `v` at byte
  `8 + offset`; its encoding is the concrete bytes `valueBytes`;
* `usize`: `lean_ctor_set_usize(o, index, w)` assigns the word `w` at slot
  `index`.

The assignments are those of `ScalarSetRuntimeLayer.Call.scalar` and
`ScalarSetRuntimeLayer.Call.usize`.
-/
inductive ScalarInitRun
    (composites : CompositeEnvironment)
    (block : Block)
    (objectCount : Nat) :
    (Nat → Option UInt64) → (Nat → Option UInt8) → Memory.State →
      (Nat → Option UInt64) → (Nat → Option UInt8) → Memory.State → Prop
  | done
      {words : Nat → Option UInt64}
      {bytes : Nat → Option UInt8}
      {memory : Memory.State} :
      ScalarInitRun composites block objectCount words bytes memory words bytes
        memory
  | scalar
      {words finalWords : Nat → Option UInt64}
      {bytes finalBytes : Nat → Option UInt8}
      {memory assigned final : Memory.State}
      (type : ScalarFieldType)
      {offset : Nat}
      {value : Value}
      {valueBytes : List UInt8}
      (offsetFit : offset < UInt32.size)
      (beyond : 8 * objectCount ≤ offset)
      (encoded :
        Memory.encode (ScalarSetRuntimeLayer.valueChunk type) value =
          Memory.injectBytes valueBytes)
      (assignment :
        Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory
          block (ScalarSetRuntimeLayer.scalarOffset offset) .full value
          assigned)
      (rest :
        ScalarInitRun composites block objectCount
          (eraseWords words (8 + offset) valueBytes.length)
          (overwriteBytes bytes (8 + offset) valueBytes) assigned finalWords
          finalBytes final) :
      ScalarInitRun composites block objectCount words bytes memory finalWords
        finalBytes final
  | usize
      {words finalWords : Nat → Option UInt64}
      {bytes finalBytes : Nat → Option UInt8}
      {memory assigned final : Memory.State}
      {index : Nat}
      {word : UInt64}
      (indexFit : index < UInt32.size)
      (beyond : objectCount ≤ index)
      (assignment :
        Memory.assign composites
          (InitializationHeaderClight.sizeType LP64ClightContext.context)
          memory block (Layout.constructorObjectFieldOffset index) .full
          (.long word) assigned)
      (rest :
        ScalarInitRun composites block objectCount (setWord words index word)
          (overwriteBytes bytes (8 + 8 * index)
            (Memory.bytesOfNat 8 word.toNat))
          assigned finalWords finalBytes final) :
      ScalarInitRun composites block objectCount words bytes memory finalWords
        finalBytes final

namespace ScalarInitRun

/-- A run leaves the slots `finalWords` and the bytes `finalBytes` it names. -/
theorem read
    {composites : CompositeEnvironment}
    {block : Block}
    {objectCount : Nat}
    {words finalWords : Nat → Option UInt64}
    {bytes finalBytes : Nat → Option UInt8}
    {memory final : Memory.State}
    (run :
      ScalarInitRun composites block objectCount words bytes memory finalWords
        finalBytes final)
    (wordsRead : WordsRead memory block words)
    (bytesRead : BytesRead memory block bytes) :
    WordsRead final block finalWords ∧ BytesRead final block finalBytes := by
  induction run with
  | done => exact ⟨wordsRead, bytesRead⟩
  | scalar type offsetFit beyond encoded assignment rest inductionHypothesis =>
      have stored :=
        ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment
      have size :=
        (Memory.encode_length _ _).symm.trans (congrArg List.length encoded)
      simp only [Memory.injectBytes, List.length_map] at size
      have erased := wordsRead.store stored
      rw [size] at erased
      exact inductionHypothesis erased (bytesRead.store stored encoded)
  | usize indexFit beyond assignment rest inductionHypothesis =>
      have stored :=
        ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment
      exact inductionHypothesis (wordsRead.storeWord stored)
        (bytesRead.store stored rfl)

/-- A run keeps the represented constructor block. -/
theorem blockRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {block : Block}
    {words finalWords : Nat → Option UInt64}
    {bytes finalBytes : Nat → Option UInt8}
    {memory final : Memory.State}
    (run :
      ScalarInitRun composites block objectFields.length words bytes memory
        finalWords finalBytes final)
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes final block := by
  induction run with
  | done => exact relation
  | scalar type offsetFit beyond encoded assignment rest inductionHypothesis =>
      exact inductionHypothesis
        (relation.scalarAssignment offsetFit beyond assignment)
  | usize indexFit beyond assignment rest inductionHypothesis =>
      exact inductionHypothesis
        (relation.usizeAssignment indexFit beyond assignment)

/--
A run from an unknown area that leaves every `size_t` field and scalar byte of
the constructor relates the area.
-/
theorem scalarRelation
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {block : Block}
    {objectCount : Nat}
    {finalWords : Nat → Option UInt64}
    {finalBytes : Nat → Option UInt8}
    {memory final : Memory.State}
    (run :
      ScalarInitRun composites block objectCount (fun _ => none)
        (fun _ => none) memory finalWords finalBytes final)
    (wordsCover :
      ∀ (index : Nat) (word : UInt64),
        usizeFields[index]? = some word →
          finalWords (objectFields.length + index) = some word)
    (bytesCover :
      ∀ (index : Nat) (byte : UInt8),
        scalarBytes[index]? = some byte →
          finalBytes
              (8 + 8 * (objectFields.length + usizeFields.length) + index) =
            some byte) :
    ConstructorScalarRelation objectFields usizeFields scalarBytes final
      block := by
  obtain ⟨wordsRead, bytesRead⟩ :=
    run.read (WordsRead.none memory block) (BytesRead.none memory block)
  exact
    { usizeRead := fun index word field =>
        wordsRead _ _ (wordsCover index word field)
      scalarRead := fun index byte field =>
        bytesRead _ _ (bytesCover index byte field) }

/--
A run from an unknown area, started on a represented constructor block whose
`m_other` fits in a byte, that leaves every `size_t` field and scalar byte of
the constructor gives `EmbeddedConstructorDataRelation` for the final memory.
-/
theorem dataRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {block : Block}
    {finalWords : Nat → Option UInt64}
    {finalBytes : Nat → Option UInt8}
    {memory final : Memory.State}
    (run :
      ScalarInitRun composites block objectFields.length (fun _ => none)
        (fun _ => none) memory finalWords finalBytes final)
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (otherFits : header.other < 256)
    (wordsCover :
      ∀ (index : Nat) (word : UInt64),
        usizeFields[index]? = some word →
          finalWords (objectFields.length + index) = some word)
    (bytesCover :
      ∀ (index : Nat) (byte : UInt8),
        scalarBytes[index]? = some byte →
          finalBytes
              (8 + 8 * (objectFields.length + usizeFields.length) + index) =
            some byte) :
    EmbeddedConstructorDataRelation header objectFields usizeFields
      scalarBytes final block :=
  (run.scalarRelation wordsCover bytesCover).toDataRelation
    (run.blockRelation relation) otherFits

end ScalarInitRun

/--
`bytes` with the bytes `[start, start + valueBytes.length)` replaced by
`valueBytes`; positions past the end of `bytes` are dropped.
-/
def writeBytes (bytes : List UInt8) (start : Nat) (valueBytes : List UInt8) :
    List UInt8 :=
  bytes.mapIdx fun index byte =>
    if start ≤ index ∧ index < start + valueBytes.length then
      valueBytes[index - start]?.getD byte
    else
      byte

/--
`lean_ctor_set_<type>(o, 8 * (n + u) + start, v)`, the store `sset` emits for
scalar offset `start`, keeps the `size_t` fields and writes the encoding of
`v` into the scalar bytes at `start`.
-/
theorem ConstructorScalarRelation.scalarAssignment
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes valueBytes : List UInt8}
    {composites : CompositeEnvironment}
    {type : ScalarFieldType}
    {memory assigned : Memory.State}
    {block : Block}
    {start : Nat}
    {value : Value}
    (relation :
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory
        block)
    (offsetFit :
      8 * (objectFields.length + usizeFields.length) + start < UInt32.size)
    (encoded :
      Memory.encode (ScalarSetRuntimeLayer.valueChunk type) value =
        Memory.injectBytes valueBytes)
    (assignment :
      Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory
        block
        (ScalarSetRuntimeLayer.scalarOffset
          (8 * (objectFields.length + usizeFields.length) + start))
        .full value assigned) :
    ConstructorScalarRelation objectFields usizeFields
      (writeBytes scalarBytes start valueBytes) assigned block := by
  have stored := ScalarSetRuntimeLayer.scalarAssignment_store offsetFit assignment
  have size : Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk type) =
      valueBytes.length := by
    rw [← Memory.encode_length _ value, encoded]
    simp [Memory.injectBytes]
  obtain ⟨base, baseEquation⟩ :
      ∃ base, base = 8 + 8 * (objectFields.length + usizeFields.length) :=
    ⟨_, rfl⟩
  have bytesRead :
      BytesRead memory block fun position =>
        if base ≤ position then scalarBytes[position - base]? else none := by
    intro position byte entry
    dsimp only at entry
    split at entry
    · rename_i above
      have reading := relation.scalarRead (position - base) byte entry
      rw [← baseEquation] at reading
      have shifted : base + (position - base) = position := by omega
      rw [shifted] at reading
      exact reading
    · cases entry
  have wordsRead :
      WordsRead memory block fun index =>
        if objectFields.length ≤ index then
          usizeFields[index - objectFields.length]?
        else none := by
    intro index word entry
    dsimp only at entry
    split at entry
    · rename_i above
      have reading := relation.usizeRead (index - objectFields.length) word entry
      have shifted :
          objectFields.length + (index - objectFields.length) = index := by
        omega
      rw [shifted] at reading
      exact reading
    · cases entry
  have positionEquation :
      8 + (8 * (objectFields.length + usizeFields.length) + start) =
        base + start := by
    omega
  rw [positionEquation] at stored
  have bytesAfter := bytesRead.store stored encoded
  have wordsAfter := wordsRead.store stored
  rw [size] at wordsAfter
  exact
    { usizeRead := fun index word field => by
        have inside := (List.getElem?_eq_some_iff.mp field).1
        apply wordsAfter
        simp only [eraseWords]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simpa using field
      scalarRead := fun index byte field => by
        apply bytesAfter
        simp only [writeBytes, List.getElem?_mapIdx] at field
        simp only [overwriteBytes]
        cases entry : scalarBytes[index]? with
        | none => simp [entry] at field
        | some old =>
            simp only [entry, Option.map_some, Option.some.injEq] at field
            split at field
            · rename_i inside
              rw [ite_eq_left (by omega)]
              have valueIndex : index - start < valueBytes.length := by omega
              have shiftedIndex :
                  8 + 8 * (objectFields.length + usizeFields.length) + index -
                    (base + start) = index - start := by
                omega
              rw [shiftedIndex, List.getElem?_eq_getElem valueIndex]
              rw [List.getElem?_eq_getElem valueIndex] at field
              simp only [Option.getD_some] at field
              rw [field]
            · rename_i outside
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
              have shiftedIndex :
                  8 + 8 * (objectFields.length + usizeFields.length) + index -
                    base = index := by omega
              rw [shiftedIndex, entry, field] }

/--
`lean_ctor_set_usize(o, n + index, w)`, the store `uset` emits for `size_t`
field `index`, sets that field and keeps the scalar bytes.
-/
theorem ConstructorScalarRelation.usizeAssignment
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {word : UInt64}
    (relation :
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory
        block)
    (inside : index < usizeFields.length)
    (indexFit : objectFields.length + index < UInt32.size)
    (assignment :
      Memory.assign composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block
        (Layout.constructorObjectFieldOffset (objectFields.length + index))
        .full (.long word) assigned) :
    ConstructorScalarRelation objectFields (usizeFields.set index word)
      scalarBytes assigned block := by
  have stored :=
    ScalarSetRuntimeLayer.usizeAssignment_store indexFit assignment
  obtain ⟨base, baseEquation⟩ :
      ∃ base, base = 8 + 8 * (objectFields.length + usizeFields.length) :=
    ⟨_, rfl⟩
  have bytesRead :
      BytesRead memory block fun position =>
        if base ≤ position then scalarBytes[position - base]? else none := by
    intro position byte entry
    dsimp only at entry
    split at entry
    · rename_i above
      have reading := relation.scalarRead (position - base) byte entry
      rw [← baseEquation] at reading
      have shifted : base + (position - base) = position := by omega
      rw [shifted] at reading
      exact reading
    · cases entry
  have wordsRead :
      WordsRead memory block fun slot =>
        if objectFields.length ≤ slot then
          usizeFields[slot - objectFields.length]?
        else none := by
    intro slot slotWord entry
    dsimp only at entry
    split at entry
    · rename_i above
      have reading :=
        relation.usizeRead (slot - objectFields.length) slotWord entry
      have shifted :
          objectFields.length + (slot - objectFields.length) = slot := by
        omega
      rw [shifted] at reading
      exact reading
    · cases entry
  have bytesAfter := bytesRead.store stored rfl
  have wordsAfter := wordsRead.storeWord stored
  have wordBytes : (Memory.bytesOfNat 8 word.toNat).length = 8 :=
    Memory.bytesOfNat_length 8 word.toNat
  exact
    { usizeRead := fun slot slotWord field => by
        apply wordsAfter
        simp only [setWord]
        by_cases sameSlot : slot = index
        · subst sameSlot
          rw [ite_eq_left rfl]
          rw [List.getElem?_set_self inside] at field
          exact field
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [List.getElem?_set_ne (Ne.symm sameSlot)] at field
          have shiftedSlot :
              objectFields.length + slot - objectFields.length = slot := by
            omega
          rw [shiftedSlot]
          exact field
      scalarRead := fun position byte field => by
        rw [List.length_set]
        apply bytesAfter
        simp only [overwriteBytes]
        rw [wordBytes, ite_eq_right (by omega), ite_eq_left (by omega)]
        have shiftedPosition :
            8 + 8 * (objectFields.length + usizeFields.length) + position -
              base = position := by
          omega
        rw [shiftedPosition]
        exact field }

/--
Inside the scalar area, `writeBytes` is the `replaceRange` that the source
`ScalarSet` applies to the constructor's scalar bytes.
-/
theorem writeBytes_eq_replaceRange (bytes valueBytes : List UInt8) (start : Nat)
    (bound : start + valueBytes.length ≤ bytes.length) :
    writeBytes bytes start valueBytes =
      CertiLean.Runtime.replaceRange bytes start valueBytes := by
  apply List.ext_getElem
  · simp [writeBytes, CertiLean.Runtime.replaceRange]
    omega
  · intro index _ _
    simp only [writeBytes, List.getElem_mapIdx, CertiLean.Runtime.replaceRange,
      List.getElem_append, List.length_append, List.length_take, List.getElem_take,
      List.getElem_drop]
    have minimum : min start bytes.length = start := by omega
    simp only [minimum]
    by_cases high : index < start + valueBytes.length
    · by_cases low : index < start
      · simp [high, low, show ¬ start ≤ index by omega]
      · have inside : index - start < valueBytes.length := by omega
        simp [high, low, show start ≤ index by omega, List.getElem?_eq_getElem inside]
    · simp only [high, and_false, ite_false, dite_false]
      congr 1
      omega

/--
The source `ScalarSet` on a constructor object: the object's scalar bytes
become `writeBytes scalarBytes offset bytes`.
-/
theorem withScalarBytes_payload (object : CertiLean.Runtime.HeapObject)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (bound : offset + bytes.length ≤ scalarBytes.length) :
    (object.withScalarBytes offset bytes).payload =
      .constructor objectFields usizeFields (writeBytes scalarBytes offset bytes) := by
  rw [writeBytes_eq_replaceRange _ _ _ bound]
  simp [CertiLean.Runtime.HeapObject.withScalarBytes, payload]

end CertiLean.CompCert.V318.Concrete.Runtime
