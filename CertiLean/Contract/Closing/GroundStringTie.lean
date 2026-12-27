/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ArrayCall
public import CertiLean.Simulation.Concrete.Body.Ground

/-!
# The ties of the array route at the initial source state

The bytes `ToClight.StringObject.bytes` of a ground string static are a string object of memory,
and the source state of the ground statics satisfies the ties of the array route:

* `ToClight.decode_int64_bytesOfNat`: the little-endian bytes `Memory.bytesOfNat` of a static's
  field read the 64-bit fields back;
* `Memory.State.load_of_loadBytes`, `Global.BytesReadback.loadBytes_sub`: a typed load at an
  aligned offset inside a byte readback decodes the bytes there;
* `ToClight.StringObject.stringRep_holds`: a block whose bytes are those of a ground string object
  holds a string object of that string (`stringRep`);
* `ArrayCall.ArrayTie.initialSourceOf`, `StringCall.StringTie.initialSourceOf` and
  `ArrayCall.RouteTie.initialSourceOf`: the source state `GroundStatics.initialSourceOf` of static
  objects none of which is an array satisfies the array tie in every world, and it satisfies the
  string tie in a world whose block at every address below the frontier whose object is a string
  holds a string object of the same bytes; the tie of the array route also needs that none of
  them is a forced thunk (`ThunkCall.ThunkTie.initialSourceOf`);
* `ArrayCall.ArrayTie.initialSource`, `StringCall.StringTie.initialSource` and
  `ArrayCall.RouteTie.initialSource`: the source state `GroundStatics.initialSource` holds no
  array object, so it satisfies the array tie in every world, and it satisfies the string tie in a
  world whose block at every address below the frontier holds a string object of the text there.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The eight little-endian bytes of a value below `2 ^ 64` decode as a 64-bit word to it. -/
theorem decode_int64_bytesOfNat {value : Nat} (fits : value < UInt64.size) :
    Memory.decode .int64 (Memory.injectBytes (Memory.bytesOfNat 8 value)) =
      .long (UInt64.ofNat value) := by
  simp only [Memory.decode, Memory.projectBytes_injectBytes,
    Memory.natOfBytes_bytesOfNat_of_lt 8 value fits]

end CertiLean.EmitC.ToClight

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- A typed load at an offset aligned for its chunk, where a byte range read of the size of the
chunk succeeds, decodes the cells that the range read returns. -/
theorem State.load_of_loadBytes {memory : State} {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Int} {cells : List MemValue}
    (loaded : memory.loadBytes block offset (chunkSize chunk : Int) = some cells)
    (alignedAt : aligned chunk offset = true) :
    memory.load chunk block offset = some (decode chunk cells) := by
  simp only [State.loadBytes] at loaded
  split at loaded
  · rename_i readable
    simp only [Option.some.injEq] at loaded
    subst cells
    simp only [State.load, State.validAccess, Int.ofNat_eq_natCast, readable, alignedAt,
      Bool.and_self, ↓reduceIte, Int.toNat_natCast]
  · contradiction

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318.Concrete.Memory

/-- A block whose bytes from offset 0 are `bytes` reads, as a byte range of `count` cells from
offset `skip`, the `count` bytes of `bytes` after its first `skip`, for `skip + count` at most
the number of bytes. -/
theorem BytesReadback.loadBytes_sub {memory : State} {block : Block} {bytes : List UInt8}
    (readback : BytesReadback memory block bytes) {skip count : Nat}
    (within : skip + count ≤ bytes.length) :
    memory.loadBytes block (skip : Int) (count : Int) =
      some (injectBytes ((bytes.drop skip).take count)) := by
  have sub := State.loadBytes_of_loadBytes_sub (offset := 0) (n := bytes.length) readback within
  rw [Int.zero_add] at sub
  rw [sub]
  simp only [injectBytes, List.map_take, List.map_drop]

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime (stringDataOffset stringHeaderWord)
open CertiLean.Source.Claim (stringRep)

/--
**A ground string static is a string object.** A block whose bytes from offset 0 are the bytes
`StringObject.bytes` of a ground string object (`StringObject.isGround`: `m_cs_sz = 0`,
`m_other = 0`, and a string whose size fits in 64 bits with the header and the terminator) holds a
string object of that string (`stringRep`) at offset 0.
-/
theorem StringObject.stringRep_capacity {memory : Memory.State} {block : Block}
    {object : StringObject} (ground : object.isGround = true)
    (readback : Global.BytesReadback memory block object.bytes) :
    stringRep.holds memory object.data (.pointer block Offset.zero) ∧
      memory.load .int64 block 16 = some (.long (UInt64.ofNat (object.data.utf8ByteSize + 1))) := by
  obtain ⟨referenceCount, compactSize, otherField, tag, size, capacity, length, data⟩ := object
  simp only [StringObject.isGround, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ground
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, bound⟩ := ground
  have fits : stringDataOffset + (data.utf8ByteSize + 1) < UInt64.size := by
    unfold stringDataOffset
    exact bound
  dsimp only
  have dataLength : data.toUTF8.data.toList.length = data.utf8ByteSize := rfl
  have total : (StringObject.bytes
      { referenceCount := 0, compactSize := 0, other := 0, tag := LeanHeader.constants.stringTag,
        size := data.utf8ByteSize + 1, capacity := data.utf8ByteSize + 1, length := data.length,
        data }).length = stringDataOffset + (data.utf8ByteSize + 1) := by
    simp only [StringObject.bytes, List.length_append, Memory.bytesOfNat_length, dataLength,
      List.length_singleton, stringDataOffset]
    omega
  have sizeFits : data.utf8ByteSize + 1 < UInt64.size := by
    unfold stringDataOffset at fits
    omega
  have lengthFits : data.length < UInt64.size :=
    Nat.lt_of_le_of_lt (CertiLean.Runtime.String.length_le_utf8ByteSize data) (by omega)
  have field := fun (skip : Nat) (alignedAt : Memory.aligned .int64 (skip : Int) = true)
      (within : skip + 8 ≤ stringDataOffset + (data.utf8ByteSize + 1)) =>
    Memory.State.load_of_loadBytes (chunk := .int64)
      (readback.loadBytes_sub (skip := skip) (count := 8) (total ▸ within)) alignedAt
  have cap : memory.load .int64 block 16 = some (.long (UInt64.ofNat (data.utf8ByteSize + 1))) :=
    (field 16 rfl (by unfold stringDataOffset; omega)).trans
      (congrArg some (decode_int64_bytesOfNat sizeFits))
  refine ⟨⟨block, rfl, fits, ?_, ?_, ⟨_, cap, ?_⟩, ?_, ?_, ?_⟩, cap⟩
  · have header : ((StringObject.bytes
        { referenceCount := 0, compactSize := 0, other := 0, tag := LeanHeader.constants.stringTag,
          size := data.utf8ByteSize + 1, capacity := data.utf8ByteSize + 1, length := data.length,
          data }).drop 4).take 4 = Memory.bytesOfNat 4 0xf9000000 := by
      simp only [StringObject.bytes, List.append_assoc]
      rfl
    refine (Memory.State.load_of_loadBytes (chunk := .int32)
      (readback.loadBytes_sub (skip := 4) (count := 4)
        (total ▸ by unfold stringDataOffset; omega)) rfl).trans ?_
    rw [header, Runtime.stringHeaderWord_eq]
    simp only [Memory.decode, Memory.projectBytes_injectBytes,
      Memory.natOfBytes_bytesOfNat_of_lt 4 0xf9000000 (by decide)] <;> rfl
  · refine (field 8 rfl (by unfold stringDataOffset; omega)).trans ?_
    exact congrArg some (decode_int64_bytesOfNat sizeFits)
  · rw [UInt64.toNat_ofNat_of_lt' sizeFits]
    exact Nat.le_refl _
  · refine (field 24 rfl (by unfold stringDataOffset; omega)).trans ?_
    exact congrArg some (decode_int64_bytesOfNat lengthFits)
  · rw [readback.loadBytes_sub (skip := stringDataOffset) (count := data.utf8ByteSize)
      (total ▸ by omega)]
    have rest : (StringObject.bytes
        { referenceCount := 0, compactSize := 0, other := 0,
          tag := LeanHeader.constants.stringTag, size := data.utf8ByteSize + 1,
          capacity := data.utf8ByteSize + 1, length := data.length, data }).drop
          stringDataOffset = data.toUTF8.data.toList ++ [0] := rfl
    rw [rest, List.take_left' dataLength]
  · have terminator := Memory.State.load_of_loadBytes (chunk := .int8Unsigned)
      (readback.loadBytes_sub (skip := stringDataOffset + data.utf8ByteSize) (count := 1)
        (total ▸ by omega)) (by simp [Memory.aligned, Memory.chunkAlignment])
    rw [terminator]
    have last : (StringObject.bytes
        { referenceCount := 0, compactSize := 0, other := 0,
          tag := LeanHeader.constants.stringTag, size := data.utf8ByteSize + 1,
          capacity := data.utf8ByteSize + 1, length := data.length, data }).drop
          (stringDataOffset + data.utf8ByteSize) = [0] := by
      unfold StringObject.bytes
      apply List.drop_left'
      simp only [List.length_append, Memory.bytesOfNat_length, dataLength, stringDataOffset] <;>
        omega
    rw [last]
    exact congrArg some (Memory.decode_byte 0)

/--
**A ground string static is a string object.** A block whose bytes from offset 0 are the bytes
`StringObject.bytes` of a ground string object (`StringObject.isGround`: `m_cs_sz = 0`,
`m_other = 0`, and a string whose size fits in 64 bits with the header and the terminator) holds a
string object of that string (`stringRep`) at offset 0.
-/
theorem StringObject.stringRep_holds {memory : Memory.State} {block : Block}
    {object : StringObject} (ground : object.isGround = true)
    (readback : Global.BytesReadback memory block object.bytes) :
    stringRep.holds memory object.data (.pointer block Offset.zero) :=
  (StringObject.stringRep_capacity ground readback).1

end CertiLean.EmitC.ToClight

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- **The array tie at a source state of static objects.** The source state
`GroundStatics.initialSourceOf sourceNext objects` satisfies the array tie in every world and
memory when no object `objects address` below `sourceNext` has an array payload. -/
theorem ArrayTie.initialSourceOf {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (notArray : ∀ address, address < sourceNext → ∀ size capacity elements,
      (objects address).payload ≠ .array size capacity elements) :
    ArrayTie allocation (GroundStatics.initialSourceOf sourceNext objects) memory := by
  intro address object size capacity elements found payload
  by_cases below : address < sourceNext
  · rw [GroundStatics.initialSourceOf_heap below] at found
    cases found
    exact absurd payload (notArray address below size capacity elements)
  · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at found

/-- **The array tie at the initial source state.** The source state `GroundStatics.initialSource`
holds only string objects, so it satisfies the array tie in every world and memory. -/
theorem ArrayTie.initialSource {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {text : SourceAddress → String} :
    ArrayTie allocation (GroundStatics.initialSource sourceNext text) memory :=
  ArrayTie.initialSourceOf fun _ _ _ _ _ payload => by cases payload

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.Tactic.Certify.StringCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim (stringRep)

/-- **The string tie at a source state of static objects.** The source state
`GroundStatics.initialSourceOf sourceNext objects` satisfies the string tie in a world whose block
at every source address below `sourceNext` whose object `objects address` has a string payload with
the bytes `bytes` holds a string object (`stringRep`) of a string whose UTF-8 bytes and terminator
are `bytes`. -/
theorem StringTie.initialSourceOf {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (strings : ∀ address, address < sourceNext → ∀ size capacity length bytes,
      (objects address).payload = .string size capacity length bytes →
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        stringRep.holds memory text (.pointer (allocation.embedding address) Offset.zero)) :
    StringTie allocation (GroundStatics.initialSourceOf sourceNext objects) memory := by
  intro address object size capacity length bytes found payload
  by_cases below : address < sourceNext
  · rw [GroundStatics.initialSourceOf_heap below] at found
    cases found
    exact strings address below size capacity length bytes payload
  · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at found

/-- **The string tie at the initial source state.** The source state
`GroundStatics.initialSource sourceNext text` satisfies the string tie in a world whose block at
every source address below `sourceNext` holds a string object of the text at that address. -/
theorem StringTie.initialSource {allocation : BlockAllocation} {memory : Memory.State}
    {sourceNext : SourceAddress} {text : SourceAddress → String}
    (strings : ∀ address, address < sourceNext →
      stringRep.holds memory (text address) (.pointer (allocation.embedding address) Offset.zero)) :
    StringTie allocation (GroundStatics.initialSource sourceNext text) memory :=
  StringTie.initialSourceOf fun address below _ _ _ _ payload => by
    cases payload
    exact ⟨text address, rfl, strings address below⟩

end CertiLean.Tactic.Certify.StringCall

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim (stringRep)

/-- **The tie of the array route at the initial source state.** The source state
`GroundStatics.initialSource sourceNext text` satisfies the tie of the array route
(`RouteTie`, whether or not a String extern is defined) in a world whose block at every source
address below `sourceNext` holds a string object of the text at that address. -/
theorem RouteTie.initialSource {strings : Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {sourceNext : SourceAddress} {text : SourceAddress → String}
    (objects : ∀ address, address < sourceNext →
      stringRep.holds memory (text address) (.pointer (allocation.embedding address) Offset.zero)) :
    RouteTie strings allocation (GroundStatics.initialSource sourceNext text) memory :=
  ⟨ArrayTie.initialSource, fun _ =>
    ⟨StringCall.StringTie.initialSource objects, ThunkCall.ThunkTie.initialSource⟩⟩

/-- **The tie of the array route at a source state of static objects.** The source state
`GroundStatics.initialSourceOf sourceNext objects` satisfies the tie of the array route
(`RouteTie`, whether or not a String extern is defined) when no object below `sourceNext` has an
array payload or is a forced thunk and, in the world `allocation`, the block of every address below
`sourceNext` whose object has a string payload with the bytes `bytes` holds a string object
(`stringRep`) of a string whose UTF-8 bytes and terminator are `bytes`. -/
theorem RouteTie.initialSourceOf {strings : Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {sourceNext : SourceAddress}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (notArray : ∀ address, address < sourceNext → ∀ size capacity elements,
      (objects address).payload ≠ .array size capacity elements)
    (stringObjects : ∀ address, address < sourceNext → ∀ size capacity length bytes,
      (objects address).payload = .string size capacity length bytes →
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        stringRep.holds memory text (.pointer (allocation.embedding address) Offset.zero))
    (notThunk : ∀ address, address < sourceNext → ∀ value closure,
      (objects address).payload ≠ .thunk (some value) closure) :
    RouteTie strings allocation (GroundStatics.initialSourceOf sourceNext objects) memory :=
  ⟨ArrayTie.initialSourceOf notArray, fun _ =>
    ⟨StringCall.StringTie.initialSourceOf stringObjects,
      ThunkCall.ThunkTie.initialSourceOf notThunk⟩⟩

end CertiLean.Tactic.Certify.ArrayCall
