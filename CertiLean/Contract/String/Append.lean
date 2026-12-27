/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRangeJoin
public import CertiLean.Contract.String.Copy
public import CertiLean.Simulation.Claim.StringData
public import CertiLean.Simulation.Contract

/-!
# The contract of `lean_string_append`

`String.append` is the extern `lean_string_append(lean_obj_arg s1, b_lean_obj_arg s2)`
(lean.h:1522), compiled C++ of the runtime outside `lean.h`. When `s1` is exclusive (`m_rc = 1`)
and its capacity holds the bytes of both strings and the NUL, it writes in place: it copies the
`lean_string_size(s2) - 1` bytes of `s2` after the bytes of `s1`, writes the new `m_size` and
`m_length` and the NUL after the bytes, and returns `s1`. This module states that branch as a
contract, in the style of `Contract.Entry`, over the LP64 layout of `lean_string_object`
(`Source.Claim.stringRep`: the header word at 4, `m_size` at 8, `m_capacity` at 16, `m_length`
at 24, the bytes from 32):

* `stringAppendMemory`: the model of the final memory: the copy of the bytes of the source block
  to `32 + size` of the target block, the NUL after them, the size word and the length word.
* `StringAppendInPlace`: the rule, on two string objects in different blocks, the first exclusive
  with room for both.
* `StringAppend`: the in-place rule or a copy followed by that write.
* `stringAppendEntry`: the registry entry of
  `lean_object * lean_string_append(lean_object *, lean_object *)` with the counted rule `StringAppend`.
* `stringAppendMemory_exists`, `stringAppendInPlace_admits`: NON-VACUITY: on every exclusive
  string object with room and writable cells and every string object of another block, the
  model returns a memory and the rule admits the call.
* `stringAppendMemory_stores`: the read of the source bytes, their copy and the three stores
  that every final memory of the model is made of.
* `StringAppendInPlace.result_rep`: the meaning of every call the rule admits: the result is
  `s1`, which in the final memory is a string object of `left ++ right` (`stringRep`) with the
  count word 1, and every other block, the block of `s2` among them, is unchanged
  (`Memory.State.AgreesAt`).
* The contract row of `stringAppendEntry` for `String.append` (`@[contract_row]`).

The rule is an external assumption: nothing here proves that the machine code refines it. Its
meaning (`StringAppendInPlace.result_rep`) and its non-vacuity are proved from the memory model,
for every pair of strings, every pair of blocks and every memory that meet their premises (not one
example).

## Scope

`StringAppend` includes shared inputs and growth. `StringAppendInPlace` names the original
branch with a strict header on the borrowed suffix.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep stringObjectRep)

/-- The final memory of the in-place branch of `lean_string_append` on a target string object of
`size` bytes at `target` and a source of `added` bytes at `source`: the `added` bytes of the
source from offset 32 copied to `32 + size` of the target, the size word `size + added + 1` at 8,
the length word `length` at 24 and the byte 0 after the bytes. `none` when a read or a store
fails. -/
def stringAppendMemory (memory : Memory.State) (target source : Block) (size added length : Nat) :
    Option Memory.State :=
  (memory.loadBytes source (stringDataOffset : Int) (added : Int)).bind fun cells =>
    (memory.storeBytes target ((stringDataOffset + size : Nat) : Int) cells).bind fun copied =>
      (copied.store .int64 target 8 (.long (UInt64.ofNat (size + added + 1)))).bind fun sized =>
        (sized.store .int64 target 24 (.long (UInt64.ofNat length))).bind fun lengthStored =>
          lengthStored.store .int8Unsigned target ((stringDataOffset + (size + added) : Nat) : Int)
            (.int 0)

/-- The in-place branch with the specified representation of the borrowed suffix. -/
def StringAppendAt (suffix : CertiLean.Source.Claim.MemRep String) (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (target source : Block) (left right : String) (capacity : UInt64),
    arguments = [.pointer target Offset.zero, .pointer source Offset.zero] ∧ target ≠ source ∧
    stringRep.holds memory left (.pointer target Offset.zero) ∧
    suffix.holds memory right (.pointer source Offset.zero) ∧
    memory.load .int32 target 0 = some (.int Word32.one) ∧
    memory.load .int64 target 16 = some (.long capacity) ∧
    left.utf8ByteSize + right.utf8ByteSize + 1 ≤ capacity.toNat ∧
    stringDataOffset + (left.utf8ByteSize + right.utf8ByteSize + 1) < UInt64.size ∧
    stringAppendMemory memory target source left.utf8ByteSize right.utf8ByteSize
      (left ++ right).length = some finalMemory ∧
    result = .pointer target Offset.zero

/--
The calls of `lean_object * lean_string_append(lean_obj_arg s1, b_lean_obj_arg s2)` that the
contract admits: `s1` points to offset 0 of a block `target` holding a string object of `left`
(`stringRep`) whose count word at 0 is 1 and whose capacity word at 16 is at least
`left.utf8ByteSize + right.utf8ByteSize + 1`, with `32` plus that below `2 ^ 64`, and `s2`
points to offset 0 of another block holding a string object of `right`. The final memory is
`stringAppendMemory` with the length of `left ++ right`, and the result is `s1`.
-/
def StringAppendInPlace (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  StringAppendAt stringRep arguments memory result finalMemory

/-- Lean 4.37.0 object.cpp:2234-2252. An exclusive string with room is written
directly. Growth and nonexclusive append first copy the target with the capacity
determined by the suffix. The borrowed suffix may be the original shared string. -/
def StringAppend (args : List Value) (memory : Memory.State) (result : Value)
    (later : Memory.State) : Prop :=
  StringAppendAt stringObjectRep args memory result later ∨
  ∃ target source right,
    args = [.pointer target Offset.zero, .pointer source Offset.zero] ∧
    (DecRef.CountAt memory target Offset.zero 1 ∨ DecRef.CountAt memory target Offset.zero (-1) →
      target ≠ source) ∧
    stringObjectRep.holds memory right (.pointer source Offset.zero) ∧
    StringAfterCopy (.append right.utf8ByteSize) (StringAppendAt stringObjectRep)
      args memory result later

/-- The registry entry of `lean_object * lean_string_append(lean_object *, lean_object *)` with
the rule `StringAppend` at every ghost. -/
def stringAppendEntry : Entry where
  spec :=
    ⟨"lean_string_append",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := StringAppend

/-- **The model returns a memory** on every string object of `right` at `source` and every
target block whose cells from `32 + size` for the bytes of `right` are writable, as are its size
word, its length word and the byte after the bytes: the read of the source bytes succeeds
(`stringObjectRep`), and the copy and the three stores keep every permission. -/
theorem stringAppendMemory_exists_object {memory : Memory.State} {target source : Block} {right : String}
    (size length : Nat) (holds : stringObjectRep.holds memory right (.pointer source Offset.zero))
    (copyWritable : memory.rangePermission .current target ((stringDataOffset + size : Nat) : Int)
      ((stringDataOffset + size : Nat) + Int.ofNat right.utf8ByteSize) .writable = true)
    (sizeWritable : memory.validAccess .int64 target 8 .writable = true)
    (lengthWritable : memory.validAccess .int64 target 24 .writable = true)
    (endWritable : memory.validAccess .int8Unsigned target
      ((stringDataOffset + (size + right.utf8ByteSize) : Nat) : Int) .writable = true) :
    ∃ finalMemory,
      stringAppendMemory memory target source size right.utf8ByteSize length =
        some finalMemory := by
  obtain ⟨block, same, -, -, -, -, -, data, -⟩ := id holds
  obtain rfl : block = source := by simpa using same.symm
  obtain ⟨copied, copyStore⟩ := memory.storeBytes_exists_of_rangePermission target
    ((stringDataOffset + size : Nat) : Int) (Memory.injectBytes right.toUTF8.data.toList) (by
      rw [Memory.State.length_of_loadBytes data]
      exact copyWritable)
  obtain ⟨sized, sizeStore⟩ := copied.store_exists_of_validAccess .int64 target 8
    (.long (UInt64.ofNat (size + right.utf8ByteSize + 1)))
    (by rw [Memory.State.validAccess_storeBytes copyStore]; exact sizeWritable)
  obtain ⟨lengthStored, lengthStore⟩ := sized.store_exists_of_validAccess .int64 target 24
    (.long (UInt64.ofNat length))
    (by rw [Memory.State.validAccess_store sizeStore, Memory.State.validAccess_storeBytes copyStore]
        exact lengthWritable)
  obtain ⟨finalMemory, endStore⟩ := lengthStored.store_exists_of_validAccess .int8Unsigned target
    ((stringDataOffset + (size + right.utf8ByteSize) : Nat) : Int) (.int 0)
    (by rw [Memory.State.validAccess_store lengthStore, Memory.State.validAccess_store sizeStore,
          Memory.State.validAccess_storeBytes copyStore]
        exact endWritable)
  exact ⟨finalMemory, by
    simp only [stringAppendMemory, data, Option.bind_some, copyStore, sizeStore, lengthStore,
      endStore]⟩

/-- **The model returns a memory** on every string object of `right` at `source` and every
target block whose cells from `32 + size` for the bytes of `right` are writable, as are its size
word, its length word and the byte after the bytes: the read of the source bytes succeeds
(`stringRep`), and the copy and the three stores keep every permission. -/
theorem stringAppendMemory_exists {memory : Memory.State} {target source : Block} {right : String}
    (size length : Nat) (holds : stringRep.holds memory right (.pointer source Offset.zero))
    (copyWritable : memory.rangePermission .current target ((stringDataOffset + size : Nat) : Int)
      ((stringDataOffset + size : Nat) + Int.ofNat right.utf8ByteSize) .writable = true)
    (sizeWritable : memory.validAccess .int64 target 8 .writable = true)
    (lengthWritable : memory.validAccess .int64 target 24 .writable = true)
    (endWritable : memory.validAccess .int8Unsigned target
      ((stringDataOffset + (size + right.utf8ByteSize) : Nat) : Int) .writable = true) :
    ∃ finalMemory,
      stringAppendMemory memory target source size right.utf8ByteSize length =
        some finalMemory :=
  stringAppendMemory_exists_object size length (CertiLean.Source.Claim.stringRep_object holds)
    copyWritable sizeWritable lengthWritable endWritable

/-- **NON-VACUITY of `StringAppendInPlace`.** On every exclusive string object of `left` at
`target` whose capacity word holds both sizes and the NUL (`32` plus that below `2 ^ 64`) and
whose cells written by the model are writable, and every string object of `right` at another
block, the rule admits a result and a final memory. -/
theorem stringAppendInPlace_admits {memory : Memory.State} {target source : Block}
    {left right : String} {capacity : UInt64} (distinct : target ≠ source)
    (holdsLeft : stringRep.holds memory left (.pointer target Offset.zero))
    (holdsRight : stringRep.holds memory right (.pointer source Offset.zero))
    (exclusive : memory.load .int32 target 0 = some (.int Word32.one))
    (capacityRead : memory.load .int64 target 16 = some (.long capacity))
    (room : left.utf8ByteSize + right.utf8ByteSize + 1 ≤ capacity.toNat)
    (fits : stringDataOffset + (left.utf8ByteSize + right.utf8ByteSize + 1) < UInt64.size)
    (copyWritable : memory.rangePermission .current target
      ((stringDataOffset + left.utf8ByteSize : Nat) : Int)
      ((stringDataOffset + left.utf8ByteSize : Nat) + Int.ofNat right.utf8ByteSize)
      .writable = true)
    (sizeWritable : memory.validAccess .int64 target 8 .writable = true)
    (lengthWritable : memory.validAccess .int64 target 24 .writable = true)
    (endWritable : memory.validAccess .int8Unsigned target
      ((stringDataOffset + (left.utf8ByteSize + right.utf8ByteSize) : Nat) : Int)
      .writable = true) :
    ∃ result finalMemory,
      StringAppendInPlace [.pointer target Offset.zero, .pointer source Offset.zero] memory
        result finalMemory := by
  obtain ⟨finalMemory, appended⟩ := stringAppendMemory_exists left.utf8ByteSize
    (left ++ right).length holdsRight copyWritable sizeWritable lengthWritable endWritable
  exact ⟨_, finalMemory, target, source, left, right, capacity, rfl, distinct, holdsLeft,
    holdsRight, exclusive, capacityRead, room, fits, appended, rfl⟩

/-- The read, the copy and the three stores of `stringAppendMemory`. -/
theorem stringAppendMemory_stores {memory finalMemory : Memory.State} {target source : Block}
    {size added length : Nat}
    (appended : stringAppendMemory memory target source size added length = some finalMemory) :
    ∃ cells copied sized lengthStored,
      memory.loadBytes source (stringDataOffset : Int) (added : Int) = some cells ∧
      memory.storeBytes target ((stringDataOffset + size : Nat) : Int) cells = some copied ∧
      copied.store .int64 target 8 (.long (UInt64.ofNat (size + added + 1))) = some sized ∧
      sized.store .int64 target 24 (.long (UInt64.ofNat length)) = some lengthStored ∧
      lengthStored.store .int8Unsigned target ((stringDataOffset + (size + added) : Nat) : Int)
        (.int 0) = some finalMemory := by
  simp only [stringAppendMemory, Option.bind_eq_some_iff] at appended
  obtain ⟨cells, loaded, copied, copyStore, sized, sizeStore, lengthStored, lengthStore,
    endStore⟩ := appended
  exact ⟨cells, copied, sized, lengthStored, loaded, copyStore, sizeStore, lengthStore, endStore⟩

/-- The stores of Lean 4.37.0 object.cpp:2248-2252 work for borrowed strings
in compacted regions as well as ordinary strings. -/
theorem stringAppendMemory_result {memory finalMemory : Memory.State} {target source : Block}
    {left right : String} {capacity : UInt64}
    (holdsLeft : stringRep.holds memory left (.pointer target Offset.zero))
    (holdsRight : stringObjectRep.holds memory right (.pointer source Offset.zero))
    (exclusive : memory.load .int32 target 0 = some (.int Word32.one))
    (capacityRead : memory.load .int64 target 16 = some (.long capacity))
    (room : left.utf8ByteSize + right.utf8ByteSize + 1 ≤ capacity.toNat)
    (fits : stringDataOffset + (left.utf8ByteSize + right.utf8ByteSize + 1) < UInt64.size)
    (appended : stringAppendMemory memory target source left.utf8ByteSize right.utf8ByteSize
      (left ++ right).length = some finalMemory) :
    stringRep.holds finalMemory (left ++ right) (.pointer target Offset.zero) ∧
    finalMemory.load .int32 target 0 = some (.int Word32.one) ∧
    ∀ block, block ≠ target → memory.AgreesAt finalMemory block := by
  obtain ⟨cells, copied, sized, lengthStored, loaded, copyStore, sizeStore, lengthStore,
    endStore⟩ := stringAppendMemory_stores appended
  obtain ⟨block, same, -, headerRead, -, -, -, leftData, -⟩ := id holdsLeft
  have sameLeft : block = target := by simpa using same.symm
  subst block
  obtain ⟨block', same', -, -, -, -, -, rightData, -⟩ := id holdsRight
  have sameRight : block' = source := by simpa using same'.symm
  subst block'
  rw [rightData, Option.some.injEq] at loaded
  subst cells
  have cellsLength := Memory.State.length_of_loadBytes rightData
  have int64Read : ∀ word : UInt64,
      Memory.decode .int64 (Memory.encode .int64 (.long word)) = .long word := fun word =>
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
      (chunk := .int64) (value := .long word) (by rfl) trivial
  -- A typed load before the copy and apart from the size and length words keeps its value.
  have header : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8 ∨
        (16 ≤ offset ∧ offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24) →
      finalMemory.load chunk target offset = memory.load chunk target offset := by
    intro chunk offset apart
    simp only [Int.ofNat_eq_natCast] at apart
    have int64Size : Memory.chunkSize .int64 = 8 := rfl
    rw [Memory.State.load_store_other_same_block (readChunk := chunk) (readOffset := offset)
        endStore (by right; simp only [stringDataOffset, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block (readChunk := chunk) (readOffset := offset)
        lengthStore (by right; simp only [Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block (readChunk := chunk) (readOffset := offset)
        sizeStore (by simp only [int64Size, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_storeBytes_of_le (chunk := chunk) (readOffset := offset) copyStore
        (by simp only [stringDataOffset, Int.ofNat_eq_natCast]; omega)]
  -- A range read of the data keeps its value under the size, length and terminator stores.
  have data : ∀ (offset : Int) (count : Nat), 32 ≤ offset →
      offset + (count : Int) ≤ ((stringDataOffset + (left.utf8ByteSize + right.utf8ByteSize) :
        Nat) : Int) →
      finalMemory.loadBytes target offset (count : Int) = copied.loadBytes target offset count := by
    intro offset count low high
    rw [Memory.State.loadBytes_store_of_le endStore high,
      Memory.State.loadBytes_store_of_ge (readOffset := offset) (count := count) lengthStore
        (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega),
      Memory.State.loadBytes_store_of_ge (readOffset := offset) (count := count) sizeStore
        (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
  have leftFinal : finalMemory.loadBytes target (stringDataOffset : Int)
      (left.utf8ByteSize : Int) = some (Memory.injectBytes left.toUTF8.data.toList) := by
    rw [data (stringDataOffset : Int) left.utf8ByteSize (by simp [stringDataOffset])
        (by simp only [stringDataOffset]; omega),
      Memory.State.loadBytes_storeBytes_of_le (readOffset := (stringDataOffset : Int))
        (count := left.utf8ByteSize) copyStore (by omega), leftData]
  have rightFinal : finalMemory.loadBytes target ((stringDataOffset : Int) + left.utf8ByteSize)
      (right.utf8ByteSize : Int) = some (Memory.injectBytes right.toUTF8.data.toList) := by
    have copiedRead := Memory.State.loadBytes_storeBytes_same copyStore
    rw [cellsLength] at copiedRead
    rw [data ((stringDataOffset : Int) + left.utf8ByteSize) right.utf8ByteSize
        (by simp only [stringDataOffset]; omega) (by simp only [stringDataOffset]; omega)]
    simpa only [Int.natCast_add] using copiedRead
  have bytes := Memory.State.loadBytes_append leftFinal rightFinal
  refine ⟨⟨target, rfl, ?_, ?_, ?_, ⟨capacity, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [String.utf8ByteSize_append]
    omega
  · rw [header _ _ (by left; simp [Memory.chunkSize])]
    exact headerRead
  · rw [Memory.State.load_store_other_same_block endStore
        (by right; simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same sizeStore, int64Read, String.utf8ByteSize_append]
  · rw [header _ _ (by right; simp [Memory.chunkSize])]
    exact capacityRead
  · rw [String.utf8ByteSize_append]
    exact room
  · rw [Memory.State.load_store_other_same_block endStore
        (by right; simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_same lengthStore, int64Read]
  · rw [String.utf8ByteSize_append]
    rw [bytes]
    simp [Memory.injectBytes, String.toByteArray_append]
  · rw [String.utf8ByteSize_append, Memory.State.load_store_same endStore,
      Memory.decode_encode_of_canonical
        (type := .int .i8 .unsigned Clight.noAttr) (chunk := .int8Unsigned)
        (value := .int 0) (by rfl)
        (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend])]
  · rw [header _ _ (by left; simp [Memory.chunkSize])]
    exact exclusive
  · intro other different
    exact (Memory.State.storeBytes_agreesAt_of_ne different copyStore).trans
      ((Memory.State.store_agreesAt_of_ne different sizeStore).trans
        ((Memory.State.store_agreesAt_of_ne different lengthStore).trans
          (Memory.State.store_agreesAt_of_ne different endStore)))

/-- **The meaning of the in-place append**, for every call that `StringAppendInPlace` admits: the
result is the pointer `s1` to the target block, which in the final memory is a string object of
`left ++ right` (`stringRep`) whose count word is still 1, and every block other than the target
(the source block among them) is unchanged. -/
theorem StringAppendInPlace.result_rep {arguments : List Value} {memory : Memory.State}
    {result : Value} {finalMemory : Memory.State}
    (call : StringAppendInPlace arguments memory result finalMemory) :
    ∃ (target source : Block) (left right : String),
      arguments = [.pointer target Offset.zero, .pointer source Offset.zero] ∧ target ≠ source ∧
      stringRep.holds memory left (.pointer target Offset.zero) ∧
      stringRep.holds memory right (.pointer source Offset.zero) ∧
      result = .pointer target Offset.zero ∧
      stringRep.holds finalMemory (left ++ right) result ∧
      finalMemory.load .int32 target 0 = some (.int Word32.one) ∧
      ∀ block, block ≠ target → memory.AgreesAt finalMemory block := by
  obtain ⟨target, source, left, right, capacity, rfl, distinct, holdsLeft, holdsRight, exclusive,
    capacityRead, room, fits, appended, rfl⟩ := call
  refine ⟨target, source, left, right, rfl, distinct, holdsLeft, holdsRight, rfl, ?_⟩
  exact stringAppendMemory_result holdsLeft (CertiLean.Source.Claim.stringRep_object holdsRight)
    exclusive capacityRead room fits appended

/-- Every original in-place call is admitted by the counted contract. -/
theorem StringAppendInPlace.call {args : List Value} {memory later : Memory.State} {result : Value}
    (run : StringAppendInPlace args memory result later) : StringAppend args memory result later := by
  obtain ⟨a, b, s, t, cap, eq, ne, left, right, rest⟩ := run
  exact .inl ⟨a, b, s, t, cap, eq, ne, left, CertiLean.Source.Claim.stringRep_object right, rest⟩

/-! The contract row of `lean_string_append`: the entry `stringAppendEntry`, admitted on every
exclusive string with room (`stringAppendInPlace_admits`), for `String.append`. -/
attribute [contract_row "lean_string_append" StringAppendInPlace.call String.append]
  stringAppendEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
