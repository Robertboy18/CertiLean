/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Simulation.Contract
public import CertiLean.Simulation.Contract.Row

/-!
# The contract of `lean_string_utf8_extract_fast`

`String.extract` is the extern `lean_string_utf8_extract_fast`, compiled C++ of the runtime
outside `lean.h`: on a string `s` and two valid positions `b`, `e` of `s` it allocates a fresh
string whose bytes are the bytes of `s` from `b` to `e` (the definition of `String.extract` is
that byte slice). This module states the call as an allocation contract, in the style of
`Contract.Entry`: the final memory is the model `stringAllocationMemory` of the runtime string
allocator, copying the `e - b` bytes from offset `32 + b` of the source object.

The rule is an external assumption: nothing here proves that the machine code of either function
refines it. Read by hand, the 4.37 machine code of both allocates one block of `33 + (e - b)`
bytes with `mi_malloc` at two positions `b < e`, and one of 33 bytes, the empty string, at
`e ≤ b`, writes the count 1, the header word, the size, capacity and length words, the bytes and a
NUL, and writes nothing else.

* `StringExtractFast`: the rule, on a string object and two tagged valid positions.
* `stringExtractEntry symbol`: the entry `lean_object * symbol(lean_object *, lean_object *,
  lean_object *)` with that rule; `stringExtractFastEntry` at `lean_string_utf8_extract_fast` and
  `stringExtractRawEntry` at `lean_string_utf8_extract`, the extern of `String.Pos.Raw.extract`,
  which at the byte indices of two positions is `String.extract`.
* `stringExtractFast_memory`: the allocation of the rule exists on every string object and two
  positions; `stringExtractFast_allocates`: NON-VACUITY, the rule admits a call on every string
  object of a valid block and every two valid positions below the small-natural bound;
  `stringExtractFast_fresh`: its result is a fresh string object of `String.extract text b e`
  (`MemRep.Fresh stringRep`); the attribute `contract_row` records the entry as the row of
  `String.extract`, and the row of `String.Pos.Raw.extract` at `stringExtractRawEntry`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep stringObjectRep)

/--
The calls of `lean_object * lean_string_utf8_extract_fast(b_lean_obj_arg s, b_lean_obj_arg b,
b_lean_obj_arg e)` that the contract admits: `s` points to offset 0 of a valid block holding a
string object of `text` (`stringObjectRep`), and `b`, `e` are `lean_box` of the byte indices of two
positions of `text`, below the small-natural bound. The final memory is
`stringAllocationMemory` copying the `e - b` bytes from offset `32 + b` of `s` (the bytes of
`String.extract text b e`), with the length of that string, and the result points to offset 0 of
the fresh block `memory.nextBlock`.
-/
def StringExtractFast (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (block : Block) (text : String) (b e : text.Pos),
    arguments = [.pointer block Offset.zero, .long (taggedWord b.offset.byteIdx),
      .long (taggedWord e.offset.byteIdx)] ∧
    stringObjectRep.holds memory text (.pointer block Offset.zero) ∧ memory.validBlock block ∧
    b.offset.byteIdx < Source.Model.bound ∧ e.offset.byteIdx < Source.Model.bound ∧
    stringAllocationMemory memory block (stringDataOffset + b.offset.byteIdx : Nat)
      (e.offset.byteIdx - b.offset.byteIdx) (text.extract b e).length = some finalMemory ∧
    result = .pointer memory.nextBlock Offset.zero

/-- The registry entry of `lean_object * symbol(lean_object *, lean_object *, lean_object *)`
with the rule `StringExtractFast` at every ghost: the entries of `lean_string_utf8_extract_fast`
and `lean_string_utf8_extract`, which on the byte indices of two positions copy the same bytes. -/
def stringExtractEntry (symbol : String) : Entry where
  spec :=
    ⟨symbol,
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := StringExtractFast

/-- The registry entry of
`lean_object * lean_string_utf8_extract_fast(lean_object *, lean_object *, lean_object *)`. -/
def stringExtractFastEntry : Entry := stringExtractEntry "lean_string_utf8_extract_fast"

/-- The registry entry of
`lean_object * lean_string_utf8_extract(lean_object *, lean_object *, lean_object *)`, the extern
of `String.Pos.Raw.extract`: at the byte indices of two positions of the string it returns the
string of `String.extract` (`Source.Model.ArrayOp.rawExtract_eq_extract`), so its rule is
`StringExtractFast`. -/
def stringExtractRawEntry : Entry := stringExtractEntry "lean_string_utf8_extract"

/-- The allocation of the rule exists: on every string object of `text` at offset 0 of a valid
block and every two positions `b`, `e` of `text`, `stringAllocationMemory` copying the `e - b`
bytes from offset `32 + b` succeeds, since they are bytes of the source object. -/
theorem stringExtractFast_memory {memory : Memory.State} {block : Block} {text : String}
    (b e : text.Pos) (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (valid : memory.validBlock block) :
    ∃ finalMemory, stringAllocationMemory memory block (stringDataOffset + b.offset.byteIdx : Nat)
      (e.offset.byteIdx - b.offset.byteIdx) (text.extract b e).length = some finalMemory := by
  obtain ⟨block', same, fits, -, -, -, -, data, -⟩ := id holds
  obtain rfl : block' = block := by simpa using same.symm
  have bEnd : b.offset.byteIdx ≤ text.utf8ByteSize := b.offset_le_rawEndPos
  have eEnd : e.offset.byteIdx ≤ text.utf8ByteSize := e.offset_le_rawEndPos
  have read := Memory.State.loadBytes_of_loadBytes_sub (skip := b.offset.byteIdx)
    (count := e.offset.byteIdx - b.offset.byteIdx) data (by omega)
  have offsets : ((stringDataOffset : Nat) : Int) + (b.offset.byteIdx : Int) =
      ((stringDataOffset + b.offset.byteIdx : Nat) : Int) := by omega
  rw [offsets] at read
  exact exists_stringAllocationMemory (by omega) valid read (text.extract b e).length

/-- **NON-VACUITY of `StringExtractFast`.** On every string object of `text` at offset 0 of a
valid block and every two positions `b`, `e` of `text` below the small-natural bound, the rule
admits a result and a final memory: the allocation reads only bytes of the source object. -/
theorem stringExtractFast_allocates {memory : Memory.State} {block : Block} {text : String}
    (b e : text.Pos) (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (valid : memory.validBlock block) (small : b.offset.byteIdx < Source.Model.bound)
    (small' : e.offset.byteIdx < Source.Model.bound) :
    ∃ result finalMemory,
      StringExtractFast [.pointer block Offset.zero, .long (taggedWord b.offset.byteIdx),
        .long (taggedWord e.offset.byteIdx)] memory result finalMemory := by
  obtain ⟨finalMemory, allocated⟩ := stringExtractFast_memory b e holds valid
  exact ⟨_, finalMemory, block, text, b, e, rfl, holds, valid, small, small', allocated, rfl⟩

/-- **The result of the contract is a fresh string of `String.extract text b e`.** When the rule
allocates from a string object of `text` at a valid block, the pointer to offset 0 of
`memory.nextBlock` is a fresh string object (`MemRep.Fresh stringRep`) of `text.extract b e` in
the final memory: its size word is `e - b + 1`, its data are the bytes of `text` from `b` to `e`,
which are the bytes of `text.extract b e` by its definition. -/
theorem stringExtractFast_fresh {memory finalMemory : Memory.State} {block : Block}
    {text : String} {b e : text.Pos}
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (valid : memory.validBlock block)
    (allocated : stringAllocationMemory memory block (stringDataOffset + b.offset.byteIdx : Nat)
      (e.offset.byteIdx - b.offset.byteIdx) (text.extract b e).length = some finalMemory) :
    stringRep.Fresh memory finalMemory (text.extract b e)
      (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨block', same, fits, -, -, -, -, data, -⟩ := id holds
  obtain rfl : block' = block := by simpa using same.symm
  have bEnd : b.offset.byteIdx ≤ text.utf8ByteSize := b.offset_le_rawEndPos
  have eEnd : e.offset.byteIdx ≤ text.utf8ByteSize := e.offset_le_rawEndPos
  have size : (text.extract b e).utf8ByteSize = e.offset.byteIdx - b.offset.byteIdx := by
    rw [← String.size_toByteArray, String.toByteArray_extract, ByteArray.size_extract,
      String.size_toByteArray]
    omega
  have read := Memory.State.loadBytes_of_loadBytes_sub (skip := b.offset.byteIdx)
    (count := e.offset.byteIdx - b.offset.byteIdx) data (by omega)
  have offsets : ((stringDataOffset : Nat) : Int) + (b.offset.byteIdx : Int) =
      ((stringDataOffset + b.offset.byteIdx : Nat) : Int) := by omega
  rw [offsets] at read
  have bytes : ((Memory.injectBytes text.toUTF8.data.toList).drop b.offset.byteIdx).take
      (e.offset.byteIdx - b.offset.byteIdx) =
        Memory.injectBytes (text.extract b e).toUTF8.data.toList := by
    simp only [Memory.injectBytes, String.toUTF8_eq_toByteArray, String.toByteArray_extract,
      ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.map_drop,
      List.map_take]
  obtain ⟨counted, headed, sized, capacity, lengthRead⟩ :=
    stringAllocationMemory_headerReads allocated
  have bound : e.offset.byteIdx - b.offset.byteIdx + 1 ≤
      (UInt64.ofNat (e.offset.byteIdx - b.offset.byteIdx + 1)).toNat := by
    unfold stringDataOffset at fits
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    exact Nat.le_refl _
  refine ⟨⟨memory.nextBlock, rfl, by rw [size]; omega, headed, by rw [size]; exact sized,
      ⟨_, capacity, by rw [size]; exact bound⟩, lengthRead, ?_, ?_⟩,
    memory.nextBlock, rfl, by simp [Memory.State.validBlock],
    (stringAllocationMemory_objectAllocationMemory allocated).freshBlockValid, Word32.one,
    by decide, counted⟩
  · rw [size, stringAllocationMemory_dataRead allocated valid, read, bytes]
  · rw [size]
    exact stringAllocationMemory_terminatorRead allocated

/-! The contract row of `lean_string_utf8_extract_fast`: the entry `stringExtractFastEntry`, met
by the allocation `stringAllocationMemory` (`stringExtractFast_allocates`), for `String.extract`. -/
attribute [contract_row "lean_string_utf8_extract_fast" stringExtractFast_allocates String.extract]
  stringExtractFastEntry

/-! The contract row of `lean_string_utf8_extract`: the entry `stringExtractRawEntry`, met by the
same allocation, for `String.Pos.Raw.extract` and `String.Internal.extract` (one C function). -/
attribute [contract_row "lean_string_utf8_extract" stringExtractFast_allocates
  String.Pos.Raw.extract String.Internal.extract] stringExtractRawEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
