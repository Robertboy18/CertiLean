/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.Byte
public import CertiLean.Contract.String.Copy
public import CertiLean.Runtime.StringSet

/-!
# The contract of `lean_string_utf8_set`

`String.Pos.Raw.set` is the extern `lean_string_utf8_set` (declared at lean.h:1554), compiled C++ of
the runtime, outside `lean.h`. On a string `s`, a position object `i` and a code point `c` it
returns `s` itself when `i` is no scalar or its unboxed value is at or past `lean_string_size(s)`
minus 1 (the UTF-8 size); before that, when `s` is exclusive (`m_rc = 1`), the byte at the position
is below 128 and `c` is below 128, it writes the byte `c` there and returns `s`. `StringUtf8Set` describes these two branches.

* `getCells_updateOffset`, `State.loadBytes_store_of_inside`: a read of a byte range over a store
  of one cell inside it reads the earlier range with that cell replaced;
  `encode_int8Unsigned_char`: the byte store of a code point stores its low byte.
* `stringUtf8SetEntry` registers the broader `StringUtf8Set.counted` rule. The representation
  and memory lemmas below concern the original `StringUtf8Set` cases.
* `stringRep_store`: the byte store of an ASCII character over an ASCII byte of a string object
  of `text` leaves a string object of `String.Pos.Raw.set text ⟨n⟩ c`.
* `StringUtf8Set.result_rep`: if the argument represents `text`
  (`Source.Claim.stringRep`), the result is the argument and represents
  `String.Pos.Raw.set text ⟨n⟩ c` in the final memory.
* `StringUtf8Set.memory_cases`: the final memory is the memory, or one byte store into the block
  of the argument.
* `stringUtf8SetModel`, `stringUtf8Set_model`: a model implementation that reads the size word,
  then `m_rc` and the byte, and stores the byte, and its non-vacuity on every string object at
  every scalar position and code point that, before the end, is exclusive with a writable byte
  below 128 and a code point below 128.
* The contract row of `stringUtf8SetEntry` for `String.Pos.Raw.set` (`@[contract_row]`).

## Counted calls

Shared ASCII replacement copies at the original capacity before writing. Replacement
involving a non-ASCII character releases the input before allocating the rebuilt string.
Continuation bytes, non-scalar positions and positions past the last byte leave the input unchanged.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- **A cell read over one updated offset inside it** reads the cells before the update, with the
cell at that offset replaced. -/
theorem getCells_updateOffset (contents : Int → MemValue) (cell : MemValue) :
    ∀ (offset : Int) (count k : Nat), k < count →
      getCells (updateOffset contents (offset + k) cell) offset count =
        (getCells contents offset count).set k cell
  | _, 0, _, inside => absurd inside (Nat.not_lt_zero _)
  | offset, count + 1, 0, _ => by
    have tail := getCells_setCells_of_write_before [cell] contents offset (offset + 1) count
      (by simp only [List.length_singleton, Int.ofNat_eq_natCast]; omega)
    simp only [setCells] at tail
    simp only [getCells, Int.natCast_zero, Int.add_zero, updateOffset_same, List.set_cons_zero,
      tail]
  | offset, count + 1, k + 1, inside => by
    have shifted : offset + ((k + 1 : Nat) : Int) = (offset + 1) + (k : Int) := by omega
    simp only [getCells, List.set_cons_succ]
    rw [updateOffset_of_ne contents (offset + ((k + 1 : Nat) : Int)) offset (by omega) cell,
      shifted, getCells_updateOffset contents cell (offset + 1) count k (by omega)]

/-- **A byte range read over a store of one cell inside it** reads the range before the store
with that cell replaced: after a store whose encoding is the single cell `cell` at `offset + k`,
for `k < count`, the read of `count` cells from `offset` is the earlier read with its cell `k`
replaced by `cell`. -/
theorem State.loadBytes_store_of_inside {memory stored : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {k count : Nat} {value : Value} {cell : MemValue}
    {cells : List MemValue}
    (storedEquation : memory.store chunk block (offset + k) value = some stored)
    (encoded : encode chunk value = [cell])
    (loaded : memory.loadBytes block offset (count : Int) = some cells) (inside : k < count) :
    stored.loadBytes block offset (count : Int) = some (cells.set k cell) := by
  have range := State.rangePermission_store storedEquation .current block offset
    (offset + (count : Int)) .readable
  have contents : stored.contents block =
      updateOffset (memory.contents block) (offset + k) cell := by
    simp only [State.store] at storedEquation
    split at storedEquation
    · simp only [Option.some.injEq] at storedEquation
      subst stored
      simp only [updateBlock_same, encoded, setCells]
    · contradiction
  simp only [State.loadBytes] at loaded ⊢
  split at loaded
  · rename_i readable
    simp only [Option.some.injEq] at loaded
    subst cells
    simp only [range, readable, ↓reduceIte, contents, Int.toNat_natCast, Option.some.injEq]
    exact getCells_updateOffset _ cell offset count k inside
  · contradiction

/-- **The byte store of a code point stores its low byte**: `Mint8unsigned` encodes the 32-bit
word of a character `c` as the one byte `c.toUInt8`. -/
theorem encode_int8Unsigned_char (c : Char) :
    encode .int8Unsigned (.int c.val) = [.byte c.toUInt8] := by
  simp only [encode, injectBytes, bytesOfNat, List.map_cons, List.map_nil, List.cons.injEq,
    MemValue.byte.injEq, and_true]
  apply UInt8.toNat.inj
  simp only [Char.toUInt8, UInt32.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod]

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime (stringRuntimeBytes stringRuntimeBytes_length)
open CertiLean.Source.Claim (stringRep taggedWord_injective)

/-- The calls of
`lean_obj_res lean_string_utf8_set(lean_obj_arg s, b_lean_obj_arg i, uint32_t c)` that the
contract admits: the first argument `x` is a string object of `text` (`stringRep`), the second
the scalar object `lean_box(n)` of a position `n < 2 ^ 63`, the third the code point of a
character `c`, the result is `x`, and either `n` is at or past the end of `text` and the final
memory is the memory, or `x` points to offset 0 of a block whose `m_rc` is 1, `n` is before the
end, the byte at `n` and `c` are below 128 and the final memory is the memory after the byte
store of `c` at offset `stringDataOffset + n`. -/
def StringUtf8Set (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (x : Value) (text : String) (n : Nat) (c : Char),
    arguments = [x, .long (taggedWord n), .int c.val] ∧ stringRep.holds memory text x ∧
    n < Source.Model.bound ∧ result = x ∧
    ((text.utf8ByteSize ≤ n ∧ finalMemory = memory) ∨
      ∃ block b, x = .pointer block Offset.zero ∧
        memory.load .int32 block 0 = some (.int Word32.one) ∧ n < text.utf8ByteSize ∧
        (stringRuntimeBytes text)[n]? = some b ∧ b.toNat < 128 ∧ c.val.toNat < 128 ∧
        memory.store .int8Unsigned block ((stringDataOffset + n : Nat) : Int) (.int c.val) =
          some finalMemory)

/-- The Unicode branch of Lean 4.37.0 object.cpp:2584-2597 replaces the bytes between
two consecutive character boundaries and retains the length in characters. It drops
the reference *before* allocating the new string (object.cpp:2118-2124). -/
def SetUnicode (memory later : Memory.State) (block : Block) (text : String)
    (p : text.Pos) (hp : p ≠ text.endPos) (c : Char) (result : Value) : Prop :=
  let out := (text.sliceTo p).copy ++ String.singleton c ++ (text.sliceFrom (p.next hp)).copy
  32 + (out.utf8ByteSize + 1) < UInt64.size ∧
  ∃ exclusive released,
    (DecRef.CountAt memory block Offset.zero 1 ↔ exclusive = true) ∧
    GiveUpString exclusive block memory released ∧
    result = .pointer released.nextBlock Offset.zero ∧
    StringStorage released later (out.utf8ByteSize + 1) text.length
      (Memory.injectBytes (stringRuntimeBytes out))

/-- Lean 4.37.0 object.cpp:2569-2597. Non-scalar positions, positions at or past
the terminator and continuation bytes do nothing. ASCII writes use the in-place
rule after an optional copy at the original capacity. -/
def StringUtf8Set.counted (args : List Value) (memory : Memory.State) (result : Value)
    (later : Memory.State) : Prop :=
  StringUtf8Set args memory result later ∨
  ∃ (block : Block) (text : String) (i : Value) (c : Char),
    args = [.pointer block Offset.zero, i, .int c.val] ∧
    Source.Claim.stringObjectRep.holds memory text (.pointer block Offset.zero) ∧
    (((∃ b, i = .pointer b Offset.zero) ∧ result = .pointer block Offset.zero ∧ later = memory) ∨
    ∃ n, i = .long (taggedWord n) ∧ n < Source.Model.bound ∧
      if h : n < text.utf8ByteSize ∧ (⟨n⟩ : String.Pos.Raw).IsValid text then
        if (text.toByteArray[n]'(by simpa using h.1)) < 128 ∧ c.val < 128 then
          StringAfterCopy .asciiSet StringUtf8Set args memory result later
        else
          SetUnicode memory later block text ⟨⟨n⟩, h.2⟩
            (by intro eq; have := congrArg (fun p : text.Pos => p.offset.byteIdx) eq
                exact (Nat.ne_of_lt h.1) this) c result
      else result = .pointer block Offset.zero ∧ later = memory)

/-- The original ASCII and past-the-end calls are counted calls. -/
theorem StringUtf8Set.call {args memory result later}
    (run : StringUtf8Set args memory result later) :
    StringUtf8Set.counted args memory result later := .inl run

/-- The registry entry of
`lean_object * lean_string_utf8_set(lean_object *, lean_object *, uint32_t)`, with the rule
`StringUtf8Set.counted` at every ghost. -/
def stringUtf8SetEntry : Entry where
  spec :=
    ⟨"lean_string_utf8_set",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        ScalarClight.uint32Type],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := StringUtf8Set.counted

/-- **An ASCII byte write keeps a string object.** On a string object of `text` at `block`, the
byte store of a character `c` below 128 at offset `stringDataOffset + n`, for a position `n`
before the end of `text` whose byte is below 128, leaves a string object of
`String.Pos.Raw.set text ⟨n⟩ c`: the header, size, capacity and length words lie before the data
bytes, the size and the length are kept (`CertiLean.Runtime.StringSet.length_set`), the data
bytes are those of `text` with the byte `n` replaced
(`CertiLean.Runtime.StringSet.stringRuntimeBytes_set`), and the terminator lies after them. -/
theorem stringRep_store {memory stored : Memory.State} {block : Block} {text : String} {n : Nat}
    {b : UInt8} {c : Char} (holds : stringRep.holds memory text (.pointer block Offset.zero))
    (storedEquation : memory.store .int8Unsigned block ((stringDataOffset + n : Nat) : Int)
      (.int c.val) = some stored)
    (below : n < text.utf8ByteSize) (byte : (stringRuntimeBytes text)[n]? = some b)
    (ascii : b.toNat < 128) (small : c.val.toNat < 128) :
    stringRep.holds stored (String.Pos.Raw.set text ⟨n⟩ c) (.pointer block Offset.zero) := by
  obtain ⟨block', same, fits, header, size, ⟨capacity, capacityRead, room⟩, lengthRead, data,
    terminator⟩ := holds
  obtain rfl : block = block' := by simpa using same
  have bytes := CertiLean.Runtime.StringSet.stringRuntimeBytes_set text c small below byte ascii
  have sizes : (String.Pos.Raw.set text ⟨n⟩ c).utf8ByteSize = text.utf8ByteSize := by
    simpa using congrArg List.length bytes
  have data' : (String.Pos.Raw.set text ⟨n⟩ c).toByteArray.data.toList =
      text.toByteArray.data.toList.set n c.toUInt8 := by
    have shorter : n < text.toByteArray.data.toList.length := by
      simpa [← String.size_toByteArray] using below
    simp only [stringRuntimeBytes] at bytes
    rw [List.set_append_left _ _ shorter] at bytes
    exact List.append_cancel_right bytes
  have before : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ ((stringDataOffset + n : Nat) : Int) →
        stored.load chunk block offset = memory.load chunk block offset :=
    fun _ _ le => Memory.State.load_store_other_same_block storedEquation (.inr le)
  have header' : ∀ chunk (offset : Int), offset + 8 ≤ (stringDataOffset : Int) →
      Memory.chunkSize chunk ≤ 8 → stored.load chunk block offset = memory.load chunk block offset :=
    fun chunk offset le sized => before chunk offset (by simp only [Int.ofNat_eq_natCast]; omega)
  refine ⟨block, rfl, by rw [sizes]; exact fits, ?_, ?_, ⟨capacity, ?_, by rw [sizes]; exact room⟩,
    ?_, ?_, ?_⟩
  · rw [header' .int32 4 (by unfold stringDataOffset; omega) (by decide)]
    exact header
  · rw [header' .int64 8 (by unfold stringDataOffset; omega) (by decide), sizes]
    exact size
  · rw [header' .int64 16 (by unfold stringDataOffset; omega) (by decide)]
    exact capacityRead
  · rw [header' .int64 24 (by unfold stringDataOffset; omega) (by decide),
      CertiLean.Runtime.StringSet.length_set]
    exact lengthRead
  · have stored' : memory.store .int8Unsigned block ((stringDataOffset : Int) + (n : Int))
        (.int c.val) = some stored := by
      simpa only [Int.natCast_add] using storedEquation
    rw [sizes, Memory.State.loadBytes_store_of_inside stored'
      (Memory.encode_int8Unsigned_char c) data (by omega)]
    simp only [String.toUTF8_eq_toByteArray, data', Memory.injectBytes, List.map_set]
  · rw [sizes, Memory.State.load_store_other_same_block storedEquation (.inl (by
      simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))]
    exact terminator

namespace StringUtf8Set

variable {memory finalMemory : Memory.State} {result : Value}

/-- **A call represents the string of `String.Pos.Raw.set`.** If the string argument represents
`text` and the position `n` is below `2 ^ 63`, the result of a call is the argument and
represents `String.Pos.Raw.set text ⟨n⟩ c` in the final memory: at or past the end that string is
`text` (`CertiLean.Runtime.StringSet.set_of_le`) and the memory is kept, and before it the call
is the byte store of `stringRep_store`. -/
theorem result_rep {x : Value} {text : String} {n : Nat} {c : Char}
    (call : StringUtf8Set [x, .long (taggedWord n), .int c.val] memory result finalMemory)
    (holds : stringRep.holds memory text x) (small : n < Source.Model.bound) :
    result = x ∧ stringRep.holds finalMemory (String.Pos.Raw.set text ⟨n⟩ c) result := by
  obtain ⟨x', text', n', c', same, holds', small', resultEq, branch⟩ := call
  obtain ⟨xEq, tag, code⟩ : x = x' ∧ taggedWord n = taggedWord n' ∧ c.val = c'.val := by
    simpa using same
  subst xEq resultEq
  obtain rfl := taggedWord_injective small small' tag
  obtain rfl : c = c' := Char.ext code
  obtain rfl := stringRep.functional memory text text' _ holds holds'
  refine ⟨rfl, ?_⟩
  rcases branch with ⟨le, rfl⟩ | ⟨block, b, rfl, -, below, byte, ascii, small, stored⟩
  · rw [CertiLean.Runtime.StringSet.set_of_le text c le]
    exact holds
  · exact stringRep_store holds stored below byte ascii small

/-- **The memory effect of a call**: the final memory is the memory, or the memory after one byte
store of a code point into the block of the first argument. -/
theorem memory_cases {arguments : List Value}
    (call : StringUtf8Set arguments memory result finalMemory) :
    finalMemory = memory ∨ ∃ block offset c, arguments.head? = some (.pointer block Offset.zero) ∧
      memory.store .int8Unsigned block offset (.int c) = some finalMemory := by
  obtain ⟨_, _, _, c, rfl, -, -, -, ⟨-, rfl⟩ | ⟨block, -, rfl, -, -, -, -, -, stored⟩⟩ := call
  · exact .inl rfl
  · exact .inr ⟨block, _, c.val, rfl, stored⟩

end StringUtf8Set

/-- A model implementation of `lean_string_utf8_set`: on a pointer, a word `w` and a 32-bit word
`cv`, it reads the size word (`m_size`, at offset 8); at an unboxed position `w / 2` at or past
`m_size - 1` the result is the pointer and the memory is kept; before it, it reads `m_rc` (at
offset 0) and the byte at the position, and when `m_rc` is 1 and the byte and `cv` are below 128
it stores the byte `cv` there and returns the pointer. -/
def stringUtf8SetModel (memory : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer block offset, .long w, .int cv] =>
      match memory.load .int64 block 8 with
      | some (.long size) =>
          if size.toNat - 1 ≤ w.toNat / 2 then some (.pointer block offset, memory)
          else
            match memory.load .int32 block 0,
                memory.loadBytes block ((stringDataOffset + w.toNat / 2 : Nat) : Int) 1 with
            | some (.int count), some [.byte byte] =>
                if count = Word32.one ∧ byte.toNat < 128 ∧ cv.toNat < 128 then
                  (memory.store .int8Unsigned block ((stringDataOffset + w.toNat / 2 : Nat) : Int)
                    (.int cv)).map fun stored => (.pointer block offset, stored)
                else none
            | _, _ => none
      | _ => none
  | _ => none

/-- **NON-VACUITY of `StringUtf8Set`.** On every string object of `text` at `block`, at every
position `n < 2 ^ 63` and character `c` such that, when `n` is before the end of `text`, the
object is exclusive (`m_rc = 1`), `c` and the byte at `n` are below 128 and that byte is
writable, the model implementation `stringUtf8SetModel` returns a result and a final memory, and
the rule admits them. -/
theorem stringUtf8Set_model {memory : Memory.State} {block : Block} {text : String} {n : Nat}
    {c : Char} (holds : stringRep.holds memory text (.pointer block Offset.zero))
    (small : n < Source.Model.bound)
    (inPlace : n < text.utf8ByteSize →
      memory.load .int32 block 0 = some (.int Word32.one) ∧ c.val.toNat < 128 ∧
      (∀ b, (stringRuntimeBytes text)[n]? = some b → b.toNat < 128) ∧
      memory.validAccess .int8Unsigned block ((stringDataOffset + n : Nat) : Int) .writable =
        true) :
    ∃ result finalMemory,
      stringUtf8SetModel memory [.pointer block Offset.zero, .long (taggedWord n), .int c.val] =
          some (result, finalMemory) ∧
        StringUtf8Set [.pointer block Offset.zero, .long (taggedWord n), .int c.val] memory result
          finalMemory := by
  have holds' := holds
  obtain ⟨block', same, fits, -, size, -, -, data, -⟩ := holds'
  obtain rfl : block = block' := by simpa using same
  have count : (UInt64.ofNat (text.utf8ByteSize + 1)).toNat - 1 = text.utf8ByteSize := by
    unfold stringDataOffset at fits
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    omega
  have unbox : (taggedWord n).toNat / 2 = n := by
    rw [MpzGhost.taggedWord_toNat small]
    omega
  by_cases below : n < text.utf8ByteSize
  · obtain ⟨exclusive, smallC, ascii, writable⟩ := inPlace below
    have shorter : n < (stringRuntimeBytes text).length := by
      rw [stringRuntimeBytes_length]
      omega
    have byte := List.getElem?_eq_getElem shorter
    have asciiByte := ascii _ byte
    have read : memory.loadBytes block ((stringDataOffset + n : Nat) : Int) 1 =
        some [.byte (stringRuntimeBytes text)[n]] := by
      have sub := Memory.State.loadBytes_of_loadBytes_sub (skip := n) (count := 1) data
        (by omega)
      simp only [Int.natCast_add, Int.natCast_one] at sub ⊢
      rw [sub]
      have inner : n < text.toByteArray.data.toList.length := by
        simpa [← String.size_toByteArray] using below
      have inner' : n < (Memory.injectBytes text.toUTF8.data.toList).length := by
        simpa only [Memory.injectBytes, List.length_map, String.toUTF8_eq_toByteArray] using inner
      rw [List.drop_eq_getElem_cons inner']
      simp [Memory.injectBytes, stringRuntimeBytes, List.getElem_append_left inner]
    obtain ⟨stored, storedEquation⟩ : ∃ stored, memory.store .int8Unsigned block
        ((stringDataOffset + n : Nat) : Int) (.int c.val) = some stored := by
      simp only [Memory.State.store, writable, ↓reduceIte, Option.some.injEq, exists_eq']
    refine ⟨.pointer block Offset.zero, stored, ?_, .pointer block Offset.zero, text, n, c, rfl,
      holds, small, rfl, .inr ⟨block, _, rfl, exclusive, below, byte, asciiByte, smallC,
        storedEquation⟩⟩
    have notPast : ¬ text.utf8ByteSize ≤ n := by omega
    simp only [stringUtf8SetModel, size, count, unbox, notPast, ↓reduceIte, exclusive, read,
      asciiByte, smallC, and_self, storedEquation, Option.map_some]
  · refine ⟨.pointer block Offset.zero, memory, ?_, .pointer block Offset.zero, text, n, c, rfl,
      holds, small, rfl, .inl ⟨by omega, rfl⟩⟩
    have past : text.utf8ByteSize ≤ n := by omega
    simp only [stringUtf8SetModel, size, count, unbox, past, ↓reduceIte]

/-! The contract row of `lean_string_utf8_set`: the entry `stringUtf8SetEntry`, met by
`stringUtf8SetModel` (`stringUtf8Set_model`), for `String.Pos.Raw.set`. -/
attribute [contract_row "lean_string_utf8_set" StringUtf8Set.call String.Pos.Raw.set]
  stringUtf8SetEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
