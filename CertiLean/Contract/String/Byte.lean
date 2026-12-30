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
# The contracts of the string reads at a byte position

Four inline functions of `lean.h` read a string at a byte position without a bounds check.
`String.getUTF8Byte` is the extern `lean_string_get_byte_fast` (lean.h:1534), which returns
`lean_string_cstr(s)[lean_unbox(i)]`, the byte at the unboxed index of the string's data.
`String.decodeChar` is the extern `lean_string_utf8_get_fast` (lean.h:1527), which returns that
byte when it is below `0x80` and otherwise the result of `lean_string_utf8_get_fast_cold`,
compiled C++ of the runtime that decodes the UTF-8 sequence starting there; `String.Pos.Raw.get'`
is the same extern. `String.Pos.next` is
the extern `lean_string_utf8_next_fast` (lean.h:1545), which returns `lean_box(i + 1)` when the
byte at `i` is below `0x80` and otherwise the result of `lean_string_utf8_next_fast_cold`,
compiled C++ of the runtime that adds the length of the UTF-8 sequence that the leading byte
announces. `String.Pos.Raw.atEnd` is the extern `lean_string_utf8_at_end` (lean.h:1555), which
returns whether the position is not a scalar or its unboxed value is at least
`lean_string_size(s) - 1`, the UTF-8 size. This module states all four as one family of
contracts, in the style of `Contract.Entry`:

* `StringRead read`: on a string object (`Source.Claim.stringObjectRep`) of a string `text` and the
  scalar object `lean_box(n)` of a position `n < 2 ^ 63` where `read text n` is defined, the call
  returns `read text n` and leaves the memory unchanged.
* `stringReadEntry symbol resultType read`: the entry
  `resultType symbol(lean_object *, lean_object *)` with that rule (the rule reads no MPZ object,
  so it ignores the ghost).
* `StringRead.result_eq`, `StringRead.det`, `StringRead.memory_eq`: the result of every rule of
  the family is the reading of the string of the object at the position, so the rule is
  deterministic; it has no memory effect.
* `stringTextModel`, `stringTextModel_of_holds`: the string of a string object as an
  implementation reads it, the size word and the data bytes of the object decoded as UTF-8
  (`String.fromUTF8?`), which is the string of every string object.
* `stringReadModel read`, `stringRead_model`: an implementation that meets every rule of the
  family, which applies `read` to the string of the object (`stringTextModel`) at the unboxed
  position.
* `stringByteRead`, `stringGetByteEntry`: the member of `lean_string_get_byte_fast`, the byte
  `text.getUTF8Byte ⟨n⟩ _` as a `uint8_t` at a position before the end
  (`stringByteRead_of_lt`).
* `stringCharRead`, `stringDecodeCharEntry`: the member of `lean_string_utf8_get_fast`, the code
  point of `text.decodeChar n _` as a `uint32_t` at a position where `ByteArray.utf8DecodeChar?`
  decodes a character (`stringCharRead_of_isSome`), and at a valid raw position `n` before the end
  the code point of `String.Pos.Raw.get' text ⟨n⟩ _` (`stringCharRead_of_get'`, through
  `decode_offset`: `ByteArray.utf8DecodeChar?` at the byte index of a position other than the end
  decodes the character `String.Pos.get` there, and `raw_ne_endPos`).
* `stringNextFastRead`, `stringNextFastEntry`: the member of `lean_string_utf8_next_fast`, the
  scalar object of `n` plus the UTF-8 size of the character that `ByteArray.utf8DecodeChar?`
  decodes at `n`, when it is below `2 ^ 63`; at the byte index of a position `pos` other than the
  end this is the byte index of `pos.next _` (`stringNextFastRead_of_next`), and at a valid raw
  position `n` before the end that of `String.Pos.Raw.next' text ⟨n⟩ _`
  (`stringNextFastRead_of_next'`, through `rawGet_offset`: `String.Pos.Raw.get` at the byte index
  of a position other than the end is the character `String.Pos.get` there).
* `stringAtEndRead`, `stringAtEndEntry`: the member of `lean_string_utf8_at_end`, the `Bool`
  `String.Pos.Raw.atEnd text ⟨n⟩` as a `uint8_t` at every position.

The member of `lean_string_utf8_get` (`String.Pos.Raw.get`) is `stringUtf8GetRead`
(`Contract.String.Get`); those of `lean_string_utf8_next` and `lean_string_utf8_prev`
(`String.Pos.Raw.next`, `String.Pos.Raw.prev`) are `stringPositionRead op`
(`Contract.String.Position`).

## Not covered

The positions where `read` is undefined are outside the contracts: the rule admits no call
there. For `lean_string_get_byte_fast` these are the positions at or past the end (the C code
reads the terminator or past the object there; `String.getUTF8Byte` takes a proof that the
position is before the end, so no compiled call reaches them); for `lean_string_utf8_get_fast`,
the positions where no character is decoded (`String.decodeChar` takes a proof that one is;
`String.Pos.Raw.get'` takes only a proof that the position is not the end, so its call step asks
for a valid position: a position inside a character has no step);
for `lean_string_utf8_next_fast`, the same positions (the end and the positions inside a
character: `String.Pos.next` takes a position and a proof that it is not the end) and the
results of `2 ^ 63` or more. A position that is not a scalar object (a `Nat` of `2 ^ 63` or
more) is outside all four, also for `lean_string_utf8_at_end`, which returns 1 there.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep taggedWord_injective)

/--
The calls of a C function `T f(b_lean_obj_arg s, b_lean_obj_arg i)` that reads a string at a
byte position, with the reading `read`, that the contract admits: the first argument is a string
object of `text` (`stringObjectRep`), the second the scalar object `lean_box(n)` of a position
`n < 2 ^ 63`, and `read text n` is the result. The memory is unchanged.
-/
def StringRead (read : String → Nat → Option Value) (arguments : List Value)
    (memory : Memory.State) (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ (x : Value) (text : String) (n : Nat), arguments = [x, .long (taggedWord n)] ∧
    stringObjectRep.holds memory text x ∧ n < Source.Model.bound ∧ read text n = some result ∧
    finalMemory = memory

/-- The registry entry of `resultType symbol(lean_object *, lean_object *)`, with the rule
`StringRead read` at every ghost. -/
def stringReadEntry (symbol : String) (resultType : Clight.CType)
    (read : String → Nat → Option Value) : Entry where
  spec :=
    ⟨symbol,
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      resultType⟩
  rule _ := StringRead read

/-- The reading of `lean_string_get_byte_fast`: the byte `text.getUTF8Byte ⟨n⟩ _` as an `int`
at a position before the end, nothing elsewhere. -/
def stringByteRead (text : String) (n : Nat) : Option Value :=
  if before : (⟨n⟩ : String.Pos.Raw) < text.rawEndPos then
    some (.int (text.getUTF8Byte ⟨n⟩ before).toUInt32)
  else none

/-- The reading of `lean_string_utf8_get_fast`: the code point of the character that
`ByteArray.utf8DecodeChar?` decodes at the position, nothing where it decodes none. -/
def stringCharRead (text : String) (n : Nat) : Option Value :=
  (text.toByteArray.utf8DecodeChar? n).map fun c => .int c.val

/-- The registry entry of `lean_string_get_byte_fast`, the C function of `String.getUTF8Byte`. -/
def stringGetByteEntry : Entry :=
  stringReadEntry "lean_string_get_byte_fast" ScalarClight.uint8Type stringByteRead

/-- The registry entry of `lean_string_utf8_get_fast`, the C function of `String.decodeChar`. -/
def stringDecodeCharEntry : Entry :=
  stringReadEntry "lean_string_utf8_get_fast" ScalarClight.uint32Type stringCharRead

/-- At a position before the end, the reading of `lean_string_get_byte_fast` is the byte
`text.getUTF8Byte ⟨n⟩ before`. -/
theorem stringByteRead_of_lt {text : String} {n : Nat}
    (before : (⟨n⟩ : String.Pos.Raw) < text.rawEndPos) :
    stringByteRead text n = some (.int (text.getUTF8Byte ⟨n⟩ before).toUInt32) :=
  dite_eq_left before

/-- At a position where a character is decoded, the reading of `lean_string_utf8_get_fast` is the
code point of `text.decodeChar n valid`. -/
theorem stringCharRead_of_isSome {text : String} {n : Nat}
    (valid : (text.toByteArray.utf8DecodeChar? n).isSome) :
    stringCharRead text n = some (.int (text.decodeChar n valid).val) :=
  (congrArg (Option.map fun c : Char => Value.int c.val) (Option.some_get valid)).symm

/-- The reading of `lean_string_utf8_next_fast`: the scalar object of `n` plus the UTF-8 size of
the character that `ByteArray.utf8DecodeChar?` decodes at `n`, when that is below `2 ^ 63`;
nothing where it decodes none or the sum is larger. -/
def stringNextFastRead (text : String) (n : Nat) : Option Value :=
  (text.toByteArray.utf8DecodeChar? n).bind fun c =>
    if n + c.utf8Size < Source.Model.bound then some (.long (taggedWord (n + c.utf8Size)))
    else none

/-- The reading of `lean_string_utf8_at_end`: the `Bool` `String.Pos.Raw.atEnd text ⟨n⟩` as an
`int`, at every position. -/
def stringAtEndRead (text : String) (n : Nat) : Option Value :=
  some (.int (String.Pos.Raw.atEnd text ⟨n⟩).toUInt8.toUInt32)

/-- The registry entry of `lean_string_utf8_next_fast`, the C function of `String.Pos.next`. -/
def stringNextFastEntry : Entry :=
  stringReadEntry "lean_string_utf8_next_fast"
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) stringNextFastRead

/-- The registry entry of `lean_string_utf8_at_end`, the C function of `String.Pos.Raw.atEnd`. -/
def stringAtEndEntry : Entry :=
  stringReadEntry "lean_string_utf8_at_end" ScalarClight.uint8Type stringAtEndRead

/-- At the byte index of a position `pos` other than the end, `ByteArray.utf8DecodeChar?`
decodes the character `pos.get ne`. -/
theorem decode_offset {text : String} (pos : text.Pos) (ne : pos ≠ text.endPos) :
    text.toByteArray.utf8DecodeChar? pos.offset.byteIdx = some (pos.get ne) := by
  have key : ∀ k valid, k = pos.offset.byteIdx →
      text.toByteArray.utf8DecodeChar? pos.offset.byteIdx =
        some (text.toByteArray.utf8DecodeChar k valid) := by
    rintro k valid rfl
    exact (Option.some_get valid).symm
  rw [String.Pos.get_eq_get_toSlice, String.Slice.Pos.get_eq_utf8DecodeChar]
  exact key _ _ (by simp)

/-- At the byte index of a position `pos` other than the end whose next position is below
`2 ^ 63`, the reading of `lean_string_utf8_next_fast` is the scalar object of the byte index of
`pos.next ne`: the character decoded there is `pos.get ne` (`decode_offset`), whose UTF-8 size is
the step (`String.Pos.byteIdx_offset_next`). -/
theorem stringNextFastRead_of_next {text : String} (pos : text.Pos) (ne : pos ≠ text.endPos)
    (fits : (pos.next ne).offset.byteIdx < Source.Model.bound) :
    stringNextFastRead text pos.offset.byteIdx =
      some (.long (taggedWord (pos.next ne).offset.byteIdx)) := by
  rw [String.Pos.byteIdx_offset_next] at fits ⊢
  simp only [stringNextFastRead, decode_offset pos ne, Option.bind_some, fits, ↓reduceIte]

/-- `String.Pos.Raw.utf8GetAux`, which walks the characters of a list from the byte index `i`,
returns the character `c` after the characters `l₁` at the byte index `i` plus their UTF-8
size. -/
theorem utf8GetAux_append_cons (l₁ l₂ : List Char) (c : Char) (i : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux (l₁ ++ c :: l₂) i
      ⟨i.byteIdx + (String.ofList l₁).utf8ByteSize⟩ = c := by
  induction l₁ generalizing i with
  | nil => simp [String.Pos.Raw.utf8GetAux]
  | cons a l ih =>
    have size : (String.ofList (a :: l)).utf8ByteSize =
        a.utf8Size + (String.ofList l).utf8ByteSize := by
      rw [show a :: l = [a] ++ l from rfl, String.ofList_append, String.utf8ByteSize_append]
      simp
    have pos := Char.utf8Size_pos a
    simp only [List.cons_append, String.Pos.Raw.utf8GetAux]
    rw [ite_eq_right fun h => by simp [String.Pos.Raw.ext_iff] at h; omega]
    have := ih (i + a)
    rw [show (i + a).byteIdx = i.byteIdx + a.utf8Size from rfl] at this
    rw [size, ← Nat.add_assoc]
    exact this

/-- At the byte index of a position `pos` other than the end, `String.Pos.Raw.get` is the
character `pos.get ne`: the string splits there into the characters before `pos`, that
character and the rest (`String.Pos.splits_next_right`). -/
theorem rawGet_offset {text : String} (pos : text.Pos) (ne : pos ≠ text.endPos) :
    String.Pos.Raw.get text pos.offset = pos.get ne := by
  obtain ⟨eq, off⟩ := pos.splits_next_right ne
  have list : text.toList = (text.sliceTo pos).copy.toList ++
      pos.get ne :: (text.sliceFrom (pos.next ne)).copy.toList := by
    rw [congrArg String.toList eq]; simp [String.toList_append]
  show String.Pos.Raw.utf8GetAux text.toList 0 pos.offset = _
  rw [list, off]
  have := utf8GetAux_append_cons (text.sliceTo pos).copy.toList
    (text.sliceFrom (pos.next ne)).copy.toList (pos.get ne) 0
  simpa [String.ofList_toList, String.Pos.Raw.ext_iff] using this

/-- The position of a valid byte index `n` of `text` before its end is not the end position. -/
theorem raw_ne_endPos {text : String} {n : Nat} (valid : (⟨n⟩ : String.Pos.Raw).IsValid text)
    (ne : ¬ String.Pos.Raw.atEnd text ⟨n⟩) : (⟨⟨n⟩, valid⟩ : text.Pos) ≠ text.endPos :=
  fun same => ne (by
    have := congrArg (fun pos : text.Pos => pos.offset.byteIdx) same
    simp [String.Pos.Raw.atEnd] at this ⊢
    omega)

/-- At a valid byte index `n` of `text` before its end whose next position
`String.Pos.Raw.next' text ⟨n⟩ ne` is below `2 ^ 63`, the reading of `lean_string_utf8_next_fast`
is the scalar object of the byte index of that position: it is the next position of the position
of `n` (`raw_ne_endPos`, `rawGet_offset`, `stringNextFastRead_of_next`). -/
theorem stringNextFastRead_of_next' {text : String} {n : Nat}
    (valid : (⟨n⟩ : String.Pos.Raw).IsValid text) (ne : ¬ String.Pos.Raw.atEnd text ⟨n⟩)
    (fits : (String.Pos.Raw.next' text ⟨n⟩ ne).byteIdx < Source.Model.bound) :
    stringNextFastRead text n =
      some (.long (taggedWord (String.Pos.Raw.next' text ⟨n⟩ ne).byteIdx)) := by
  have endNe := raw_ne_endPos valid ne
  have next : String.Pos.Raw.next' text ⟨n⟩ ne = ((⟨⟨n⟩, valid⟩ : text.Pos).next endNe).offset := by
    rw [String.Pos.offset_next, ← rawGet_offset _ endNe]
    rfl
  rw [next] at fits ⊢
  exact stringNextFastRead_of_next _ endNe fits

/-- At a valid byte index `n` of `text` before its end, the reading of `lean_string_utf8_get_fast`
is the code point of `String.Pos.Raw.get' text ⟨n⟩ ne`: the character decoded there is that of the
position of `n` (`decode_offset`), which `String.Pos.Raw.get` returns there (`rawGet_offset`). -/
theorem stringCharRead_of_get' {text : String} {n : Nat}
    (valid : (⟨n⟩ : String.Pos.Raw).IsValid text) (ne : ¬ String.Pos.Raw.atEnd text ⟨n⟩) :
    stringCharRead text n = some (.int (String.Pos.Raw.get' text ⟨n⟩ ne).val) := by
  have endNe := raw_ne_endPos valid ne
  have decoded : text.toByteArray.utf8DecodeChar? n = some (String.Pos.Raw.get text ⟨n⟩) :=
    (decode_offset _ endNe).trans (congrArg some (rawGet_offset _ endNe).symm)
  exact congrArg (Option.map fun c : Char => Value.int c.val) decoded

namespace StringRead

variable {read : String → Nat → Option Value} {arguments : List Value}
  {memory finalMemory finalMemory' : Memory.State} {result result' : Value}

/-- The result is the reading of the string of the object at the position of the scalar object
(a string object determines its string, `stringObjectRep.functional`). -/
theorem result_eq {x : Value} {text : String} {n : Nat}
    (call : StringRead read [x, .long (taggedWord n)] memory result finalMemory)
    (holds : stringObjectRep.holds memory text x) (small : n < Source.Model.bound) :
    read text n = some result := by
  obtain ⟨x', other, n', same, otherHolds, small', reads, -⟩ := call
  obtain ⟨rfl, word⟩ : x' = x ∧ taggedWord n' = taggedWord n := by simpa [eq_comm] using same
  obtain rfl := taggedWord_injective small' small word
  obtain rfl := stringObjectRep.functional memory other text x' otherHolds holds
  exact reads

/-- The rule has no memory effect. -/
theorem memory_eq (call : StringRead read arguments memory result finalMemory) :
    finalMemory = memory := by
  obtain ⟨-, -, -, -, -, -, -, same⟩ := call
  exact same

/-- The rule is deterministic: the arguments and the memory fix the result (`result_eq`) and the
final memory (`memory_eq`). -/
theorem det (call : StringRead read arguments memory result finalMemory)
    (call' : StringRead read arguments memory result' finalMemory') :
    result = result' ∧ finalMemory = finalMemory' := by
  obtain ⟨x, text, n, rfl, holds, small, reads, final⟩ := call
  exact ⟨Option.some.inj (reads.symm.trans (result_eq call' holds small)),
    final.trans (memory_eq call').symm⟩

end StringRead

/-- The string of the string object at `block` as a model implementation reads it: the size word
`m_size` at offset 8 of the block and the `m_size - 1` data bytes from offset `stringDataOffset`,
decoded as UTF-8 (`String.fromUTF8?`). -/
def stringTextModel (memory : Memory.State) (block : Block) : Option String :=
  match memory.load .int64 block 8 with
  | some (.long size) =>
      match memory.loadBytes block (stringDataOffset : Int) ((size.toNat - 1 : Nat) : Int) with
      | some cells =>
          match Memory.projectBytes cells with
          | some bytes => String.fromUTF8? ⟨bytes.toArray⟩
          | none => none
      | none => none
  | _ => none

/-- On a string object of `text` (`stringObjectRep`), `stringTextModel` reads `text`. -/
theorem stringTextModel_of_holds {memory : Memory.State} {block : Block} {text : String}
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero)) :
    stringTextModel memory block = some text := by
  obtain ⟨block', same, bounded, -, size, -, -, data, -⟩ := holds
  simp only [Value.pointer.injEq, and_true] at same
  subst same
  have count : (UInt64.ofNat (text.utf8ByteSize + 1)).toNat - 1 = text.utf8ByteSize := by
    unfold stringDataOffset at bounded
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    omega
  simp only [stringTextModel, size, count, data, Memory.projectBytes_injectBytes]
  have valid : ByteArray.IsValidUTF8 ⟨text.toUTF8.data.toList.toArray⟩ := by
    simpa using text.isValidUTF8
  simp only [String.fromUTF8?, valid, ↓reduceDIte]
  rfl

/--
A model implementation of a reading `read` of strings. On a pointer and a word it reads the string
of the object (`stringTextModel`) and returns `read` of that string at the unboxed word
(`lean_unbox`, the word divided by 2).
-/
def stringReadModel (read : String → Nat → Option Value) (memory : Memory.State) :
    List Value → Option Value
  | [.pointer block _, .long position] =>
      (stringTextModel memory block).bind fun text => read text (position.toNat / 2)
  | _ => none

/-- **NON-VACUITY of `StringRead`.** On every string object and every scalar position where
`read` is defined, the model implementation `stringReadModel read` returns a result, and the rule
admits that result with the memory unchanged (instances: `stringByteRead_of_lt`,
`stringCharRead_of_isSome`, `stringNextFastRead_of_next`, `stringNextFastRead_of_next'`,
`stringAtEndRead`,
`stringUtf8GetRead_of_position`, `stringPositionRead_of_position`). -/
theorem stringRead_model (read : String → Nat → Option Value) {memory : Memory.State}
    {x : Value} {text : String} {n : Nat} {result : Value}
    (holds : stringObjectRep.holds memory text x) (small : n < Source.Model.bound)
    (reads : read text n = some result) :
    ∃ result, stringReadModel read memory [x, .long (taggedWord n)] = some result ∧
      StringRead read [x, .long (taggedWord n)] memory result memory := by
  refine ⟨result, ?_, x, text, n, rfl, holds, small, reads, rfl⟩
  obtain ⟨block, rfl, -⟩ := id holds
  have unbox : (taggedWord n).toNat / 2 = n := by
    rw [MpzGhost.taggedWord_toNat small]
    omega
  simp only [stringReadModel, stringTextModel_of_holds holds, Option.bind_some, unbox]
  exact reads

/-! The contract rows of `lean_string_get_byte_fast`, `lean_string_utf8_get_fast`,
`lean_string_utf8_next_fast` and `lean_string_utf8_at_end`: the entries `stringGetByteEntry`,
`stringDecodeCharEntry`, `stringNextFastEntry` and `stringAtEndEntry`, met by `stringReadModel`
(`stringRead_model`), for `String.getUTF8Byte` with `String.Internal.getUTF8Byte`,
`String.decodeChar` with `String.Pos.Raw.get'`, `String.Pos.next` with `String.Pos.Raw.next'` and
`String.Pos.Raw.atEnd` with `String.Internal.atEnd` (one C function for each pair). -/
attribute [contract_row "lean_string_get_byte_fast" stringRead_model String.getUTF8Byte
  String.Internal.getUTF8Byte] stringGetByteEntry

attribute [contract_row "lean_string_utf8_get_fast" stringRead_model String.decodeChar
  String.Pos.Raw.get'] stringDecodeCharEntry

attribute [contract_row "lean_string_utf8_next_fast" stringRead_model String.Pos.next
  String.Pos.Raw.next'] stringNextFastEntry

attribute [contract_row "lean_string_utf8_at_end" stringRead_model String.Pos.Raw.atEnd
  String.Internal.atEnd] stringAtEndEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
