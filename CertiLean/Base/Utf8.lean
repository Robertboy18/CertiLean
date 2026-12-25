/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# String comparisons by UTF-8 bytes

The header facts of the LP64 configuration (`EndToEnd.lp64Header_eq` and its neighbours) are
kernel evaluations. Checked by conversion, `String.decEq` on two
equal literals, `String.toList` (the well-founded UTF-8 decoder `ByteArray.utf8Decode?.go`) and
`String.startsWith` (the well-founded `memcmpStr.go`) are slow or stuck, while a decision on two
lists of bytes is fast. This module gives the byte forms that the lowering uses instead:

* `decEq`, the decidable equality of strings by their bytes, with `decEq_eq` (it is
  `instDecidableEqString`): a section that makes it a local instance and disables
  `String.instLinearOrderPackage` decides `s = t`, `s == t`,
  `List.contains`, `List.eraseDups` and the literal patterns of a `match` on strings by bytes, with
  the text of the definition unchanged; `beq_eq` rewrites its boolean equality to the default one;
* `codes`, the code points of a UTF-8 byte list, structural on the list, with `codes_bytes`
  (the code points of `String.toList`);
* `startsWith`, the prefix test on bytes, with `startsWith_eq` (it is `String.startsWith`: the
  encoding is prefix-free, `codes.go_flatMap`);
* `contains_map_bytes` (`List.contains` on the bytes of strings, by `List.instBEq` of `instBEqOfDecidableEq`, is
  `List.contains` on the strings) and `selectByBytes`, the selection from a table by the byte lists of its keys, with
  `selectByBytes_map` (at the bytes of the keys it is the filter by the strings);
* `utf8_bytes% "s"`, the UTF-8 bytes of a string literal as a list literal, which the macro computes
  when the term is elaborated (`bytes "s"` is it by evaluation).
-/

namespace CertiLean.EmitC.Utf8

/-- The UTF-8 bytes of a string. -/
def bytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

/-- `utf8_bytes% "s"` is the list of the UTF-8 bytes of the string literal `"s"`, as `UInt8` numerals: the macro
computes `String.toUTF8` when the term is elaborated, so the term is a list literal (`[]` for `""`), and
`bytes "s"` is that list by evaluation (`decide`). -/
syntax (name := bytesLiteral) "utf8_bytes% " str : term

macro_rules
  | `(utf8_bytes% $literal:str) => do
    let bytes ← literal.getString.toUTF8.data.toList.mapM fun byte =>
      `(($(Lean.Syntax.mkNumLit (toString byte.toNat)) : UInt8))
    `([$(bytes.toArray),*])

/-- Two strings are equal exactly when their UTF-8 bytes are. -/
theorem bytes_inj {s t : String} : bytes s = bytes t ↔ s = t := by
  constructor
  · intro equality
    exact String.toByteArray_inj.mp (congrArg (fun bytes => ByteArray.mk (Array.mk bytes)) equality)
  · intro equality
    rw [equality]

/-- Compare the bytes one at a time, stopping at the first differing byte.
The kernel reduces one list recursor per pair without constructing a decision per tail. -/
noncomputable def equalBytes : List UInt8 → List UInt8 → Bool :=
  List.rec (motive := fun _ => List UInt8 → Bool)
    (fun ys => ys.casesOn true (fun _ _ => false))
    (fun x _ next ys => ys.casesOn false (fun y rest => x.toNat == y.toNat && next rest))

/-- The comparison succeeds exactly for equal lists. -/
theorem equalBytes_iff (xs ys : List UInt8) : equalBytes xs ys = true ↔ xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [equalBytes, UInt8.toNat_inj]

/-- The original decision for compiled code. -/
def decideBytes (xs ys : List UInt8) : Bool := decide (xs = ys)

/-- Compiled code uses the ordinary boolean comparison of byte lists. -/
@[csimp] theorem equalBytes_eq : equalBytes = decideBytes := by
  funext xs ys
  rw [Bool.eq_iff_iff, equalBytes_iff, decideBytes, decide_eq_true_eq]

/-- The decidable equality of strings by their UTF-8 bytes. -/
@[instance_reducible]
def decEq : DecidableEq String := fun s t =>
  decidable_of_iff (equalBytes (bytes s) (bytes t) = true)
    ((equalBytes_iff _ _).trans bytes_inj)

/-- The byte comparison `decEq` is the decidable equality `instDecidableEqString` of strings. -/
theorem decEq_eq : decEq = instDecidableEqString := by
  funext s t
  exact Subsingleton.elim _ _

/-- The boolean equality derived from `decEq` agrees with the one derived from `instDecidableEqString`.
The default `BEq String` comes from `String.instLinearOrderPackage`, and unfolds to the latter. -/
theorem beq_eq : @instBEqOfDecidableEq String decEq = instBEqOfDecidableEq := by
  rw [decEq_eq]

/-- The decoder state after a leading byte: `pending` more continuation bytes of the code point
whose high bits are `code`, then the next code point. -/
def codes.go : Nat → Nat → List UInt8 → List Nat
  | _, _, [] => []
  | 0, _, byte :: rest =>
      if byte.toNat < 0x80 then
        byte.toNat :: codes.go 0 0 rest
      else if byte.toNat < 0xe0 then
        codes.go 1 (byte.toNat % 0x20) rest
      else if byte.toNat < 0xf0 then
        codes.go 2 (byte.toNat % 0x10) rest
      else
        codes.go 3 (byte.toNat % 0x08) rest
  | 1, code, byte :: rest =>
      (code * 0x40 + byte.toNat % 0x40) :: codes.go 0 0 rest
  | pending + 2, code, byte :: rest =>
      codes.go (pending + 1) (code * 0x40 + byte.toNat % 0x40) rest
termination_by structural _ _ bytes => bytes

/-- The code points of a UTF-8 byte list: one leading byte (below `0x80`, `0xe0`, `0xf0` or not)
and zero to three continuation bytes of six bits each per code point, structural on the list. -/
def codes (bytes : List UInt8) : List Nat :=
  codes.go 0 0 bytes

/-- `codes.go` decodes the UTF-8 encoding of one character to its code point. -/
theorem codes.go_utf8EncodeChar (character : Char) (rest : List UInt8) :
    codes.go 0 0 (String.utf8EncodeChar character ++ rest) =
      character.toNat :: codes.go 0 0 rest := by
  have bound : character.val.toNat < 0x110000 := by
    have valid := character.valid
    have toNat_eq : character.toNat = character.val.toNat := rfl
    simp [UInt32.isValidChar, Nat.isValidChar] at valid
    omega
  show _ = character.val.toNat :: _
  unfold String.utf8EncodeChar
  dsimp only
  split
  · simp only [List.cons_append, List.nil_append, codes.go, UInt8.toNat_ofNat']
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  · split
    · simp only [List.cons_append, List.nil_append, codes.go, UInt8.toNat_ofNat']
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
    · split
      · simp only [List.cons_append, List.nil_append, codes.go, UInt8.toNat_ofNat']
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        omega
      · simp only [List.cons_append, List.nil_append, codes.go, UInt8.toNat_ofNat']
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        omega

/-- `codes.go` decodes the UTF-8 encodings of a list of characters followed by any bytes to the code points of the
characters followed by the decoding of those bytes. -/
theorem codes.go_flatMap (characters : List Char) (rest : List UInt8) :
    codes.go 0 0 (characters.flatMap String.utf8EncodeChar ++ rest) =
      characters.map Char.toNat ++ codes.go 0 0 rest := by
  induction characters with
  | nil => simp only [List.flatMap_nil, List.nil_append, List.map_nil]
  | cons character characters inductionHypothesis =>
      rw [List.flatMap_cons, List.append_assoc, codes.go_utf8EncodeChar, inductionHypothesis, List.map_cons,
        List.cons_append]

/-- The bytes of a string are the UTF-8 encodings of its characters. -/
theorem bytes_eq_flatMap (s : String) :
    bytes s = s.toList.flatMap String.utf8EncodeChar := by
  rw [bytes, ← String.utf8Encode_toList, List.utf8Encode]

/-- `codes` decodes the bytes of a string to the code points of its characters. -/
theorem codes_bytes (s : String) : codes (bytes s) = s.toList.map Char.toNat := by
  simpa [codes, bytes_eq_flatMap, codes.go] using codes.go_flatMap s.toList []

/-- Whether `pattern` is a prefix of `s`, by their UTF-8 bytes: the first bytes of `s`, as many as `pattern` has, are
the bytes of `pattern` (the decidable equality of byte lists, without a `BEq` instance). -/
def startsWith (s pattern : String) : Bool :=
  decide ((bytes s).take (bytes pattern).length = bytes pattern)

/-- The byte prefix test `startsWith` is `String.startsWith`. UTF-8 is prefix-free: when the bytes of `pattern`
followed by `rest` are the bytes of `s`, decoding them gives the code points of `pattern` followed by those of
`rest` (`codes.go_flatMap`), so the characters of `pattern` are a prefix of those of `s`. -/
@[simp]
theorem startsWith_eq (s pattern : String) : startsWith s pattern = s.startsWith pattern := by
  apply Bool.eq_iff_iff.mpr
  rw [startsWith, decide_eq_true_iff, eq_comm, ← List.prefix_iff_eq_take, String.startsWith_string_iff]
  constructor
  · rintro ⟨rest, equality⟩
    have decoded := congrArg codes equality
    rw [codes_bytes, codes, bytes_eq_flatMap, codes.go_flatMap] at decoded
    exact (List.prefix_map_iff_of_injective fun _ _ => Char.toNat_inj.mp).mp ⟨_, decoded⟩
  · rintro ⟨rest, equality⟩
    exact ⟨rest.flatMap String.utf8EncodeChar, by rw [bytes_eq_flatMap, bytes_eq_flatMap, ← equality,
      List.flatMap_append]⟩

section

attribute [-instance] String.instLinearOrderPackage

/-- The bytes of the strings of a list contain the bytes of `s` exactly when the list contains `s` (`bytes_inj`).
The byte lists are compared by `List.instBEq` of `instBEqOfDecidableEq` of `instDecidableEqUInt8`: `BEq (List UInt8)`
elaborates to `BEq UInt8` of the order package of `UInt8` (`Std.PreorderPackage.toBEq`), whose definitions the kernel
would unfold as well. -/
theorem contains_map_bytes (strings : List String) (s : String) :
    @List.contains _ (@List.instBEq _ instBEqOfDecidableEq) (strings.map bytes) (bytes s) = strings.contains s := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨string, member, equality⟩
    exact bytes_inj.mp equality ▸ member
  · intro member
    exact ⟨s, member, rfl⟩

/-- Header names often share a long prefix. Compare the lengths once per pair
before walking the bytes. The kernel shares each length across the table. -/
noncomputable def hasBytes (names : List (List UInt8)) (key : List UInt8) : Bool :=
  names.any fun name => name.length == key.length && equalBytes key name

/-- List membership with the same byte comparison as `contains_map_bytes`. -/
@[inline] def containsBytes : List (List UInt8) → List UInt8 → Bool :=
  @List.contains _ (@List.instBEq _ instBEqOfDecidableEq)

/-- The length test preserves membership. Compiled code keeps the usual lookup. -/
@[csimp] theorem hasBytes_eq : hasBytes = containsBytes := by
  funext names key
  apply Bool.eq_iff_iff.mpr
  simp [hasBytes, containsBytes, equalBytes_iff]

/-- The entries of `table` whose key, the byte list of `keys` at the same position, `declared` contains and
`defined` does not (by `hasBytes`): a selection from a table by byte lists, where
`keys` can be the pre-encoded bytes of the keys of the table (`utf8_bytes_of%`), so that
only the bytes of `declared` and `defined` are encoded when it is evaluated. -/
def selectByBytes {α : Type} (keys : List (List UInt8)) (table : List α)
    (declared defined : List (List UInt8)) : List α :=
  ((keys.zip table).filter fun pair =>
    hasBytes declared pair.1 && !hasBytes defined pair.1).map (·.2)

/-- `selectByBytes` at the bytes of the keys of `table` and of the strings `declared` and `defined` is the filter of
`table` by the strings (`contains_map_bytes`). -/
theorem selectByBytes_map {α : Type} (key : α → String) (table : List α) (declared defined : List String) :
    selectByBytes (table.map fun entry => bytes (key entry)) table (declared.map bytes) (defined.map bytes) =
      table.filter fun entry => declared.contains (key entry) && !defined.contains (key entry) := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    simp only [selectByBytes, List.map_cons, List.zip_cons_cons, List.filter_cons, hasBytes_eq, containsBytes,
      contains_map_bytes] at ih ⊢
    split <;> simp only [List.map_cons, ih]

end

end CertiLean.EmitC.Utf8
