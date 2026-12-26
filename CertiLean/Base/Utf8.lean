/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

@[expose] public section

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

/-- `Nat.beq`, which the kernel computes on literals in one step, is the boolean equality of numbers. -/
theorem natBeq_eq (a b : Nat) : Nat.beq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq, beq_iff_eq]

/-- The number of a list of bytes in base 256: the first byte is the lowest digit, and a one follows the last byte, so that
lists of different lengths have different numbers (`number_inj`). A kernel evaluation takes one recursor step for each
byte. -/
noncomputable def number : List UInt8 → Nat :=
  List.rec (motive := fun _ => Nat) 1 fun byte _ rest => Nat.add (Nat.mul rest 256) byte.toNat

/-- The number of a nonempty list. -/
theorem number_cons (byte : UInt8) (rest : List UInt8) : number (byte :: rest) = number rest * 256 + byte.toNat :=
  rfl

/-- The one after the last byte keeps every number positive. -/
theorem number_pos (list : List UInt8) : 0 < number list := by
  induction list with
  | nil => exact Nat.zero_lt_one
  | cons byte rest inductionHypothesis =>
      rw [number_cons]
      omega

/-- The number of a list determines the list. -/
theorem number_inj {xs ys : List UInt8} : number xs = number ys ↔ xs = ys := by
  refine ⟨fun same => ?_, congrArg _⟩
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          have positive := number_pos ys
          have same : 1 = number ys * 256 + y.toNat := same
          omega
  | cons x xs inductionHypothesis =>
      cases ys with
      | nil =>
          have positive := number_pos xs
          have same : number xs * 256 + x.toNat = 1 := same
          omega
      | cons y ys =>
          rw [number_cons, number_cons] at same
          have xBound : x.toNat < 256 := x.toNat_lt
          have yBound : y.toNat < 256 := y.toNat_lt
          rw [UInt8.toNat_inj.mp (by omega : x.toNat = y.toNat), inductionHypothesis (ys := ys) (by omega)]

/-- The number of the UTF-8 bytes of a name. A kernel evaluation reads the bytes of a name once and compares two names by
one comparison of numbers (`nameNumber_inj`). -/
noncomputable def nameNumber (name : String) : Nat := number (bytes name)

/-- The number of a name determines the name. -/
theorem nameNumber_inj {s t : String} : nameNumber s = nameNumber t ↔ s = t :=
  number_inj.trans bytes_inj

/-- Compare the bytes one at a time, stopping at the first differing byte. It is written with recursors and `Nat.beq`, which
the kernel computes on literals: a kernel evaluation takes three recursor steps for each pair of bytes. -/
noncomputable def equalBytes : List UInt8 → List UInt8 → Bool :=
  List.rec (motive := fun _ => List UInt8 → Bool)
    (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false))
    (fun x _ next => List.rec (motive := fun _ => Bool) false fun y rest _ =>
      Bool.rec (motive := fun _ => Bool) false (next rest) (Nat.beq x.toNat y.toNat))

/-- The comparison of two nonempty lists. -/
private theorem equalBytes_cons (x y : UInt8) (xs ys : List UInt8) :
    equalBytes (x :: xs) (y :: ys) = (x.toNat == y.toNat && equalBytes xs ys) := by
  show Bool.rec (motive := fun _ => Bool) false (equalBytes xs ys) (Nat.beq x.toNat y.toNat) = _
  rw [natBeq_eq]
  cases x.toNat == y.toNat <;> rfl

/-- The comparison succeeds exactly for equal lists. -/
theorem equalBytes_iff (xs ys : List UInt8) : equalBytes xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equalBytes]
  | cons x xs inductionHypothesis =>
      cases ys with
      | nil => simp [equalBytes]
      | cons y ys => simp [equalBytes_cons, inductionHypothesis, UInt8.toNat_inj]

/-- The original decision for compiled code. -/
def decideBytes (xs ys : List UInt8) : Bool := decide (xs = ys)

/-- Compiled code uses the ordinary boolean comparison of byte lists. -/
@[csimp] theorem equalBytes_eq : equalBytes = decideBytes := by
  funext xs ys
  rw [Bool.eq_iff_iff, equalBytes_iff, decideBytes, decide_eq_true_eq]

/-- Two strings are equal exactly when `equalBytes` accepts their bytes. -/
theorem equalBytes_bytes_iff {s t : String} : equalBytes (bytes s) (bytes t) = true ↔ s = t :=
  (equalBytes_iff _ _).trans bytes_inj

/-- The decidable equality of strings by their UTF-8 bytes. -/
@[instance_reducible]
def decEq : DecidableEq String := fun s t =>
  match same : equalBytes (bytes s) (bytes t) with
  | true => isTrue (equalBytes_bytes_iff.mp same)
  | false => isFalse fun equal => Bool.false_ne_true (same.symm.trans (equalBytes_bytes_iff.mpr equal))

/-- The byte comparison `decEq` is the decidable equality `instDecidableEqString` of strings. -/
theorem decEq_eq : decEq = instDecidableEqString := by
  funext s t
  exact Subsingleton.elim _ _

/-- The boolean equality derived from `decEq` agrees with the one derived from `instDecidableEqString`.
The default `BEq String` comes from `String.instLinearOrderPackage`, and unfolds to the latter. -/
theorem beq_eq : @instBEqOfDecidableEq String decEq = instBEqOfDecidableEq := by
  rw [decEq_eq]

/-- The recursion of `append` along `first` puts its bytes before `rest`. -/
private theorem prepend_eq (first rest : List UInt8) :
    List.rec (motive := fun _ => List UInt8) rest (fun byte _ rest => byte :: rest) first = first ++ rest := by
  induction first with
  | nil => rfl
  | cons byte _ same => exact congrArg (byte :: ·) same

/-- `s ++ t` from the lists of the UTF-8 bytes of `s` and `t` (`append_eq`). The kernel compares the result with a string
literal byte by byte along `s` only: after it both sides are the bytes of `t`, by the same definitions, however long `t`
is. `String.append` gives the bytes of `t` by other definitions than the literal, and the kernel then compares every
byte. -/
noncomputable def append (s t : String) : String where
  toByteArray := ⟨⟨List.rec (motive := fun _ => List UInt8) (bytes t) (fun byte _ rest => byte :: rest) (bytes s)⟩⟩
  isValidUTF8 := by
    have same : (⟨⟨bytes s ++ bytes t⟩⟩ : ByteArray) = (s ++ t).toByteArray :=
      ByteArray.ext (Array.ext' (by simp [bytes, String.toByteArray_append]))
    rw [prepend_eq, same]
    exact (s ++ t).isValidUTF8

/-- `append` is `String.append`, which compiled code runs in its place. -/
@[csimp]
theorem append_eq_append : append = String.append := by
  funext s t
  apply bytes_inj.mp
  exact (prepend_eq (bytes s) (bytes t)).trans (by simp [bytes, String.append])

/-- `append` is `++`. -/
@[simp]
theorem append_eq (s t : String) : append s t = s ++ t :=
  congrFun (congrFun append_eq_append s) t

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

/-- Whether `key` is in `names`, each list compared by its `number`: a kernel evaluation computes the number of a list once
and then compares two lists in one step. -/
noncomputable def hasBytes (names : List (List UInt8)) (key : List UInt8) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun name _ found => Bool.rec (motive := fun _ => Bool) found true (Nat.beq (number name) (number key))) names

/-- List membership with the same byte comparison as `contains_map_bytes`. -/
@[inline] def containsBytes : List (List UInt8) → List UInt8 → Bool :=
  @List.contains _ (@List.instBEq _ instBEqOfDecidableEq)

/-- The comparison by numbers decides membership. Compiled code keeps the usual lookup. -/
@[csimp] theorem hasBytes_eq : hasBytes = containsBytes := by
  funext names key
  apply Bool.eq_iff_iff.mpr
  induction names with
  | nil => simp [hasBytes, containsBytes]
  | cons name names inductionHypothesis =>
      have step : hasBytes (name :: names) key = (Nat.beq (number name) (number key) || hasBytes names key) := by
        show Bool.rec (motive := fun _ => Bool) (hasBytes names key) true (Nat.beq (number name) (number key)) = _
        cases Nat.beq (number name) (number key) <;> rfl
      rw [step, Bool.or_eq_true, inductionHypothesis, natBeq_eq, beq_iff_eq, number_inj]
      simp only [containsBytes, List.contains_iff_mem, List.mem_cons]
      exact or_congr eq_comm Iff.rfl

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
