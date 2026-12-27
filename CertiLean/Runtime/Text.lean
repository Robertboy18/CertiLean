/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Utf8
public import CertiLean.Runtime.StringSet

/-!
# A string read back from its runtime bytes in one walk

A string object holds the UTF-8 bytes of its text with a final zero (`stringRuntimeBytes`), the number of
these bytes and the number of characters. A replay in the kernel reads the text back from the
bytes. `String.fromUTF8?` takes a quadratic number of steps there: `ByteArray.validateUTF8` finds every byte by
its position in a list. `Text.ofBytes?` goes through the list once.

* `Text` is a string with its two measures as numbers. `Text.append` and `Text.push` add them, so nothing
  walks through a text again to measure it.
* `Text.ofBytes?` gives the text of runtime bytes and no other one (`Text.of_ofBytes?`), and it reads every string
  (`Text.ofBytes?_stringRuntimeBytes`). Bytes below 128 are the bytes of the text as they are
  (`plainBytes`). Any other text is decoded, encoded again and compared.
-/

@[expose] public section

namespace CertiLean.Runtime

open EmitC.Utf8 (equalBytes equalBytes_iff)

/-- Whether the last byte is zero and all bytes before it are below 128. A kernel evaluation takes three
recursor steps for each byte. -/
noncomputable def plainBytes : List UInt8 → Bool :=
  List.rec (motive := fun _ => Bool) false fun byte rest plain =>
    List.rec (motive := fun _ => Bool) (Nat.beq byte.toNat 0)
      (fun _ _ _ => Bool.rec (motive := fun _ => Bool) false plain (Nat.ble byte.toNat 127)) rest

/-- `plainBytes` as compiled code runs it. -/
def plainBytesCompiled (bytes : List UInt8) : Bool :=
  bytes.getLast? == some 0 && bytes.dropLast.all (·.toNat ≤ 127)

private theorem plainBytes_single (byte : UInt8) : plainBytes [byte] = Nat.beq byte.toNat 0 := rfl

private theorem plainBytes_cons (byte next : UInt8) (rest : List UInt8) :
    plainBytes (byte :: next :: rest) = (Nat.ble byte.toNat 127 && plainBytes (next :: rest)) := by
  show Bool.rec (motive := fun _ => Bool) false (plainBytes (next :: rest)) (Nat.ble byte.toNat 127) = _
  cases Nat.ble byte.toNat 127 <;> rfl

/-- The bytes that `plainBytes` accepts are some bytes below 128 and a zero. -/
theorem plainBytes_iff {bytes : List UInt8} :
    plainBytes bytes = true ↔ bytes = bytes.dropLast ++ [0] ∧ ∀ byte ∈ bytes.dropLast, byte.toNat < 128 := by
  induction bytes with
  | nil => simp [plainBytes]
  | cons byte rest inductionHypothesis =>
    cases rest with
    | nil =>
      rw [plainBytes_single, Nat.beq_eq]
      constructor
      · intro zero
        obtain rfl : byte = 0 := UInt8.toNat_inj.mp zero
        exact ⟨rfl, by simp⟩
      · rintro ⟨same, _⟩
        have same : byte = 0 := by simpa using same
        exact congrArg UInt8.toNat same
    | cons next rest =>
      rw [plainBytes_cons, Bool.and_eq_true, inductionHypothesis, Nat.ble_eq, List.dropLast_cons_cons,
        List.cons_append]
      constructor
      · rintro ⟨small, same, all⟩
        refine ⟨congrArg (byte :: ·) same, fun b mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | old
        · omega
        · exact all b old
      · rintro ⟨same, all⟩
        have small := all byte List.mem_cons_self
        exact ⟨by omega, (List.cons.inj same).2, fun b mem => all b (List.mem_cons_of_mem _ mem)⟩

@[csimp]
theorem plainBytes_eq_compiled : plainBytes = plainBytesCompiled := by
  funext bytes
  rw [Bool.eq_iff_iff, plainBytes_iff, plainBytesCompiled, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine and_congr ?_ ⟨fun small b mem => decide_eq_true (by have := small b mem; omega),
    fun small b mem => by have := of_decide_eq_true (small b mem); omega⟩
  constructor
  · intro same
    rw [same, List.getLast?_concat]
  · intro last
    obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [List.dropLast_concat]

/-- The character of a byte below 128. -/
private def plainChar (byte : UInt8) : Char := Char.ofNat byte.toNat

private theorem utf8EncodeChar_plainChar {byte : UInt8} (small : byte.toNat < 128) :
    String.utf8EncodeChar (plainChar byte) = [byte] := by
  have valid : byte.toNat.isValidChar := .inl (by omega)
  have same : plainChar byte = Char.ofNatAux byte.toNat valid := dite_eq_left valid
  have value : (plainChar byte).val.toNat = byte.toNat := congrArg (·.val.toNat) same
  rw [StringSet.utf8EncodeChar_of_lt (plainChar byte) (by omega)]
  refine congrArg (fun b => [b]) (UInt8.toNat_inj.mp ?_)
  show (plainChar byte).val.toNat % 256 = byte.toNat
  omega

private theorem flatMap_plainChar {bytes : List UInt8} (small : ∀ byte ∈ bytes, byte.toNat < 128) :
    (bytes.map plainChar).flatMap String.utf8EncodeChar = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest inductionHypothesis =>
    rw [List.map_cons, List.flatMap_cons, utf8EncodeChar_plainChar (small byte List.mem_cons_self),
      inductionHypothesis fun b mem => small b (List.mem_cons_of_mem _ mem), List.singleton_append]

/-- Bytes below 128 are the encoding of their characters. -/
private theorem utf8Encode_plainChar {bytes : List UInt8} (small : ∀ byte ∈ bytes, byte.toNat < 128) :
    (⟨⟨bytes⟩⟩ : ByteArray) = (bytes.map plainChar).utf8Encode :=
  congrArg (fun list => ByteArray.mk (Array.mk list)) (flatMap_plainChar small).symm

/-- The string with the bytes `bytes`, all below 128. Its bytes are this very list. -/
def plainString (bytes : List UInt8) (small : ∀ byte ∈ bytes, byte.toNat < 128) : String :=
  ⟨⟨⟨bytes⟩⟩, by exact .intro _ (utf8Encode_plainChar small)⟩

/-- Each byte below 128 is a character. -/
theorem length_plainString {bytes : List UInt8} (small : ∀ byte ∈ bytes, byte.toNat < 128) :
    (plainString bytes small).length = bytes.length := by
  have same : plainString bytes small = String.ofList (bytes.map plainChar) :=
    String.toByteArray_inj.mp ((utf8Encode_plainChar small).trans String.toByteArray_ofList.symm)
  rw [same, String.length_ofList, List.length_map]

/-- A string with the number of its bytes and the number of its characters. -/
structure Text where
  string : String
  size : Nat
  length : Nat
  size_eq : string.utf8ByteSize = size
  length_eq : string.length = length

namespace Text

/-- A string with its measures by their definitions. -/
def of (string : String) : Text := ⟨string, string.utf8ByteSize, string.length, rfl, rfl⟩

/-- The string determines its measures. -/
theorem eq_of (text : Text) : text = of text.string := by
  obtain ⟨_, _, _, rfl, rfl⟩ := text
  rfl

/-- Both texts one after the other. -/
def append (first second : Text) : Text where
  string := first.string ++ second.string
  size := first.size + second.size
  length := first.length + second.length
  size_eq := by rw [String.utf8ByteSize_append, first.size_eq, second.size_eq]
  length_eq := by rw [String.length_append, first.length_eq, second.length_eq]

/-- The text and one more character. -/
def push (text : Text) (c : Char) : Text where
  string := text.string.push c
  size := text.size + c.utf8Size
  length := text.length + 1
  size_eq := by rw [← String.append_singleton, String.utf8ByteSize_append, String.utf8ByteSize_singleton, text.size_eq]
  length_eq := by rw [String.length_push, text.length_eq]

/-- The text whose runtime bytes are `bytes`, `none` when no string has them. -/
def ofBytes? (bytes : List UInt8) : Option Text :=
  match plain : plainBytes bytes with
  | true => some {
      string := plainString bytes.dropLast (plainBytes_iff.mp plain).2
      size := bytes.dropLast.length
      length := bytes.dropLast.length
      size_eq := rfl
      length_eq := length_plainString _ }
  | false =>
    let characters := String.Internal.utf8DecodeList bytes.dropLast
    if equalBytes (stringRuntimeBytes (.ofList characters)) bytes = true then
      some { of (.ofList characters) with length := characters.length, length_eq := String.length_ofList }
    else none

/-- The runtime bytes of the result are the bytes that were read. -/
theorem of_ofBytes? {bytes : List UInt8} {text : Text} (read : ofBytes? bytes = some text) :
    bytes = stringRuntimeBytes text.string := by
  unfold ofBytes? at read
  split at read
  · rename_i plain
    cases read
    exact (plainBytes_iff.mp plain).1
  · dsimp only at read
    split at read <;> try contradiction
    rename_i same
    cases read
    exact ((equalBytes_iff _ _).mp same).symm

/-- Every string is read from its runtime bytes. -/
theorem ofBytes?_stringRuntimeBytes (string : String) :
    ofBytes? (stringRuntimeBytes string) = some (of string) := by
  have found : ∃ text, ofBytes? (stringRuntimeBytes string) = some text := by
    unfold ofBytes?
    split
    · exact ⟨_, rfl⟩
    · have characters : String.Internal.utf8DecodeList (stringRuntimeBytes string).dropLast = string.toList := by
        rw [stringRuntimeBytes, List.dropLast_concat]
        rfl
      have same : String.ofList (String.Internal.utf8DecodeList (stringRuntimeBytes string).dropLast) = string := by
        rw [characters, String.ofList_toList]
      exact ⟨_, ite_eq_left ((equalBytes_iff _ _).mpr (congrArg stringRuntimeBytes same))⟩
  obtain ⟨text, read⟩ := found
  have same : stringRuntimeBytes string = stringRuntimeBytes text.string := of_ofBytes? read
  have equal : string = text.string :=
    EmitC.Utf8.bytes_inj.mp (List.append_cancel_right same)
  rw [read, eq_of text, ← equal]

end Text

end CertiLean.Runtime
