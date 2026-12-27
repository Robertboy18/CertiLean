/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.PositiveNumber
public import CertiLean.Runtime.Lowering.LP64Names

/-!
# The identifier of a C name from the codes of its characters

`LP64ClightContext.sourceIdentifier` appends the UTF-8 bytes of a name to the identifier `1`. To evaluate it on a string
literal, the kernel encodes each character with `String.utf8EncodeChar`, at the price of about a thousand allocations
for each character. The codes of the characters give the same number, with one multiplication and one addition on
literals for each.

* `Clight.Positive.ofDigits count number`: the identifier with the binary digits of `number`, the lowest first, each
  computed when it is needed;
* `nameNumber codes`: the number of the bytes of the name with the character codes `codes`;
* `number_sourceIdentifier`: twice that number is the number of the identifier of the name;
* `sourceIdentifier_eq_ofDigits`: the identifier of the name from its digits, by one check on literals.

All of them hold for every name. A code from 128 on is encoded with `String.utf8EncodeChar`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight.Positive

/-- The identifier whose binary digits below the first one are the lowest `count` digits of `number`, the lowest
outermost. It is written with recursors, `Nat.beq`, `Nat.mod` and `Nat.div`, which the kernel computes on literals: a
comparison of two identifiers takes a few steps for each digit up to the first one in which they differ. -/
noncomputable def ofDigits (count number : Nat) : Positive :=
  Nat.rec (motive := fun _ => Nat → Positive) (fun _ => .one)
    (fun _ next number => Bool.rec (motive := fun _ => Positive) (.bit1 (next (Nat.div number 2)))
      (.bit0 (next (Nat.div number 2))) (Nat.beq (Nat.mod number 2) 0))
    count number

/-- One more digit is the lowest digit of the number, in front of the digits of its half. -/
private theorem ofDigits_succ (count number : Nat) :
    ofDigits (count + 1) number =
      if number % 2 = 0 then .bit0 (ofDigits count (number / 2)) else .bit1 (ofDigits count (number / 2)) := by
  show Bool.rec (motive := fun _ => Positive) (.bit1 (ofDigits count (number / 2)))
    (.bit0 (ofDigits count (number / 2))) (Nat.beq (number % 2) 0) = _
  rw [EmitC.Utf8.natBeq_eq]
  split
  · next parity => rw [parity]; rfl
  · next parity => rw [beq_false_of_ne parity]

/-- A number with `count` binary digits below its first one is the number of the identifier with these digits. -/
theorem toNat_ofDigits : ∀ {count number : Nat}, number / 2 ^ count = 1 → (ofDigits count number).toNat = number
  | 0, number, first => by
      rw [Nat.pow_zero, Nat.div_one] at first
      rw [first]
      rfl
  | count + 1, number, first => by
      have half : number / 2 / 2 ^ count = 1 := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
        exact first
      have rest := toNat_ofDigits half
      rw [ofDigits_succ]
      split
      · next parity =>
          rw [toNat, rest]
          omega
      · next parity =>
          rw [toNat, rest]
          omega

/-- The numbers of a list of identifiers, from the number of the first and the numbers of the rest. -/
theorem map_number_cons {key : Positive} {number : Nat} {keys : List Positive} {numbers : List Nat}
    (first : key.number = number) (rest : keys.map Positive.number = numbers) :
    (key :: keys).map Positive.number = number :: numbers := by
  rw [List.map_cons, first, rest]

end CertiLean.CompCert.V318.Clight.Positive

namespace CertiLean.EmitC.LP64ClightContext

open CertiLean.CompCert.V318

/-- `number` followed by the UTF-8 bytes of the character with the code `code`, as digits in base 256. A code below 128
is its own byte. -/
noncomputable def appendCode (number code : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    ((String.utf8EncodeChar (Char.ofNat code)).foldl (fun number byte => 256 * number + byte.toNat) number)
    (Nat.add (Nat.mul 256 number) code) (Nat.ble code 127)

/-- The encoding of a character with a code below 128. -/
private theorem utf8EncodeChar_ofNat :
    ∀ code < 128, String.utf8EncodeChar (Char.ofNat code) = [UInt8.ofNat code] := by
  decide +kernel

/-- `appendCode` appends the bytes of the character for every code. -/
theorem appendCode_eq (number code : Nat) :
    appendCode number code =
      (String.utf8EncodeChar (Char.ofNat code)).foldl (fun number byte => 256 * number + byte.toNat) number := by
  unfold appendCode
  cases small : Nat.ble code 127 with
  | false => rfl
  | true =>
      have bound : code < 128 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true small)
      rw [utf8EncodeChar_ofNat code bound]
      show 256 * number + code = 256 * number + (UInt8.ofNat code).toNat
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The characters with the codes `codes`. -/
noncomputable def characters : List Nat → List Char :=
  List.rec (motive := fun _ => List Char) [] fun code _ rest => Char.ofNat code :: rest

/-- The number of the UTF-8 bytes of the name with the character codes `codes`, after a first digit one, in base 256.
Unlike `Utf8.number`, the last byte is the lowest digit. -/
noncomputable def nameNumber (codes : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun number => number)
    (fun code _ next number => next (appendCode number code)) codes 1

/-- The number of an identifier after a character is that of `appendCode`. -/
private theorem toNat_appendIdentifierCharacter (identifier : Clight.Positive) (code : Nat) :
    (appendIdentifierCharacter identifier (Char.ofNat code)).toNat = appendCode identifier.toNat code := by
  rw [appendCode_eq, appendIdentifierCharacter]
  induction String.utf8EncodeChar (Char.ofNat code) generalizing identifier with
  | nil => rfl
  | cons byte rest same =>
      rw [List.foldl_cons, List.foldl_cons, same, toNat_appendByte]

/-- The identifier of the name with the character codes `codes` has twice the number of its bytes. -/
theorem number_sourceIdentifier (codes : List Nat) :
    (sourceIdentifier (String.ofList (characters codes))).number = Nat.mul 2 (nameNumber codes) := by
  have folded : ∀ (codes : List Nat) (identifier : Clight.Positive),
      ((characters codes).foldl appendIdentifierCharacter identifier).toNat =
        List.rec (motive := fun _ => Nat → Nat) (fun number => number)
          (fun code _ next number => next (appendCode number code)) codes identifier.toNat := by
    intro codes
    induction codes with
    | nil => exact fun _ => rfl
    | cons code rest same =>
        intro identifier
        show ((characters rest).foldl appendIdentifierCharacter
          (appendIdentifierCharacter identifier (Char.ofNat code))).toNat = _
        rw [same, toNat_appendIdentifierCharacter]
  rw [Clight.Positive.number_eq_toNat, sourceIdentifier_eq_foldl, String.toList_ofList]
  exact congrArg (2 * ·) (folded codes .one)

/-- The identifier of the name with the character codes `codes` has the digits of the number of its bytes: `number`,
with `count` digits below the first one. -/
theorem sourceIdentifier_eq_ofDigits {codes : List Nat} {count number : Nat}
    (checked : (Nat.beq (nameNumber codes) number && Nat.beq (Nat.div number (Nat.pow 2 count)) 1) = true) :
    sourceIdentifier (String.ofList (characters codes)) = .bit0 (.ofDigits count number) := by
  obtain ⟨same, first⟩ := Bool.and_eq_true_iff.mp checked
  apply Clight.Positive.toNat_injective
  rw [← Clight.Positive.number_eq_toNat, number_sourceIdentifier, Nat.eq_of_beq_eq_true same,
    Clight.Positive.number_eq_toNat, Clight.Positive.toNat,
    Clight.Positive.toNat_ofDigits (Nat.eq_of_beq_eq_true first)]
  rfl

end CertiLean.EmitC.LP64ClightContext
