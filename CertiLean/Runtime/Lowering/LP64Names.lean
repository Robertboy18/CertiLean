/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Utf8
public import CertiLean.CompCert.V318.Clight

/-! # The disjoint LP64 identifier supplies for C names and generated temporaries -/

@[expose] public section

namespace CertiLean.EmitC.LP64ClightContext

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Append one binary digit to `identifier`, as its new lowest digit: `0` when `value` is even and `1` when it is odd. The
parity is tested by `Nat.beq` and `Nat.mod`, which the kernel computes on literals. -/
def appendBit (value : Nat) (identifier : Clight.Positive) : Clight.Positive :=
  Bool.casesOn (motive := fun _ => Clight.Positive) (Nat.beq (Nat.mod value 2) 0) (.bit1 identifier) (.bit0 identifier)

/-- `appendBit` doubles the number and adds the parity of `value`. -/
theorem toNat_appendBit (value : Nat) (identifier : Clight.Positive) :
    (appendBit value identifier).toNat = 2 * identifier.toNat + value % 2 := by
  unfold appendBit
  rcases Nat.mod_two_eq_zero_or_one value with parity | parity <;>
    simp [show Nat.mod value 2 = value % 2 from rfl, parity, Clight.Positive.toNat]

/-- Append the eight binary digits of `byte` to `identifier`, the highest first, so that the lowest digit of `byte` is the
lowest of the result (`toNat_appendByte`). An evaluation up to the lowest digits computes no other digit, and the lowest
digits are those in which two characters most often differ. -/
def appendByte (identifier : Clight.Positive) (byte : UInt8) : Clight.Positive :=
  appendBit byte.toNat <| appendBit (Nat.div byte.toNat 2) <| appendBit (Nat.div byte.toNat 4) <|
    appendBit (Nat.div byte.toNat 8) <| appendBit (Nat.div byte.toNat 16) <| appendBit (Nat.div byte.toNat 32) <|
      appendBit (Nat.div byte.toNat 64) <| appendBit (Nat.div byte.toNat 128) identifier

/-- `appendByte` appends the byte as one digit in base 256. -/
theorem toNat_appendByte (identifier : Clight.Positive) (byte : UInt8) :
    (appendByte identifier byte).toNat = 256 * identifier.toNat + byte.toNat := by
  have bound : byte.toNat < 256 := byte.toNat_lt
  simp only [appendByte, toNat_appendBit, show ∀ divisor, Nat.div byte.toNat divisor = byte.toNat / divisor from
    fun _ => rfl]
  omega

/-- Equal results of `appendByte` have equal starting identifiers and equal bytes. -/
theorem appendByte_injective {left right : Clight.Positive} {leftByte rightByte : UInt8}
    (equality : appendByte left leftByte = appendByte right rightByte) : leftByte = rightByte ∧ left = right := by
  have numbers := congrArg Clight.Positive.toNat equality
  rw [toNat_appendByte, toNat_appendByte] at numbers
  have leftBound : leftByte.toNat < 256 := leftByte.toNat_lt
  have rightBound : rightByte.toNat < 256 := rightByte.toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), Clight.Positive.toNat_injective (by omega)⟩

/-- Appending a byte never yields the identifier `1`. -/
theorem appendByte_ne_one (identifier : Clight.Positive) (byte : UInt8) : appendByte identifier byte ≠ .one := by
  intro equality
  have numbers := congrArg Clight.Positive.toNat equality
  rw [toNat_appendByte] at numbers
  have positive := identifier.toNat_pos
  simp only [Clight.Positive.toNat] at numbers
  omega

/-- The bytes of a list appended to `1` in order determine the list. -/
theorem foldl_appendByte_injective :
    Function.Injective fun bytes : List UInt8 => bytes.foldl appendByte .one := by
  have reversed : ∀ left right : List UInt8,
      left.foldr (fun byte identifier => appendByte identifier byte) .one =
        right.foldr (fun byte identifier => appendByte identifier byte) .one → left = right := by
    intro left
    induction left with
    | nil =>
        intro right equality
        cases right with
        | nil => rfl
        | cons byte right => exact absurd equality.symm (appendByte_ne_one _ _)
    | cons byte left inductionHypothesis =>
        intro right equality
        cases right with
        | nil => exact absurd equality (appendByte_ne_one _ _)
        | cons other right =>
            obtain ⟨same, rest⟩ := appendByte_injective equality
            rw [same, inductionHypothesis right rest]
  intro left right equality
  simp only [List.foldl_eq_foldr_reverse] at equality
  exact List.reverse_inj.mp (reversed _ _ equality)

/-- Append the UTF-8 bytes of `character` to `identifier`. -/
def appendIdentifierCharacter (identifier : Clight.Positive) (character : Char) : Clight.Positive :=
  (String.utf8EncodeChar character).foldl appendByte identifier

/-- The LP64 Clight identifier of a source name: `bit0` of the UTF-8 bytes of the name appended to `1` in order, eight
binary digits for each byte (`appendByte`). `sourceIdentifier_eq_foldl` states the same with the characters of the
name. -/
def sourceIdentifier (name : String) : Clight.Positive :=
  .bit0 <| (Utf8.bytes name).foldl appendByte .one

/-- `sourceIdentifier` appends the characters of the name with `appendIdentifierCharacter`. -/
theorem sourceIdentifier_eq_foldl (name : String) :
    sourceIdentifier name = .bit0 (name.toList.foldl appendIdentifierCharacter .one) := by
  rw [sourceIdentifier, Utf8.bytes_eq_flatMap, List.foldl_flatMap]
  rfl

/-- The LP64 Clight identifier of fresh temporary number `index`: `bit1` of `positiveAdvance .one index`. -/
def freshIdentifier (index : Nat) : Clight.Positive :=
  .bit1 <|
    FrontendHelpers.positiveAdvance .one index

/-- Source-name identifiers and compiler-generated identifiers are disjoint. -/
theorem sourceIdentifier_ne_freshIdentifier
    (name : String)
    (index : Nat) :
    sourceIdentifier name ≠ freshIdentifier index := by
  simp [sourceIdentifier, freshIdentifier]

/-- `sourceIdentifier` is injective. -/
theorem sourceIdentifier_injective :
    Function.Injective sourceIdentifier := by
  intro left right equality
  injection equality with equality
  exact Utf8.bytes_inj.mp (foldl_appendByte_injective equality)

/-- `freshIdentifier` is injective. -/
theorem freshIdentifier_injective :
    Function.Injective freshIdentifier := by
  intro left right equality
  injection equality with equality
  exact
    FrontendHelpers.positiveAdvance_injective .one equality

end CertiLean.EmitC.LP64ClightContext
