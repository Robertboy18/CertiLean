/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.ColdTests
public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.NameEq
public import CertiLean.Contract.String.ByteSize
public import CertiLean.Contract.String.Cold
public import CertiLean.Contract.String.DecEq
public import CertiLean.Contract.String.Eq
public import CertiLean.Contract.String.Extract
public import CertiLean.Contract.String.Get
public import CertiLean.Contract.String.Hash
public import CertiLean.Contract.String.Memcmp
public import CertiLean.Contract.String.Position
public import CertiLean.Contract.String.Tests

/-!
# The contracts that read strings have one outcome

The reads, measures and tests of strings, the copy of a part of a string, and the comparison of names. A
representation of a string holds of one text in a memory (`MemRep.functional`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep taggedWord_injective)

variable {args : List Value} {m out out' : Memory.State} {v v' : Value} {block : Block}

/-! ## Strings -/

instance {symbol resultType read} : (stringReadEntry symbol resultType read).Exact :=
  .of_one fun first second => StringRead.det first second

instance : stringGetByteEntry.Exact := .of_one fun first second => StringRead.det first second

instance : stringDecodeCharEntry.Exact := .of_one fun first second => StringRead.det first second

instance : stringNextFastEntry.Exact := .of_one fun first second => StringRead.det first second

instance : stringAtEndEntry.Exact := .of_one fun first second => StringRead.det first second

instance {symbol op} : (stringPositionEntry symbol op).Exact :=
  .of_one fun first second => StringRead.det first second

instance : stringUtf8GetEntry.Exact := .of_one fun first second => StringRead.det first second

instance : stringUtf8NextEntry.Exact := .of_one fun first second => StringRead.det first second

instance : stringUtf8PrevEntry.Exact := .of_one fun first second => StringRead.det first second

theorem StringMeasure.det {measure : String → Nat} : Det (StringMeasure measure) := by
  intro args m v v' out out' first second
  obtain ⟨x, text, rfl, held, -, rfl, rfl⟩ := first
  obtain ⟨x', text', same, held', -, rfl, rfl⟩ := second
  obtain rfl : x = x' := by simpa using same
  obtain rfl := stringObjectRep.functional _ _ _ _ held held'
  exact ⟨rfl, rfl⟩

instance {name measure} : (stringMeasureEntry name measure).Exact :=
  .of_one fun first second => StringMeasure.det first second

instance : stringUtf8ByteSizeEntry.Exact := .of_one fun first second => StringMeasure.det first second

instance : stringLengthEntry.Exact := .of_one fun first second => StringMeasure.det first second

instance : stringHashEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨x, text, rfl, held, rfl, rfl⟩ := first
    obtain ⟨x', text', same, held', rfl, rfl⟩ := second
    obtain rfl : x = x' := by simpa using same
    obtain rfl := stringObjectRep.functional _ _ _ _ held held'
    exact ⟨rfl, rfl⟩

instance : stringDecEqEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨x, y, text, right, rfl, held, other, rfl, rfl⟩ := first
    obtain ⟨x', y', text', right', same, held', other', rfl, rfl⟩ := second
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
    obtain rfl := stringObjectRep.functional _ _ _ _ held held'
    obtain rfl := stringObjectRep.functional _ _ _ _ other other'
    exact ⟨rfl, rfl⟩

instance : stringEqColdEntry.Exact := .of_one fun first second => StringEqCold.det first second

theorem StringLt.det : Det StringLt := by
  intro args m v v' out out' first second
  obtain ⟨x, y, text, right, rfl, held, other, rfl, rfl⟩ := first
  obtain ⟨x', y', text', right', same, held', other', rfl, rfl⟩ := second
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
  obtain rfl := stringObjectRep.functional _ _ _ _ held held'
  obtain rfl := stringObjectRep.functional _ _ _ _ other other'
  exact ⟨rfl, rfl⟩

instance : stringLtEntry.Exact := .of_one fun first second => StringLt.det first second

theorem StringMemcmp.det {code : Ordering → UInt32} : Det (StringMemcmp code) := by
  intro args m v v' out out' first second
  obtain ⟨x, y, text, right, i, j, n, rfl, held, other, hi, hj, hn, -, -, rfl, rfl⟩ := first
  obtain ⟨x', y', text', right', i', j', n', same, held', other', hi', hj', hn', -, -, rfl, rfl⟩ := second
  obtain ⟨rfl, rfl, sameI, sameJ, sameN⟩ : x = x' ∧ y = y' ∧ taggedWord i = taggedWord i' ∧
      taggedWord j = taggedWord j' ∧ taggedWord n = taggedWord n' := by simpa using same
  obtain rfl := taggedWord_injective hi hi' sameI
  obtain rfl := taggedWord_injective hj hj' sameJ
  obtain rfl := taggedWord_injective hn hn' sameN
  obtain rfl := stringObjectRep.functional _ _ _ _ held held'
  obtain rfl := stringObjectRep.functional _ _ _ _ other other'
  exact ⟨rfl, rfl⟩

instance {symbol code} : (stringMemcmpEntry symbol code).Exact :=
  .of_one fun first second => StringMemcmp.det first second

instance : stringMemcmpEqEntry.Exact := .of_one fun first second => StringMemcmp.det first second

instance : stringMemcmpLtEntry.Exact := .of_one fun first second => StringMemcmp.det first second

instance : stringMemcmpCompareEntry.Exact := .of_one fun first second => StringMemcmp.det first second

theorem StringExtractFast.det : Det StringExtractFast := by
  intro args m v v' out out' first second
  obtain ⟨b, text, start, stop, rfl, held, -, hs, he, made, rfl⟩ := first
  obtain ⟨b', text', start', stop', same, held', -, hs', he', made', rfl⟩ := second
  obtain ⟨rfl, sameStart, sameStop⟩ : b = b' ∧
      taggedWord start.offset.byteIdx = taggedWord start'.offset.byteIdx ∧
      taggedWord stop.offset.byteIdx = taggedWord stop'.offset.byteIdx := by simpa using same
  obtain rfl := stringObjectRep.functional _ _ _ _ held held'
  obtain rfl : start = start' := String.Pos.ext (String.Pos.Raw.ext (taggedWord_injective hs hs' sameStart))
  obtain rfl : stop = stop' := String.Pos.ext (String.Pos.Raw.ext (taggedWord_injective he he' sameStop))
  exact ⟨rfl, Option.some.inj (made.symm.trans made')⟩

instance {symbol} : (stringExtractEntry symbol).Exact :=
  .of_one fun first second => StringExtractFast.det first second

instance : stringExtractFastEntry.Exact := .of_one fun first second => StringExtractFast.det first second

instance : stringExtractRawEntry.Exact := .of_one fun first second => StringExtractFast.det first second

instance : stringGetColdEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨b, text, n, c, before, rfl, held, -, decoded, rfl, rfl⟩ := first
    obtain ⟨b', text', n', c', before', same, held', -, decoded', rfl, rfl⟩ := second
    simp only [List.cons.injEq, Value.pointer.injEq, Value.long.injEq, and_true] at same
    obtain ⟨rfl, sameN, -⟩ := same
    obtain rfl := stringObjectRep.functional _ _ _ _ held held'
    have small {k : Nat} (below : k < text.toByteArray.size) : k < UInt64.size := by
      obtain ⟨_, _, bounded, _⟩ := held
      have : k < text.utf8ByteSize := below
      unfold stringDataOffset at bounded
      omega
    have words := congrArg UInt64.toNat sameN
    rw [UInt64.toNat_ofNat_of_lt' (small before), UInt64.toNat_ofNat_of_lt' (small before')] at words
    subst words
    obtain rfl := Option.some.inj (decoded.symm.trans decoded')
    exact ⟨rfl, rfl⟩

instance : stringNextColdEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨n, c, rfl, small, rfl, rfl⟩ := first
    obtain ⟨n', c', same, small', rfl, rfl⟩ := second
    simp only [List.cons.injEq, Value.long.injEq, Value.int.injEq, and_true] at same
    obtain ⟨sameN, sameC⟩ := same
    obtain rfl := UInt8.toUInt32_inj.mp sameC
    obtain rfl := injective_ofNat (by omega) (by omega) sameN
    exact ⟨rfl, rfl⟩

instance StringTests.entry_exact {op : Source.Model.StringTestOp} : (StringTests.entry op).Exact :=
  .of_one fun first second => by
    cases op with
    | lt => exact StringLt.det first second
    | cmp =>
      obtain ⟨a, b, x, y, rfl, held, other, rfl, rfl⟩ := first
      obtain ⟨a', b', x', y', same, held', other', rfl, rfl⟩ := second
      obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using same
      obtain rfl := stringObjectRep.functional _ _ _ _ held held'
      obtain rfl := stringObjectRep.functional _ _ _ _ other other'
      exact ⟨rfl, rfl⟩
    | valid =>
      obtain ⟨a, b, x, rfl, held, rfl, test⟩ := first
      obtain ⟨a', b', x', same, held', rfl, test'⟩ := second
      obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using same
      obtain rfl := stringObjectRep.functional _ _ _ _ held held'
      refine ⟨?_, rfl⟩
      rcases test with ⟨n, small, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
      · rcases test' with ⟨n', small', same, rfl⟩ | ⟨_, same, -⟩
        · obtain rfl := taggedWord_injective small small' (Value.long.inj same)
          rfl
        · cases same
      · rcases test' with ⟨_, -, same, -⟩ | ⟨_, -, rfl⟩
        · cases same
        · rfl

/-! ## Names -/

instance : nameEqEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨hashOf, x, y, name, other, rfl, held, heldOther, rfl, rfl⟩ := first
    obtain ⟨hashOf', x', y', name', other', same, held', heldOther', rfl, rfl⟩ := second
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
    obtain rfl := held.unique held'
    obtain rfl := heldOther.unique heldOther'
    exact ⟨rfl, rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
