/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Utf8
public import CertiLean.CompCert.V318.Concrete.Memory.ByteRange
public import CertiLean.Contract.Nat.Arith
public import CertiLean.Simulation.Concrete.Let.BigNat

import Std.Data.String.ToNat

/-!
# The contract of `lean_cstr_to_nat`

Lean writes a natural literal from `2 ^ 64` on as a call on its decimal digits, which are a string global of the C
file: `lean_cstr_to_nat("18446744073709551616")`. The function is compiled C++, `mpz_to_nat(mpz(n))`
(`runtime/object.cpp:1421`), so what it does is a contract:

* `Contract.cstrToNatEntry`: on the pointer to the digits of a number (`LiteralStringArgumentMemory`) it returns this
  number as the runtime builds each `Nat` (`Contract.NatArith.Builds`): the tagged word below `2 ^ 63`, with the memory
  unchanged, and one fresh MPZ object from there on. The contract leaves the other bytes of the new block open.
* `LiteralStringArgumentMemory.decimal_unique`: the digits at a pointer fix the number, so a call returns the number of
  its literal and no other one.
* `ContractLayer.IncludesOf.cstrToNat`: a runtime that meets the contract has a call on the digits of each number
  (`CstrToNatCall`). This is all that the simulation of the `let` of a big literal asks of the runtime.

All results hold for every number, memory, ghost and runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Two C strings at one block are equal when the longer one has no zero byte before its end. -/
private theorem bytes_unique {memory : Memory.State} {block : Block} {first second : List UInt8}
    (here : Global.BytesReadback memory block (first ++ [0]))
    (there : Global.BytesReadback memory block (second ++ [0]))
    (shorter : first.length ≤ second.length) (plain : (0 : UInt8) ∉ second) : first = second := by
  obtain ⟨extra, more⟩ := Nat.exists_eq_add_of_le shorter
  unfold Global.BytesReadback at here there
  have read : memory.loadBytes block 0 ((first.length + 1 + extra : Nat) : Int) =
      some (Memory.injectBytes (second ++ [0])) := by
    rw [← there]
    congr 1
    simp only [List.length_append, List.length_singleton, Int.ofNat_eq_natCast]
    omega
  have start := Memory.State.loadBytes_of_loadBytes_add read
  have length : Int.ofNat (first ++ [0]).length = ((first.length + 1 : Nat) : Int) := by simp
  rw [length, start] at here
  have same : (second ++ [0]).take (first.length + 1) = first ++ [0] := by
    have cells := Option.some.inj here
    unfold Memory.injectBytes at cells
    rw [← List.map_take] at cells
    exact (List.map_inj_right fun _ _ eq => Memory.MemValue.byte.inj eq).mp cells
  rcases Nat.lt_or_eq_of_le shorter with less | eq
  · have zero := congrArg (·[first.length]?) same
    simp only [List.getElem?_take, Nat.lt_add_one, ↓reduceIte, List.getElem?_append_left less,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at zero
    exact absurd (List.mem_of_getElem? zero) plain
  · rw [List.take_of_length_le (by simp [eq])] at same
    exact (List.append_cancel_right same).symm

/-- The digits of a number have no zero byte. -/
private theorem zero_not_mem_decimal (n : Nat) : (0 : UInt8) ∉ Utf8.bytes (toString n) := by
  intro member
  rw [Utf8.bytes_eq_flatMap] at member
  obtain ⟨c, listed, encoded⟩ := List.mem_flatMap.mp member
  have digit : c.isDigit = true := by
    rw [Nat.toString_eq_repr, Nat.toList_repr] at listed
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) listed
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at digit
  have low : 48 ≤ c.val.toNat := UInt32.le_iff_toNat_le.mp digit.1
  have high : c.val.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp digit.2
  have one : c.utf8Size = 1 := by
    unfold Char.utf8Size
    rw [ite_eq_left (UInt32.le_iff_toNat_le.mpr (Nat.le_trans high (by decide)))]
  rw [String.utf8EncodeChar_eq_singleton one, List.mem_singleton] at encoded
  have value := congrArg UInt8.toNat encoded
  simp only [UInt8.toNat_ofNat, UInt32.toNat_toUInt8] at value
  omega

/-- **The digits at a pointer fix the number.** -/
theorem LiteralStringArgumentMemory.decimal_unique {memory : Memory.State} {pointer : Value} {n n' : Nat}
    (first : LiteralStringArgumentMemory memory pointer (toString n))
    (second : LiteralStringArgumentMemory memory pointer (toString n')) : n = n' := by
  obtain ⟨block, rfl, -, here⟩ := first
  obtain ⟨_, same, -, there⟩ := second
  cases same
  have bytes : Utf8.bytes (toString n) = Utf8.bytes (toString n') := by
    rcases Nat.le_total (Utf8.bytes (toString n)).length (Utf8.bytes (toString n')).length with le | le
    · exact bytes_unique here there le (zero_not_mem_decimal n')
    · exact (bytes_unique there here le (zero_not_mem_decimal n)).symm
  exact Nat.repr_injective (Utf8.bytes_inj.mp bytes)

namespace Contract

/-- **The contract of `lean_cstr_to_nat`** (`char const *` to `lean_obj_res`, `lean.h:1705`): on a pointer to the
decimal digits of the number `n`, with the zero byte after them, it returns `n` (`NatArith.Builds`). -/
def cstrToNatEntry : Entry where
  spec := LiteralHeaderClight.cstrToNatSpec LP64ClightContext.context
  rule ghost arguments memory result finalMemory := ∃ (n : Nat) (text : Value), arguments = [text] ∧
    LiteralStringArgumentMemory memory text (toString n) ∧ NatArith.Builds ghost memory n result finalMemory

end Contract

/-- **A runtime that meets the contract has a call of `lean_cstr_to_nat` on the digits of each number**, and the call
returns this number (`CstrToNatCall`), with the count and the reading of a new big number. It needs a memory where the
ghost has a fresh object for every integer (`Contract.Satisfiable.allocates`). -/
theorem ContractLayer.IncludesOf.cstrToNat {entries : List Contract.Entry} {runtime : Runtime.Interface}
    {ghost : MpzGhost} (includes : IncludesOf entries runtime ghost) (member : Contract.cstrToNatEntry ∈ entries)
    {memory : Memory.State} {text : Value} {n : Nat}
    (digits : LiteralStringArgumentMemory memory text (toString n))
    (allocates : ∀ i : Int, ∃ result finalMemory, Contract.Allocates ghost memory i result finalMemory) :
    CstrToNatCall runtime memory text n fun finalMemory =>
      Contract.Allocates ghost memory n (.pointer memory.nextBlock Offset.zero) finalMemory := by
  obtain ⟨_, _, builds⟩ := Contract.NatArith.builds_exists allocates n
  obtain ⟨result, finalMemory, ⟨_, _, same, read, built⟩, call⟩ :=
    includes.outcome member ⟨n, text, rfl, digits, builds⟩
  cases same
  cases digits.decimal_unique read
  refine ⟨result, finalMemory, call, built.imp id fun ⟨large, made⟩ => ?_⟩
  obtain ⟨rfl, fresh, _⟩ := id made
  exact ⟨large, rfl, fresh, made⟩

end CertiLean.CompCert.V318.Concrete.Runtime
