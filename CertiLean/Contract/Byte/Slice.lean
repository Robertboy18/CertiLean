/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Byte.Array
public import Init.Data.ByteArray.Lemmas
public import Std.Data.ByteSlice

/-!
# The borrowed arguments of `lean_byteslice_beq`

The model follows Lean 4.37's `runtime/byteslice.cpp`. Equal pointers succeed
immediately. Otherwise it compares lengths, then the two byte ranges. Aliasing
is allowed throughout. The external implementation remains a runtime contract.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.Slice

open CertiLean.EmitC
open CertiLean.Source.Claim (byteArrayRep arrayDataOffset)
open CertiLean.Source.Model (ScalarIndex ScalarKind)

/-- Load an object field of the three-field slice constructor. -/
def field (m : Memory.State) (b : Block) (k : Nat) : Option Value :=
  m.loadPointer .int64 b (Layout.constructorObjectFieldOffset k)

/-- The block holds a buffer and two tagged offsets selecting precisely `xs`. -/
def Holds (m : Memory.State) (x : Value) (xs : ByteArray) : Prop :=
  ∃ b data i j bytes, x = .pointer b Offset.zero ∧ field m b 0 = some data ∧
    field m b 1 = some (ScalarIndex.boxed.encode i) ∧
    field m b 2 = some (ScalarIndex.boxed.encode j) ∧ byteArrayRep.holds m bytes data ∧
    i ≤ j ∧ j ≤ bytes.length ∧ j < ScalarIndex.boxed.limit ∧
    xs = (ByteArray.mk bytes.toArray).extract i j

/-- A buffer pointer and the start and length passed to the memory comparison. -/
structure Range where
  block : Block
  start : Nat
  size : Nat

/-- Read only the constructor fields before comparing the two lengths. -/
def range? (m : Memory.State) : Value → Option Range
  | .pointer b _ => do
    let .pointer data _ ← field m b 0 | none
    let start ← field m b 1
    let stop ← field m b 2
    let i := ScalarIndex.boxed.decode start
    return ⟨data, i, ScalarIndex.boxed.decode stop - i⟩
  | _ => none

/-- The bytes at precisely the offsets examined by `memcmp`. -/
def Range.bytes (r : Range) (m : Memory.State) : ByteArray :=
  ByteArray.mk ((List.range r.size).map fun k => loadedByte m r.block (r.start + k)).toArray

/-- A represented slice selects exactly the bytes of its Lean view. The end of the
range fits LP64 and the unsigned subtraction of the two tagged positions cannot wrap. -/
theorem Holds.read_eq {m : Memory.State} {x : Value} {xs : ByteArray}
    (h : Holds m x xs) :
    ∃ r, range? m x = some r ∧ r.size = xs.size ∧
      arrayDataOffset + (r.start + r.size) < UInt64.size ∧ r.bytes m = xs := by
  obtain ⟨b, data, i, j, bytes, rfl, buffer, start, stop, held, ordered, inside, small, rfl⟩ := h
  obtain ⟨p, rfl, fits, _, loads⟩ := held
  have bound : arrayDataOffset + bytes.length < UInt64.size := fits
  have len : (ByteArray.mk bytes.toArray).size = bytes.length := List.size_toArray
  have size : ((ByteArray.mk bytes.toArray).extract i j).size = j - i := by
    rw [ByteArray.size_extract, len, Nat.min_eq_left inside]
  refine ⟨⟨p, i, j - i⟩, ?_, size.symm, ?_, ?_⟩
  · simp [range?, buffer, start, stop, ScalarIndex.decode_encode small,
      ScalarIndex.decode_encode (Nat.lt_of_le_of_lt ordered small)]
  · change arrayDataOffset + (i + (j - i)) < UInt64.size
    rw [Nat.add_sub_of_le ordered]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left inside _) bound
  · apply ByteArray.ext_getElem
    · rw [size]
      change ((List.range (j - i)).map fun k => loadedByte m p (i + k)).toArray.size = j - i
      simp
    · intro k hk hk'
      have index : i + k < bytes.length := by
        rw [size] at hk'
        omega
      rw [ByteArray.getElem_extract, ByteArray.getElem_eq_getElem_data,
        ByteArray.getElem_eq_getElem_data]
      have load := loads (i + k) _ (List.getElem?_eq_getElem index)
      simp only [Range.bytes, List.getElem_toArray, List.getElem_map, List.getElem_range,
        loadedByte, ScalarKind.load, load]
      exact ScalarKind.unpack_value .byte _

/-- The two length shortcuts agree with byte-for-byte comparison. -/
theorem compare_eq (xs ys : ByteArray) :
    (if xs.size ≠ ys.size then false else if xs.size = 0 then true else xs == ys) =
      (xs == ys) := by
  by_cases same : xs.size = ys.size
  · by_cases empty : xs.size = 0
    · have also := ByteArray.size_eq_zero_iff.mp (same.symm.trans empty)
      rw [ByteArray.size_eq_zero_iff.mp empty, also]
      simp
    · simp [same, same ▸ empty]
  · have different : xs ≠ ys := fun h => same (congrArg ByteArray.size h)
    simp [same, different]

/-- The result of the model as C's zero-extended `uint8_t`. -/
def result (equal : Bool) : Value := .int equal.toUInt8.toUInt32

/-- The read-only result for any two represented slices. -/
def Compare (args : List Value) (m : Memory.State) (r : Value) (m' : Memory.State) : Prop :=
  ∃ x y xs ys, args = [x, y] ∧ Holds m x xs ∧ Holds m y ys ∧ r = result (xs == ys) ∧ m' = m

/-- Check the pointer shortcut before inspecting either view. -/
def model (m : Memory.State) : List Value → Option Value
  | [x, y] => do
    if x = y then return result true
    let a ← range? m x
    let b ← range? m y
    return result (if a.size ≠ b.size then false else if a.size = 0 then true
      else a.bytes m == b.bytes m)
  | _ => none

/-- The C contract for `ByteSlice.beq` on two borrowed object pointers. -/
def entry : Entry where
  spec := ⟨"lean_byteslice_beq",
    List.replicate 2 (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
    ScalarClight.uint8Type⟩
  rule _ := Compare

/-- On all represented arguments the model realizes the contract, even if the pointers alias. -/
theorem model_spec {m : Memory.State} {x y : Value} {xs ys : ByteArray}
    (hx : Holds m x xs) (hy : Holds m y ys) :
    ∃ r, model m [x, y] = some r ∧ Compare [x, y] m r m := by
  refine ⟨_, ?_, x, y, xs, ys, rfl, hx, hy, rfl, rfl⟩
  obtain ⟨a, av, al, -, ar⟩ := hx.read_eq
  obtain ⟨b, bv, bl, -, br⟩ := hy.read_eq
  by_cases same : x = y
  · subst y
    obtain rfl := Option.some.inj (av.symm.trans bv)
    rw [← ar, ← br]
    simp [model]
  · simp only [model, ite_eq_right same, av, bv]
    change some (result (if a.size ≠ b.size then false else if a.size = 0 then true
      else a.bytes m == b.bytes m)) = _
    rw [al, bl, ar, br, compare_eq]

attribute [contract_row "lean_byteslice_beq" model_spec ByteSlice.beq] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.Slice
