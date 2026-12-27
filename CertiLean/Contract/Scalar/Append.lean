/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Array

/-!
# Appending a scalar at the end of a live prefix

`lean_byte_array_push` and `lean_float_array_push` store an element and then
increment `m_size`. The stores are the same after growth or reuse. The size
word counts elements, while the data offset includes the stride in bytes.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

/-- The `uint8_t` zero extension of a byte is its own `(uint8_t)` cast. -/
theorem cast_uint8 (b : UInt8) : Word32.cast .i8 .unsigned b.toUInt32 = b.toUInt32 :=
  Laws.cast_unsigned_of_lt (.inl ⟨rfl, rfl⟩) (by simpa using UInt8.toNat_lt b)

namespace ScalarArray

variable {k : ScalarKind} {m out : Memory.State} {b : Block}
  {xs : List k.Element} {x : k.Element} {n : Nat}

/-- The C argument determines the element uniquely, by its bits. -/
theorem value_injective {y : k.Element} (eq : k.value x = k.value y) : x = y := by
  simpa only [ScalarKind.unpack_value] using congrArg (fun v => k.unpack (some v)) eq

/-- The two stores in order, with the old size measured in elements. -/
def append (k : ScalarKind) (m : Memory.State) (b : Block) (n : Nat)
    (x : k.Element) : Option Memory.State := do
  let filled ← m.store k.chunk b (Int.ofNat (arrayDataOffset + k.offset n)) (k.value x)
  filled.store .int64 b 8 (.long (UInt64.ofNat (n + 1)))

/-- A typed load of a stored element yields its exact bits, also for a
noncanonical NaN or negative zero. -/
theorem load_value {pos : Int}
    (store : m.store k.chunk b pos (k.value x) = some out) :
    out.load k.chunk b pos = some (k.value x) := by
  rw [Memory.State.load_store_same store]
  cases k with
  | byte => exact congrArg some (Memory.decode_encode_of_canonical
      (type := ScalarClight.uint8Type) rfl (cast_uint8 x))
  | float => exact congrArg some (Memory.decode_encode_of_canonical
      (type := ScalarClight.float64Type) rfl trivial)

/-- Both stores lie outside the initialized prefix. The old elements,
the appended element and the new size represent precisely `xs ++ [x]`. -/
theorem holds_append (old : k.rep.holds m xs (.pointer b Offset.zero))
    (fits : arrayDataOffset + k.offset (xs.length + 1) < UInt64.size)
    (stores : append k m b xs.length x = some out) :
    k.rep.holds out (xs ++ [x]) (.pointer b Offset.zero) := by
  obtain ⟨_, same, -, -, data⟩ := old
  cases (Value.pointer.inj same).1
  unfold append at stores
  obtain ⟨_, element, size⟩ := Option.bind_eq_some_iff.mp stores
  refine ⟨_, rfl, by simpa using fits, ?_, fun i y found => ?_⟩
  · rw [Memory.State.load_store_same size,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat (xs.length + 1))) rfl trivial]
    simp
  · rw [Memory.State.load_store_other_same_block size (Or.inl (by
      simp only [Memory.chunkSize, arrayDataOffset, Int.ofNat_eq_natCast]; omega))]
    by_cases before : i < xs.length
    · rw [Memory.State.load_store_other_same_block element (Or.inr (by
        cases k <;> simp only [ScalarKind.offset, Memory.chunkSize, Int.ofNat_eq_natCast] <;> omega))]
      exact data i y ((List.getElem?_append_left before).symm.trans found)
    · have bound := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at bound
      obtain rfl : i = xs.length := by omega
      rw [List.getElem?_concat_length] at found
      cases Option.some.inj found
      exact load_value element

/-- Neither store touches another allocation or advances the frontier. -/
theorem append_frame (stores : append k m b n x = some out) :
    out.nextBlock = m.nextBlock ∧ ∀ a, a ≠ b → m.AgreesAt out a := by
  unfold append at stores
  obtain ⟨_, element, size⟩ := Option.bind_eq_some_iff.mp stores
  exact ⟨(Memory.State.nextBlock_store size).trans (Memory.State.nextBlock_store element),
    fun _ ne => (Memory.State.store_agreesAt_of_ne ne element).trans
      (Memory.State.store_agreesAt_of_ne ne size)⟩

end ScalarArray
end CertiLean.CompCert.V318.Concrete.Runtime.Contract
