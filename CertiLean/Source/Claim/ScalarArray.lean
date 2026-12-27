/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Basic
public import CertiLean.Source.Claim.ExactCall

/-!
# Reading scalar arrays

A scalar array stores bytes and counts elements. The byte and binary64 instances
use the same size and indexed read steps. A size and an index are either a tagged
natural or an unsigned machine word. Only the bound proof is erased.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Memory (natOfBytes)

/-- The two element formats of `lean_sarray_object` used by Lean. -/
inductive ScalarKind where
  | byte
  | float

namespace ScalarKind

/-- A floating-point read preserves all bits, including NaN payloads. -/
abbrev Element : ScalarKind → Type
  | .byte => UInt8
  | .float => UInt64

/-- Size of one element in bytes. -/
def width : ScalarKind → Nat
  | .byte => 1
  | .float => 8

/-- Byte offset relative to `m_data`. -/
abbrev offset : ScalarKind → Nat → Nat
  | .byte, n => n
  | .float, n => 8 * n

/-- The scalar returned in impure LCNF. -/
def scalar : (k : ScalarKind) → k.Element → Scalar
  | .byte, b => .uint8 b
  | .float, bits => .floatBits bits

/-- Read each complete little-endian element of the source payload. -/
def elements : (k : ScalarKind) → List UInt8 → List k.Element
  | .byte, bytes => bytes
  | .float, bytes => (List.range (bytes.length / 8)).map fun i =>
      UInt64.ofNat (natOfBytes ((bytes.drop (8 * i)).take 8))

/-- A well-formed payload has exactly the stated number of elements. -/
theorem length {k : ScalarKind} {bytes : List UInt8} {size : Nat}
    (valid : bytes.length = k.width * size) : (k.elements bytes).length = size := by
  cases k with
  | byte => exact valid.trans (Nat.one_mul _)
  | float =>
    change ((List.range (bytes.length / 8)).map fun i =>
      UInt64.ofNat (natOfBytes ((bytes.drop (8 * i)).take 8))).length = size
    rw [List.length_map, List.length_range, valid, width, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

end ScalarKind

/-- `get` takes and `size` returns a tagged natural, `uget` and `usize` a raw `size_t`. -/
inductive ScalarIndex where
  | boxed
  | word

namespace ScalarIndex

/-- The first number without this form on LP64. -/
def limit : ScalarIndex → Nat
  | .boxed => bound
  | .word => UInt64.size

/-- The index argument, and the result of the size, in impure LCNF. -/
def source : ScalarIndex → Nat → Value
  | .boxed, i => .tagged i
  | .word, i => .scalar (.usize (UInt64.ofNat i))

/-- Indices within the representation bound cannot alias by truncation. -/
theorem injective {idx : ScalarIndex} {i j : Nat} (hi : i < idx.limit) (hj : j < idx.limit)
    (same : idx.source i = idx.source j) : i = j := by
  cases idx with
  | boxed => exact Value.tagged.inj same
  | word =>
    have eq := congrArg UInt64.toNat (Scalar.usize.inj (Value.scalar.inj same))
    rwa [UInt64.toNat_ofNat_of_lt' hi, UInt64.toNat_ofNat_of_lt' hj] at eq

end ScalarIndex

/-- Reading the size returns the element count in the form `form`, which has to hold it. -/
def ScalarKind.Size (k : ScalarKind) (form : ScalarIndex) (vs : List Value) (s s' : State)
    (r : Value) : Prop :=
  ∃ a o n c bytes, vs = [.heap a] ∧ s.heap a = some o ∧
    o.payload = .scalarArray k.width n c bytes ∧ n < form.limit ∧ s' = s ∧ r = form.source n

/-- The header at the argument's address determines the size. -/
theorem ScalarKind.Size.unique {k : ScalarKind} {form : ScalarIndex} {vs : List Value}
    {s s₁ s₂ : State} {r₁ r₂ : Value} (one : k.Size form vs s s₁ r₁)
    (two : k.Size form vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  obtain ⟨a, o, _, _, _, rfl, found, payload, -, rfl, rfl⟩ := one
  obtain ⟨a', _, _, _, _, same, found', payload', -, rfl, rfl⟩ := two
  obtain rfl : a = a' := by simpa using same
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [payload] at payload'
  cases payload'
  exact ⟨rfl, rfl⟩

/-- An indexed read from a scalar array. The third value stands for the erased proof. -/
def ScalarKind.Get (k : ScalarKind) (idx : ScalarIndex) (vs : List Value) (s s' : State)
    (r : Value) : Prop :=
  ∃ a o n c bytes i p x, vs = [.heap a, idx.source i, p] ∧ s.heap a = some o ∧
    o.payload = .scalarArray k.width n c bytes ∧ i < idx.limit ∧
    (k.elements bytes)[i]? = some x ∧ s' = s ∧ r = .scalar (k.scalar x)

/-- At a fixed address and index both index conventions select a unique element. -/
theorem ScalarKind.Get.unique {k : ScalarKind} {idx : ScalarIndex} {vs : List Value}
    {s s₁ s₂ : State} {r₁ r₂ : Value} (one : k.Get idx vs s s₁ r₁)
    (two : k.Get idx vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  obtain ⟨a, _, _, _, _, i, _, _, rfl, found, payload, hi, got, rfl, rfl⟩ := one
  obtain ⟨b, _, _, _, _, j, _, _, same, found', payload', hj, got', rfl, rfl⟩ := two
  have pair := List.cons.inj same
  obtain rfl := Value.heap.inj pair.1
  obtain rfl := ScalarIndex.injective hi hj (List.cons.inj pair.2).1
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [payload] at payload'
  cases payload'
  obtain rfl := Option.some.inj (got.symm.trans got')
  exact ⟨rfl, rfl⟩

end CertiLean.Source.Model
