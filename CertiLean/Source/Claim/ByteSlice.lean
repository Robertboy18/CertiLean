/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.ByteArrayCall
public import Std.Data.ByteSlice

import all Std.Data.ByteSlice

/-!
# Reading a byte slice

A slice carries a buffer and two tagged positions. They describe a half-open
range, possibly empty. Both arguments may refer to the same buffer or slice.
-/

@[expose] public section

open CertiLean.Runtime

namespace CertiLean.Source.Model.SliceRead

/-- The three object fields of a slice and the selected bytes in its backing array. -/
def At (s : State) (a : Address) (xs : ByteArray) : Prop :=
  ∃ o b i j p n c bytes,
    s.heap a = some o ∧ o.payload = .constructor [.heap b, .tagged i, .tagged j] [] [] ∧
    s.heap b = some p ∧ p.payload = .scalarArray 1 n c bytes ∧
    i ≤ j ∧ j ≤ bytes.length ∧ j < bound ∧ xs = (ByteArray.mk bytes.toArray).extract i j

/-- Allocating the three fields gives the requested view of any resident buffer. -/
theorem At.allocate {s : State} {b : Address} {p : HeapObject} {n c i j : Nat}
    {bytes : List UInt8} (old : b < s.next) (found : s.heap b = some p)
    (payload : p.payload = .scalarArray 1 n c bytes) (ordered : i ≤ j)
    (inside : j ≤ bytes.length) (small : j < bound) :
    At (s.allocate ⟨⟨.singleThreaded 1, 0, 3⟩,
      .constructor [.heap b, .tagged i, .tagged j] [] []⟩).1 s.next
      ((ByteArray.mk bytes.toArray).extract i j) :=
  ⟨_, _, _, _, _, _, _, _, State.allocate_lookup s _, rfl,
    (s.allocate_preserves_lookup _ b (Nat.ne_of_lt old)).trans found, payload, ordered, inside, small, rfl⟩

/-- A slice's fields and its backing array uniquely determine the selected bytes. -/
theorem At.unique {s : State} {a : Address} {xs ys : ByteArray}
    (left : At s a xs) (right : At s a ys) : xs = ys := by
  obtain ⟨o, b, i, j, p, n, c, bytes, first, fields, buffer, payload, -, -, -, rfl⟩ := left
  obtain ⟨o', b', i', j', p', n', c', bytes', first', fields', buffer', payload', -, -, -, rfl⟩ :=
    right
  obtain rfl := Option.some.inj (first.symm.trans first')
  cases fields.symm.trans fields'
  obtain rfl := Option.some.inj (buffer.symm.trans buffer')
  cases payload.symm.trans payload'
  rfl

/-- Comparing two borrowed byte slices returns a scalar Boolean and leaves the heap unchanged. -/
def Step (vs : List Value) (s s' : State) (r : Value) : Prop :=
  ∃ a b xs ys, vs = [.heap a, .heap b] ∧ At s a xs ∧ At s b ys ∧
    s' = s ∧ r = .scalar (.uint8 (xs == ys).toUInt8)

/-- The upper endpoint of a Lean slice is its start plus its size. -/
theorem bytes (x : ByteSlice) :
    x.byteArray.extract x.start x.stop = x.toByteArray := by
  rw [ByteSlice.toByteArray, ByteSlice.size, Nat.add_sub_of_le x.start_le_stop]

/-- On every represented pair of slices the step returns Lean's own comparison. -/
theorem Step.beq {s : State} {a b : Address} {x y : ByteSlice}
    (left : At s a (x.byteArray.extract x.start x.stop))
    (right : At s b (y.byteArray.extract y.start y.stop)) :
    Step [.heap a, .heap b] s s (.scalar (.uint8 (ByteSlice.beq x y).toUInt8)) := by
  rw [bytes] at left right
  exact ⟨_, _, _, _, rfl, left, right, rfl, rfl⟩

/-- Comparing the same two views in a fixed heap always gives the same Boolean. -/
theorem Step.unique {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (first : Step vs s s₁ r₁) (second : Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  obtain ⟨a, b, xs, ys, rfl, left, right, rfl, rfl⟩ := first
  obtain ⟨a', b', xs', ys', same, left', right', rfl, rfl⟩ := second
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using same
  rw [left.unique left', right.unique right']
  exact ⟨rfl, rfl⟩

end CertiLean.Source.Model.SliceRead
