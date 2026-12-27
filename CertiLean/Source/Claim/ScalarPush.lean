/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ByteWrite
public import CertiLean.Source.Claim.ScalarPayload
public import CertiLean.Source.Claim.ScalarReserve

import all Init.Data.FloatArray.Basic

/-!
# Appending a scalar

`lean_sarray_ensure_capacity` and `lean_sarray_ensure_exclusive` select the
buffer before the write. The number of elements determines capacity, and
the element width determines the allocation size. The step below covers
both widths, any old length, and shared or exclusive storage.
-/

@[expose] public section

namespace CertiLean.Source.Model.ScalarPush

open Lean CertiLean.Runtime

variable {k : ScalarKind} {s t u : State} {a : Address} {o : HeapObject}
  {cap : Nat} {xs : List k.Element} {x : k.Element} {r q : Value} {args : List Value}

/-- `exact = false` doubles the minimum capacity only on growth. An
exclusive copy of a shared buffer with spare slots keeps its capacity. -/
def capacity (size cap : Nat) : Nat :=
  if size ≤ cap then cap else size * 2

/-- Either choice of capacity holds the complete new prefix. -/
theorem room (size cap : Nat) : size ≤ capacity size cap := by
  unfold capacity
  split <;> omega

/-- The live bytes describe exactly `xs`. The capacity counts elements. -/
def payload (k : ScalarKind) (cap : Nat) (xs : List k.Element) : Payload :=
  .scalarArray k.width xs.length cap (k.bytes xs)

/-- A fresh result has one owner and the width in its header. -/
def buffer (k : ScalarKind) (cap : Nat) (xs : List k.Element) : HeapObject :=
  { k.empty cap with payload := payload k cap xs }

/-- An append either overwrites the next unused slot or allocates. The
copy branch consumes the old reference, including its final release. -/
inductive Apply (k : ScalarKind) (s : State) (a : Address) (o : HeapObject)
    (cap : Nat) (xs : List k.Element) (x : k.Element) : State → Value → Prop
  | reuse (one : o.header.references = .singleThreaded 1) (space : xs.length + 1 ≤ cap) :
      Apply k s a o cap xs x (s.replaceObject a
        { o with payload := payload k cap (xs ++ [x]) }) (.heap a)
  | move {kept : State} (need : o.header.references.isExclusive = false ∨ cap < xs.length + 1)
      (fits : Claim.arrayDataOffset + k.offset (capacity (xs.length + 1) cap) < UInt64.size)
      (drop : ReferenceDecrement (.heap a) 1 true false none s kept) :
      Apply k s a o cap xs x
        (kept.allocate (buffer k (capacity (xs.length + 1) cap) (xs ++ [x]))).1 (.heap kept.next)

/-- A call reads an unmarked scalar array and one scalar of the same kind.
The runtime can reject a nonlinear use of a marked array. -/
def Step (k : ScalarKind) (args : List Value) (s t : State) (r : Value) : Prop :=
  ∃ a o cap xs x, args = [.heap a, .scalar (k.scalar x)] ∧ s.heap a = some o ∧
    o.header.other = k.width ∧ o.payload = payload k cap xs ∧ Apply k s a o cap xs x t r

/-- The argument representation retains every bit of the scalar. -/
theorem scalar_injective (k : ScalarKind) {x y : k.Element}
    (same : k.scalar x = k.scalar y) : x = y := by
  cases k
  · exact Scalar.uint8.inj same
  · exact Scalar.floatBits.inj same

/-- The payload fixes both the capacity and the list of elements. -/
theorem payload_injective {cap' : Nat} {ys : List k.Element}
    (same : payload k cap xs = payload k cap' ys) : cap = cap' ∧ xs = ys := by
  obtain ⟨_, _, eq, bytes⟩ := Payload.scalarArray.inj same
  exact ⟨eq, by simpa only [ScalarKind.elements_bytes] using congrArg k.elements bytes⟩

/-- The count and size decide reuse. Decrementing a scalar array is
deterministic even at the last reference since it has no child objects. -/
theorem Apply.unique (found : s.heap a = some o) (data : o.payload = payload k cap xs)
    (left : Apply k s a o cap xs x t r) (right : Apply k s a o cap xs x u q) :
    t = u ∧ r = q := by
  have leaf : o.payload.synchronousChildren? = some [] := by rw [data]; rfl
  have disjoint (one : o.header.references = .singleThreaded 1) (space : xs.length + 1 ≤ cap)
      (need : o.header.references.isExclusive = false ∨ cap < xs.length + 1) : False := by
    rw [one] at need
    exact need.elim (by decide) (Nat.not_lt_of_ge space)
  cases left <;> cases right
  · exact ⟨rfl, rfl⟩
  · exact (disjoint (by assumption) (by assumption) (by assumption)).elim
  · exact (disjoint (by assumption) (by assumption) (by assumption)).elim
  · rename_i l _ _ _ r'
    cases (l.leaf_state found leaf).trans (r'.leaf_state found leaf).symm
    exact ⟨rfl, rfl⟩

/-- A source heap and the two arguments determine the result and final heap. -/
theorem Step.unique (left : Step k args s t r) (right : Step k args s u q) : t = u ∧ r = q := by
  obtain ⟨a, o, c, ys, z, rfl, h, _, p, l⟩ := left
  obtain ⟨b, o', c', ys', z', same, h', _, p', r'⟩ := right
  obtain ⟨rfl, val, _⟩ := List.cons.inj same |>.imp Value.heap.inj List.cons.inj
  cases scalar_injective k (Value.scalar.inj val)
  cases Option.some.inj (h.symm.trans h')
  obtain ⟨rfl, rfl⟩ := payload_injective (p.symm.trans p')
  exact l.unique h p r'

/-- Neither replacement nor allocation changes any local. -/
theorem Step.reads (step : Step k args s t r) (v : FVarId) : t.read v = s.read v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, action⟩ := step
  cases action with
  | reuse => rfl
  | move _ _ drop => exact drop.preserves_read v

/-- In both branches, reading the output gives the original list followed by
the supplied scalar, with room for every element. -/
theorem Apply.output (step : Apply k s a o cap xs x t r) :
    ∃ b obj c, r = .heap b ∧ t.heap b = some obj ∧
      obj.payload = payload k c (xs ++ [x]) ∧ xs.length + 1 ≤ c := by
  cases step with
  | reuse _ enough => exact ⟨_, _, _, rfl, Heap.insert_self .., rfl, enough⟩
  | move => exact ⟨_, _, _, rfl, Heap.insert_self .., rfl, room ..⟩

/-- Appending to a well-formed heap preserves well-formedness. In particular
the byte count of the new live prefix is the width times the new length. -/
theorem Step.wellFormed {limits : RuntimeLimits} (valid : State.WellFormed limits s)
    (step : Step k args s t r) : State.WellFormed limits t := by
  obtain ⟨b, obj, c, ys, y, _, found, _, data, action⟩ := step
  cases action with
  | reuse _ enough =>
    have old := valid.validObjects _ _ found
    rw [HeapObject.Valid, data] at old
    exact State.replaceObject_wellFormed _ _ _ _ valid found
      ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, by simpa using enough, k.bytes_length _⟩
  | move _ _ drop =>
    apply State.allocate_wellFormed
    · cases drop with
      | genericHeap _ release => exact release.preserves_wellFormed _ _ _ _ valid
    · exact ⟨Nat.zero_lt_succ _, rfl, .inl rfl, by cases k <;> decide,
        by simpa using room (ys.length + 1) c, k.bytes_length _⟩

/-- The capacity used by a single byte edit is exactly scalar growth with
element size one. A precise slice has a different growth policy. -/
theorem byte_capacity (c : Nat) (ys : List UInt8) (y : UInt8) :
    (ByteWriteOp.Edit.push (α := Address) y).capacity c ys = capacity (ys.length + 1) c := by
  simp [ByteWriteOp.Edit.capacity, ByteWriteOp.Edit.result, ByteWriteOp.Edit.exactSize, capacity]

/-- Specializing to width one recovers both directions of the existing
byte-array operation, including the state after a copy and final release. -/
theorem byte_iff : Step .byte args s t r ↔ ByteWriteOp.push.Step args s t r := by
  constructor
  · rintro ⟨b, obj, c, ys, y, rfl, found, width, data, action⟩
    refine ⟨.push y, b, obj, ys, c, rfl, rfl, found, width, data, trivial, ?_⟩
    cases action with
    | reuse one enough => exact .write rfl trivial one (by simpa [ByteWriteOp.Edit.result])
    | move need fits drop =>
      rw [← byte_capacity c ys y]
      exact .copy rfl trivial (by simpa [ByteWriteOp.Edit.result] using need)
        (by rw [byte_capacity]; exact fits) drop
  · rintro ⟨e, b, obj, ys, c, eq, rfl, found, width, data, _, action⟩
    cases e with
    | slice => contradiction
    | push y =>
      refine ⟨b, obj, c, ys, y, rfl, found, width, data, ?_⟩
      cases action with
      | skip past => contradiction
      | write _ _ one enough => exact .reuse one (by simpa [ByteWriteOp.Edit.result] using enough)
      | copy _ _ need fits drop =>
        rw [byte_capacity] at fits ⊢
        exact .move (by simpa [ByteWriteOp.Edit.result] using need) fits drop

/-- Specializing the layout to doubles gives the exact bit pattern of
Lean's `FloatArray.push`, including all NaN payloads and signed zeros. -/
theorem push_bits (a : FloatArray) (x : Float) :
    ScalarKind.payload (a.push x) =
      ScalarKind.float.bytes (a.data.toList.map Float.toBits ++ [x.toBits]) := by
  cases a
  simp [ScalarKind.payload, FloatArray.push, ScalarKind.bytes]

end CertiLean.Source.Model.ScalarPush
