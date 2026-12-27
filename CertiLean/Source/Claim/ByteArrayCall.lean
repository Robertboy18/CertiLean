/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release
public import CertiLean.Source.Claim.ArrayCall

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The source step of `ByteArray.mk`

`ByteArray.mk` is the extern `lean_byte_array_mk` (`Init/Data/ByteArray/Basic.lean`): it allocates
a scalar array with one-byte elements whose size and capacity are the size of the array argument
(`lean_alloc_sarray(1, sz, sz)`, lean.h), stores the unboxed elements of the argument as its bytes
and releases the argument (`lean_dec`). An `Array UInt8` holds boxed bytes.

* `byteArrayObject bytes`: the object of `lean_alloc_sarray(1, n, n)` holding the `n` bytes
  `bytes`: the single-threaded count one and the tag `LeanScalarArray` with `m_other = 1` of
  `lean_set_st_header`.
* `ByteArrayMkStep values state state' result`: the call on the array object at `address`, whose
  elements are the boxed bytes `bytes`, allocates `byteArrayObject bytes` at the next address and
  then releases the array (`SynchronousRelease` of the worklist `[.heap address]`).
* `Primitives.withByteArrayCalls p`: the primitives `p` with the step of `ByteArray.mk` added.
* `ByteArrayMkStep.frame`: the step returns the new object, keeps every other object of the heap
  except the array, keeps the locals and the heap below the next address; for every release of the
  array, whatever its count.
* `byteArrayMkStep_of_final`: a step exists from every state with an array of boxed bytes of count
  one.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The object of `lean_alloc_sarray(1, bytes.length, bytes.length)` holding `bytes`: the
single-threaded count one and the tag `LeanScalarArray` with `m_other = 1` (the element size) of
`lean_set_st_header`, and the payload of size and capacity `bytes.length`. -/
def byteArrayObject (bytes : List UInt8) : HeapObject where
  header := { references := .singleThreaded 1, tag := SpecialTag.scalarArray.encode, other := 1 }
  payload := .scalarArray 1 bytes.length bytes.length bytes

/-- A byte array object made by `lean_alloc_sarray` is valid. -/
theorem byteArrayObject_valid (bytes : List UInt8) :
    (byteArrayObject bytes).Valid RuntimeLimits.lean64 :=
  ⟨by simp [byteArrayObject, RefCount.Live], rfl, Or.inl rfl, by decide, Nat.le_refl _,
    (Nat.one_mul _).symm⟩

/-- **The step of `ByteArray.mk`** (`lean_byte_array_mk`): the only argument is the array object
at `address`, whose elements are the boxed bytes `bytes`; the call allocates
`byteArrayObject bytes` and returns it, then releases the array. -/
def ByteArrayMkStep (values : List Value) (state state' : State) (result : Value) : Prop :=
  ∃ (address : Address) (object : HeapObject) (capacity : Nat) (bytes : List UInt8)
    (middle : State),
    values = [.heap address] ∧ state.heap address = some object ∧
      object.payload = .array bytes.length capacity (bytes.map fun byte => .tagged byte.toNat) ∧
      (middle, result) = state.allocate (byteArrayObject bytes) ∧
      SynchronousRelease [.heap address] middle [] state'

/-- The primitives `p` with the step of `ByteArray.mk` added to its calls. -/
def _root_.CertiLean.Runtime.Primitives.withByteArrayCalls (p : Primitives) : Primitives :=
  { p with call := fun f vs s s' r => p.call f vs s s' r ∨ (f = ``ByteArray.mk ∧
      ByteArrayMkStep vs s s' r) }

/-- `ByteArray.mk` is neither a modeled extern nor an `Array` call of the table. -/
theorem byteArrayMk_not_mem :
    ``ByteArray.mk ∉ primNames ∧ ``ByteArray.mk ∉ ArrayOp.all.map ArrayOp.name := by
  decide +kernel

/-- The release of an array object whose elements are boxed bytes changes no other object: a
step that does not free it leaves the heap or changes the count of the array only, the final step
erases the array and leaves the boxed bytes on the worklist, which take no step on the heap. -/
theorem heap_of_taggedArray {state state' : State} {address : Address} {object : HeapObject}
    {size capacity : Nat} {bytes : List UInt8} (lookup : state.heap address = some object)
    (payload_eq : object.payload = .array size capacity (bytes.map fun byte => .tagged byte.toNat))
    (release : SynchronousRelease [.heap address] state [] state') {other : Address}
    (ne : other ≠ address) : state'.heap other = state.heap other := by
  have tagged : ∀ {worklist worklist' : List Value} {state state' : State},
      SynchronousRelease worklist state worklist' state' →
        (∀ value ∈ worklist, ∃ word, value = .tagged word) → state' = state := by
    intro worklist worklist' state state' release
    induction release with
    | refl => exact fun _ => rfl
    | tail step _ induction =>
        intro words
        cases step with
        | tagged => exact induction fun value member => words value (List.mem_cons_of_mem _ member)
        | uncounted => obtain ⟨_, ⟨⟩⟩ := words _ (List.mem_cons_self ..)
        | nonfinal => obtain ⟨_, ⟨⟩⟩ := words _ (List.mem_cons_self ..)
        | final => obtain ⟨_, ⟨⟩⟩ := words _ (List.mem_cons_self ..)
  cases release with
  | tail step rest =>
      cases step with
      | uncounted => rw [tagged rest (by simp)]
      | nonfinal =>
          rw [tagged rest (by simp)]
          exact Heap.insert_other _ _ _ _ ne
      | final found _ children =>
          obtain rfl := Option.some.inj (found.symm.trans lookup)
          rw [payload_eq] at children
          obtain rfl := Option.some.inj children
          rw [tagged rest fun value member => by
            rw [List.append_nil] at member
            obtain ⟨byte, -, rfl⟩ := List.mem_map.mp member
            exact ⟨_, rfl⟩]
          exact Heap.erase_other _ _ _ ne

/-- **The frame of the step of `ByteArray.mk`.** From a state whose heap lies below its next
address, a step of `ByteArray.mk` on the array at `address` of the boxed bytes `bytes` returns the
object at the next address, which is `byteArrayObject bytes` after the step, keeps every object at
an address other than the array and the next address, the locals, and the heap below the next
address, whatever the count of the array. -/
theorem ByteArrayMkStep.frame {values : List Value} {state state' : State} {result : Value}
    (step : ByteArrayMkStep values state state' result) (below : state.HeapBelowNext) :
    ∃ (address : Address) (object : HeapObject) (capacity : Nat) (bytes : List UInt8),
      values = [.heap address] ∧ state.heap address = some object ∧
      object.payload = .array bytes.length capacity (bytes.map fun byte => .tagged byte.toNat) ∧
      result = .heap state.next ∧ state'.heap state.next = some (byteArrayObject bytes) ∧
      (∀ other, other ≠ address → other ≠ state.next → state'.heap other = state.heap other) ∧
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ state'.HeapBelowNext := by
  obtain ⟨address, object, capacity, bytes, middle, rfl, lookup, payload_eq, allocated, release⟩ :=
    step
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
  have ne : address ≠ state.next := Nat.ne_of_lt (below address object lookup)
  have lookup' : (state.allocate (byteArrayObject bytes)).1.heap address = some object := by
    rw [State.allocate_preserves_lookup _ _ _ ne]
    exact lookup
  refine ⟨address, object, capacity, bytes, rfl, lookup, payload_eq, rfl, ?_, ?_, ?_, ?_⟩
  · rw [heap_of_taggedArray lookup' payload_eq release (Ne.symm ne)]
    exact State.allocate_lookup _ _
  · intro other ne₁ ne₂
    rw [heap_of_taggedArray lookup' payload_eq release ne₁,
      State.allocate_preserves_lookup _ _ _ ne₂]
  · intro fvarId
    rw [release.preserves_read fvarId]
    rfl
  · exact release.preserves_heapBelowNext (State.allocate_heapBelowNext _ _ below)

/-- **A step of `ByteArray.mk` exists** from every state whose heap lies below its next address
with an array object of count one (`RefCount.Final`) whose elements are boxed bytes: the
allocation, then the final release of the array, which erases it. -/
theorem byteArrayMkStep_of_final {state : State} {address : Address} {object : HeapObject}
    {capacity : Nat} {bytes : List UInt8} (below : state.HeapBelowNext)
    (lookup : state.heap address = some object) (final : object.header.references.Final)
    (payload_eq :
      object.payload = .array bytes.length capacity (bytes.map fun byte => .tagged byte.toNat)) :
    ByteArrayMkStep [.heap address] state
      ((state.allocate (byteArrayObject bytes)).1.eraseObject address) (.heap state.next) := by
  have ne : address ≠ state.next := Nat.ne_of_lt (below address object lookup)
  have lookup' : (state.allocate (byteArrayObject bytes)).1.heap address = some object := by
    rw [State.allocate_preserves_lookup _ _ _ ne]
    exact lookup
  have tagged : ∀ (words : List UInt8) (state : State),
      SynchronousRelease (words.map fun byte => .tagged byte.toNat) state [] state := by
    intro words state
    induction words with
    | nil => exact .refl _ _
    | cons byte words induction => exact .tail (.tagged _ _ _) induction
  refine ⟨address, object, capacity, bytes, _, rfl, lookup, payload_eq, rfl, ?_⟩
  refine .tail (.final (children := bytes.map fun byte => .tagged byte.toNat) lookup' final
    (by rw [payload_eq]; rfl)) ?_
  rw [List.append_nil]
  exact tagged bytes _

end CertiLean.Source.Model
