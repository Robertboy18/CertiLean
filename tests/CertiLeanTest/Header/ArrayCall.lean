/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim.ArrayCall
import CertiLean.Contract.Array.Push
import CertiLean.Tactic.Axioms

/-!
# NON-VACUITY of the `Array` steps of the source model

* `literal_one`, `literal_two`: the steps of `#[a]` and `#[a, b]` exist from every state with the
  invariant, for every object values `a` and `b`, and their result represents the list; both are
  instances of `literal_exists`, which covers every literal length.
* `literal_size`: from the empty state, `#[1, 2]` (tagged values) runs, and `Array.size` of the
  result steps to the tagged 2.
* `setBang_no_call`: `Array.set!` is outside both tables, so it has no call at
  `prims.withArrayCalls`: a body that calls it has no source run (a pin of what is still outside).
* `getBang_outside_no_step`: a read with a default value (`Array.get!Internal`) at an index that is
  not below the size has no step: the C function prints a message there.
* `push_shared_no_step`: a push on an array whose count is not the single-threaded 1 has no
  step (the copying branch of `lean_array_push` is outside the source model).
* `memory_literal_two`: in memory, from `Memory.empty`, the model of
  `lean_mk_empty_array_with_capacity 2` and two calls of `lean_array_push` under its contract on
  the boxed scalars 0 and 1 give an array object that represents them at a valid block (an
  instance of `Contract.arrayLiteral_exists`, which covers every list).
-/

namespace CertiLeanTest.Header.ArrayCall

open Lean CertiLean.Runtime CertiLean.Source.Model

/-- **`#[a]` runs.** From every state with the invariant, for every object value `a`, the steps
of `#[a]` (`Array.mkEmpty 1`, then one push, as the compiler emits it) exist and the result represents `[a]`. -/
theorem literal_one (t : Value) {s : State} (hs : Inv s) {a : Value} (object : a.IsObject) :
    ∃ s₁ s', ArrayOp.mkEmpty.Step [t, .tagged 1] s s₁ (.heap s.next) ∧
      Pushes t [a] s₁ (.heap s.next) s' (.heap s.next) ∧ ArrayRep Same s' [a] (.heap s.next) :=
  let ⟨s₁, s', alloc, pushes, _, rep, _⟩ :=
    literal_exists (.inl rfl) t hs (xs := [a]) (by simpa using object) (by simp [CapacityFits])
  ⟨s₁, s', alloc, pushes, rep⟩

/-- **`#[a, b]` runs.** From every state with the invariant, for every object values `a` and `b`,
the steps of `#[a, b]` exist and the result represents `[a, b]`. -/
theorem literal_two (t : Value) {s : State} (hs : Inv s) {a b : Value} (objectA : a.IsObject)
    (objectB : b.IsObject) :
    ∃ s₁ s', ArrayOp.mkEmpty.Step [t, .tagged 2] s s₁ (.heap s.next) ∧
      Pushes t [a, b] s₁ (.heap s.next) s' (.heap s.next) ∧
      ArrayRep Same s' [a, b] (.heap s.next) :=
  let ⟨s₁, s', alloc, pushes, _, rep, _⟩ :=
    literal_exists (.inl rfl) t hs (xs := [a, b]) (by simp [objectA, objectB])
      (by simp [CapacityFits])
  ⟨s₁, s', alloc, pushes, rep⟩

/-- **`#[1, 2]` then `Array.size` from the empty state.** The literal of two tagged values, built
from `Array.emptyWithCapacity 2`, runs from `State.empty`, and `Array.size` of its result steps to the tagged 2. -/
theorem literal_size (t : Value) :
    ∃ s₁ s', ArrayOp.emptyWithCapacity.Step [t, .tagged 2] State.empty s₁ (.heap 0) ∧
      Pushes t [.tagged 1, .tagged 2] s₁ (.heap 0) s' (.heap 0) ∧
      ArrayOp.size.Step [t, .heap 0] s' s' (.tagged 2) :=
  let ⟨s₁, s', alloc, pushes, _, rep, _⟩ :=
    literal_exists (.inr rfl) t inv_empty (xs := [.tagged 1, .tagged 2]) (by simp [Value.IsObject])
      (by simp [CapacityFits])
  ⟨s₁, s', alloc, pushes, ArrayOp.size_exists t rep (by decide)⟩

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- **`Array.set!` has no call.** It is neither in `Source.primNames` nor in the `Array` table. -/
theorem setBang_no_call {vs : List Value} {s s' : State} {r : Value} :
    ¬ prims.withArrayCalls.call ``Array.set! vs s s' r :=
  not_call_withArrayCalls_prims (by decide +kernel) (by decide +kernel)

/-- **A read with a default value at an index that is not below the size has no step.** -/
theorem getBang_outside_no_step {t d r : Value} {a : Address} {s s' : State} {o : HeapObject}
    {n c i : Nat} {elements : List Value} (found : s.heap a = some o)
    (payload : o.payload = .array n c elements) (outside : n ≤ i) :
    ¬ ArrayOp.getBang.Step [t, d, .heap a, .tagged i] s s' r := by
  rintro ⟨_, a', o', n', _, _, i', _, same, found', payload', below, -⟩
  obtain ⟨-, -, rfl, rfl⟩ : _ ∧ _ ∧ a = a' ∧ i = i' := by simpa using same
  rw [found] at found'
  cases found'
  rw [payload] at payload'
  cases payload'
  omega

/-- **A push on a shared array has no step.** -/
theorem push_shared_no_step {t v r : Value} {a : Address} {s s' : State} {o : HeapObject}
    (found : s.heap a = some o) (shared : o.header.references ≠ .singleThreaded 1) :
    ¬ ArrayOp.push.Step [t, .heap a, v] s s' r := by
  rintro ⟨_, a', o', _, _, _, _, same, found', exclusive, -⟩
  obtain ⟨-, rfl, -⟩ : _ ∧ a = a' ∧ _ := by simpa using same
  rw [found] at found'
  cases found'
  exact shared exclusive

/-- **`#[0, 1]` in memory.** From the empty memory, the model of
`lean_mk_empty_array_with_capacity` at capacity 2 and two calls of `lean_array_push` under the
contract, on the boxed scalars 0 and 1 (the words 1 and 3), give an array object that represents
them by `arrayRep valueRep`. -/
theorem memory_literal_two :
    ∃ allocated finalMemory,
      CertiLean.Source.Claim.arrayAllocationMemory CertiLean.CompCert.V318.Concrete.Memory.empty
          2 = some allocated ∧
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushes
          (.pointer CertiLean.CompCert.V318.Concrete.Memory.empty.nextBlock
            CertiLean.CompCert.V318.Concrete.Offset.zero)
          [.long 1, .long 3] allocated finalMemory ∧
      (CertiLean.Source.Claim.arrayRep CertiLean.Source.Claim.valueRep).holds finalMemory
        [.long 1, .long 3]
        (.pointer CertiLean.CompCert.V318.Concrete.Memory.empty.nextBlock
          CertiLean.CompCert.V318.Concrete.Offset.zero) ∧
      finalMemory.validBlock CertiLean.CompCert.V318.Concrete.Memory.empty.nextBlock :=
  let ⟨allocated, finalMemory, equation, pushes, holds, valid, _⟩ :=
    CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayLiteral_exists _ [.long 1, .long 3]
      (by decide) fun y mem => by simp at mem; rcases mem with rfl | rfl <;> trivial
  ⟨allocated, finalMemory, equation, pushes, holds, valid⟩

/--
info: #assert_axioms: checked 18, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms literal_one literal_two literal_size setBang_no_call getBang_outside_no_step
  push_shared_no_step
  ArrayOp.Step.frame ArrayOp.Step.wellFormed ArrayOp.Step.unique ArrayOp.push_rep
  ArrayOp.size_rep ArrayRep.unique call_withArrayCalls_prims
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayPushInPlace.result_rep
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.includesOf_arrayPush memory_literal_two
  CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayPushes_exists
  CertiLean.Source.Claim.arrayAllocationMemory_exists

end CertiLeanTest.Header.ArrayCall
