/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Decrement.Kind
import CertiLeanTest.Runtime.ClosureCascade

/-!
# The final `dec` of an owned local whose release reaches a closure

The state is `entered` (`CertiLeanTest.Runtime.ClosureCascade`): every local reads `.heap 0`, a
closure of count 1 whose one fixed argument names a constructor of count 1 without fields at
address 1.

* `entered_covered`, `entered_children` and `entered_kindHeap`: an owned local `x` of `entered` is
  `OwnedLocalsCovered`, the objects have present synchronous children, and every object is a
  single-threaded object whose payload the release cascade frees with closures
  (`State.KindHeap (·.Cascades true)`).
* `entered_decrementReady`: from them (`DecrementReady.of_kindHeap`), `x` is ready for its final
  `dec` with closures: the release frees the closure and then its fixed argument.
* `not_entered_decrementReady`: without closures `x` is not `DecrementReady`: the object at a final
  count is a closure, not a constructor, and its worklist is not `ReleaseReady` without closures.
* The example after them: `DecrementReady.of_cascadeHeap` is `DecrementReady.of_kindHeap` at
  constructor payloads.

Each instance is one state; the theorem holds for every frame, owned locals, local and state.
-/

namespace CertiLeanTest.Heap.DecrementKind

open Lean
open CertiLean CertiLean.Runtime
open CertiLeanTest.Runtime.ClosureCascade (start entered not_ready)
open CertiLean.CompCert.V318.Concrete.Runtime (DecrementReady)

theorem entered_read (x : FVarId) : entered.read x = some (.heap 0) := rfl

theorem entered_heap {address : Address} {object : HeapObject}
    (lookup : entered.heap address = some object) :
    (address = 0 ∧ object = ⟨⟨.singleThreaded 1, SpecialTag.closure.encode, 0⟩,
        .closure `f 2 [.heap 1]⟩) ∨
      (address = 1 ∧ object = ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩) := by
  simp only [entered, start] at lookup
  split at lookup
  · next zero => exact .inl ⟨zero, (Option.some.inj lookup).symm⟩
  · split at lookup
    · next one => exact .inr ⟨one, (Option.some.inj lookup).symm⟩
    · cases lookup

/-- An owned local of `entered` is `OwnedLocalsCovered` with the empty frame: the closure has
the one owned reference, and the constructor the one reference from the fixed argument. -/
theorem entered_covered (x : FVarId) : OwnedLocalsCovered [] [x] entered := by
  show Source.Ownership.Invariant.Entry ([x].filterMap entered.read ++ []) entered entered
  rw [List.filterMap_cons_some (entered_read x), List.filterMap_nil, List.append_nil]
  refine Source.Ownership.Invariant.Entry.refl (fun address object lookup => ?_)
    (fun address object references lookup single => ?_) (fun address member => ?_)
  · rcases entered_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases entered_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases single <;> decide
  · cases List.mem_singleton.mp member
    rfl

/-- The objects of `entered` have present synchronous children. -/
theorem entered_children : Source.Ownership.Invariant.ChildrenPresent entered := by
  intro address object lookup
  rcases entered_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨[.heap 1], rfl, fun value member => ?_⟩
    cases List.mem_singleton.mp member
    rfl
  · exact ⟨[], rfl, fun _ member => by cases member⟩

/-- Every object of `entered` is single-threaded with a payload that the release cascade frees
with closures. -/
theorem entered_kindHeap : entered.KindHeap (·.Cascades true) := by
  intro address object lookup
  rcases entered_heap lookup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨1, rfl, .inr (.inl ⟨rfl, _, _, _, rfl, by decide⟩)⟩
  · exact .inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩⟩

/-- **`DecrementReady.of_kindHeap` at `entered`.** An owned local that reads the closure is ready
for its final `dec` with closures. -/
theorem entered_decrementReady (x : FVarId) : DecrementReady x entered true :=
  DecrementReady.of_kindHeap (entered_covered x) List.mem_cons_self entered_children
    entered_kindHeap fun _ cascades => cascades

/-- Without closures a local that reads the closure is not `DecrementReady`. -/
theorem not_entered_decrementReady (x : FVarId) : ¬ DecrementReady x entered := by
  intro ready
  rcases ready (entered_read x) rfl .singleThreaded with
    ⟨_, _, _, payload, _⟩ | ⟨_, released⟩
  · cases payload
  · exact not_ready ((ReleaseReadyExcept.nil_iff.mp released).of_heap_eq rfl rfl)

/-- `DecrementReady.of_cascadeHeap` is `DecrementReady.of_kindHeap` at constructor payloads. -/
example {frame : List Value} {owned : List FVarId} {objectId : FVarId} {source : State}
    (ready : OwnedLocalsCovered frame owned source) (member : objectId ∈ owned)
    (children : Source.Ownership.Invariant.ChildrenPresent source)
    (cascade : source.CascadeHeap) : DecrementReady objectId source :=
  DecrementReady.of_kindHeap ready member children cascade.kindHeap fun _ constructor =>
    .inl constructor

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms entered_covered entered_children entered_kindHeap entered_decrementReady
  not_entered_decrementReady

end CertiLeanTest.Heap.DecrementKind
