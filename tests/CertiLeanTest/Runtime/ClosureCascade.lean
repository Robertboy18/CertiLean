/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseReady
import CertiLean.Tactic.Axioms

/-!
# The release cascade through a closure

The heap holds a closure of count 1 at address 0 whose one fixed argument names a constructor of
count 1 without fields at address 1. The worklist `[.heap 0]` is `ReleaseReady` with closures
(`ReleaseReady.of_allocated`) and not `ReleaseReady` without them (the default, where every
counted object that the worklist reaches is a constructor). After the final release of the
closure, its fixed argument is a `ReleaseReady` worklist (`ReleaseReady.final`), and the release
frees the closure and then the constructor. With the closure in a local, that local is an owned
local that is `OwnedLocalsReady` with closures (`ownedReady`, the entry fact of the closure route
`ClosureOwnedBodyReady`, whose decrements may free closures) and not without them
(`not_ownedReady`). These are single examples; the theorems hold for every worklist and state.
-/

open CertiLean.Runtime

namespace CertiLeanTest.Runtime.ClosureCascade

/-- The closure at address 0, of count 1 and arity 2, holds the constructor at address 1 as its
one fixed argument. -/
def start : State where
  locals := fun _ => none
  heap := fun address =>
    if address = 0 then
      some ⟨⟨.singleThreaded 1, SpecialTag.closure.encode, 0⟩, .closure `f 2 [.heap 1]⟩
    else if address = 1 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else none
  next := 2

/-- The worklist of the closure is `ReleaseReady` with closures. -/
theorem ready : ReleaseReady start [.heap 0] true := by
  apply ReleaseReady.of_allocated
  · intro address member
    simp only [List.mem_singleton, Value.heap.injEq] at member
    subst member
    rfl
  · intro holder address object lookup named
    simp only [start] at lookup
    split at lookup
    · cases lookup
      obtain ⟨_, ⟨⟩, member⟩ := Payload.refsTo_pos named
      simp only [List.mem_singleton, Value.heap.injEq] at member
      subst member
      rfl
    · split at lookup
      · cases lookup
        simp [Payload.refsTo] at named
      · cases lookup
  · intro address object lookup
    simp only [start] at lookup
    split at lookup
    · next zero =>
        subst zero
        cases lookup
        exact .inr (.inr ⟨1, rfl, .inr (.inl ⟨rfl, _, _, _, rfl, by decide⟩), by decide⟩)
    · split at lookup
      · next one =>
          subst one
          cases lookup
          exact .inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, by decide⟩)
      · cases lookup

/-- Without closures the worklist of the closure is not `ReleaseReady`: the closure is counted. -/
theorem not_ready : ¬ ReleaseReady start [.heap 0] := by
  intro ready
  obtain ⟨object, lookup, counted⟩ := ready 0 (.root (List.mem_singleton_self _))
  simp only [start, ↓reduceIte, Option.some.injEq] at lookup
  subst lookup
  rcases counted with uncounted | stuck | ⟨_, _, ⟨_, _, _, payload⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ |
      ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩, _⟩
  · cases uncounted
  · cases stuck
  · cases payload

/-- The closure is an `ArgumentsReady` argument with closures: the heap is below its frontier,
single-threaded, and its closure names an allocated address only. -/
theorem argumentsReady : ArgumentsReady [.heap 0] start true := by
  refine ⟨ready, fun address object lookup => ?_, fun address object lookup => ?_,
    fun lookup named => ?_⟩ <;> simp only [start] at lookup
  · split at lookup
    · next zero => subst zero; decide
    · split at lookup
      · next one => subst one; decide
      · cases lookup
  · split at lookup
    · cases lookup
      exact .inr ⟨1, rfl⟩
    · split at lookup
      · cases lookup
        exact .inr ⟨1, rfl⟩
      · cases lookup
  · split at lookup
    · cases lookup
      obtain ⟨_, ⟨⟩, member⟩ := Payload.refsTo_pos named
      simp only [List.mem_singleton, Value.heap.injEq] at member
      subst member
      decide
    · split at lookup
      · cases lookup
        simp [Payload.refsTo] at named
      · cases lookup

/-- The heap of `start` with the closure in every local. -/
def entered : State :=
  { start with locals := fun _ => some (.heap 0) }

/-- A local that holds the closure is an owned local that is `OwnedLocalsReady` with closures. -/
theorem ownedReady (x : Lean.FVarId) : OwnedLocalsReady [x] [] entered true :=
  OwnedLocalsReady.of_arguments (by
    simpa [entered, State.read] using argumentsReady.of_heap_eq (state' := entered) rfl rfl)

/-- Without closures that local is not `OwnedLocalsReady`: the closure is counted. -/
theorem not_ownedReady (x : Lean.FVarId) : ¬ OwnedLocalsReady [x] [] entered := by
  intro owned
  have localsReady : ReleaseReady entered [.heap 0] := by
    simpa [LocalsReady, entered, State.read] using owned.1
  exact not_ready (localsReady.of_heap_eq rfl rfl)

/-- After the final release of the closure, its fixed argument is a `ReleaseReady` worklist. -/
example : ReleaseReady (start.eraseObject 0) [.heap 1] true :=
  ready.final (children := [.heap 1]) rfl (fun address object lookup => by
    simp only [start] at lookup
    split at lookup
    · next zero => subst zero; decide
    · split at lookup
      · next one => subst one; decide
      · cases lookup) .singleThreaded rfl

/-- The release frees the closure, then its fixed argument. -/
example : SynchronousRelease [.heap 0] start [] ((start.eraseObject 0).eraseObject 1) :=
  .tail (.final rfl .singleThreaded rfl) (.tail (.final rfl .singleThreaded rfl) (.refl _ _))

/-- The parent and child of `State.parentChild` are also `ReleaseReady` with closures. -/
example (locals : Lean.FVarId → Option Value) :
    ReleaseReady (State.parentChild locals) [.heap 0] true :=
  (State.parentChild_releaseReady locals).closures_true

/-- Arguments and owned locals that are ready without closures are ready with them. -/
example {arguments : List Value} {state : State} (ready : ArgumentsReady arguments state) :
    ArgumentsReady arguments state true :=
  ready.closures_true

example {owned borrowed : List Lean.FVarId} {state : State}
    (ready : OwnedLocalsReady owned borrowed state) : OwnedLocalsReady owned borrowed state true :=
  ready.closures_true

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms ready not_ready argumentsReady ownedReady not_ownedReady

end CertiLeanTest.Runtime.ClosureCascade
