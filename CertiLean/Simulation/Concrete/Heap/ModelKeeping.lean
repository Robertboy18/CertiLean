/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Simulation.Concrete.Body.Once.Read
public import CertiLean.Source.Model

/-!
# The source primitives keep uncounted objects

The primitives of the source models of certify keep every uncounted object uncounted and the heap
below its frontier (`Primitives.KeepsUncounted`), for every program and run:

* `Source.Model.prims_keepsUncounted`: the literals, modeled externs, boxing and unboxing and
  reference decrements of `Source.Model.prims` (their partial applications, closure applications,
  `reset` and `reuse` are empty);
* `Primitives.KeepsUncounted.withPartialApply`: a concrete partial application allocates its closure
  at the frontier;
* `Primitives.KeepsUncounted.withWarmCells`: a warm read of a once-cell keeps the state.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- **Partial applications keep uncounted objects.** Replacing the partial applications of
primitives that keep uncounted objects by the concrete one (`closurePartialApply`) keeps them: it
allocates the closure at the frontier (`closurePartialApply_iff`). -/
theorem Primitives.KeepsUncounted.withPartialApply {primitives : Primitives}
    (keep : primitives.KeepsUncounted) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsUncounted :=
  { keep with
    partialApply := fun step => by
      obtain ⟨_, _, _, _, rfl, _⟩ := closurePartialApply_iff.mp step
      exact State.allocate_keepsBelow _ (HeapObject.initialClosure _ _ _) }

/-- **Warm reads keep uncounted objects.** Answering the calls of the names with a stored value in
`cells` by warm reads (`WarmCellRead`) keeps the uncounted objects of primitives that keep them: a
warm read keeps the state. -/
theorem Primitives.KeepsUncounted.withWarmCells {primitives : Primitives}
    (keep : primitives.KeepsUncounted) (cells : Name → Option Value) :
    (primitives.withWarmCells cells).KeepsUncounted :=
  { keep with
    call := fun step => by
      dsimp only [Primitives.withWarmCells] at step
      split at step
      · cases step
        exact State.keepsBelow_refl _
      · exact keep.call step }

/-- **The source primitives keep uncounted objects.** Every step of `Source.Model.prims` other than
a deletion, from a state below its heap frontier, keeps the heap below its frontier and every
uncounted object uncounted: an immediate literal, a tagged box and an unboxing keep the state, a
large literal and a boxed scalar allocate at the frontier (`State.allocate_keepsBelow`), a modeled
extern grows the heap, increments its result, or increments one count and drops it without a
release before it grows the heap (`Source.Model.Prim.frame`, `Increment.keepsUncounted`, and
`RefCount.decrementNonfinal` keeps `.uncounted`), and a reference decrement keeps them
(`ReferenceDecrement.preserves_heapBelowNext`, `ReferenceDecrement.keepsUncounted`). -/
theorem _root_.CertiLean.Source.Model.prims_keepsUncounted :
    Source.Model.prims.KeepsUncounted where
  literal step := by
    cases step with
    | natMPZ | string => exact State.allocate_keepsBelow _ _
    | _ => exact State.keepsBelow_refl _
  call step bounded :=
    have ⟨grows, below, _⟩ := Source.Model.Prim.frame bounded step
    ⟨below, by
      rcases grows with grow | increment | ⟨_, middle, dropped, increment, drop, grow⟩
      · exact fun _ object lookup uncounted => ⟨object, grow.2 _ _ lookup, uncounted⟩
      · exact increment.keepsUncounted
      · intro address object lookup uncounted
        obtain ⟨object₁, lookup₁, uncounted₁⟩ :=
          increment.keepsUncounted address object lookup uncounted
        obtain ⟨object₂, lookup₂, uncounted₂⟩ : ∃ object₂, dropped.heap address = some object₂ ∧
            object₂.header.references = .uncounted := by
          cases drop with
          | taggedChecked => exact ⟨object₁, lookup₁, uncounted₁⟩
          | heap foundLookup decrement =>
            simp only [State.replaceObject, Heap.insert]
            split
            · next same =>
              subst same
              rw [foundLookup] at lookup₁
              cases lookup₁
              rw [uncounted₁] at decrement
              cases decrement
              exact ⟨_, rfl, rfl⟩
            · exact ⟨object₁, lookup₁, uncounted₁⟩
        exact ⟨object₂, grow.2 _ _ lookup₂, uncounted₂⟩⟩
  partialApply step := False.elim step
  applyClosure step := False.elim step
  reset step := False.elim step
  reuse step := False.elim step
  box step := by
    cases step with
    | uint8 | uint16 | uint32 => exact State.keepsBelow_refl _
    | _ => exact State.allocate_keepsBelow _ _
  unbox step := by
    rw [UnboxEvaluation.preservesState step]
    exact State.keepsBelow_refl _
  decrement step bounded := ⟨step.preserves_heapBelowNext bounded, step.keepsUncounted⟩

end CertiLean.Runtime
