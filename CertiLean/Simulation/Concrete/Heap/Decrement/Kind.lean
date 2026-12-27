/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Decrement.Known

/-!
# The final `dec` of an owned local in a heap of any payload kind

`DecrementReady.of_cascadeHeap` makes an owned local of `OwnedLocalsCovered` ready for its final
`dec` in a heap of uncounted objects and single-threaded constructors (`State.CascadeHeap`), so the
release that the `dec` starts never reaches a closure. This module states it at every payload kind
of the heap:

* `DecrementReady.of_kindHeap`: in a heap whose objects have present synchronous children
  (`Source.Ownership.Invariant.ChildrenPresent`) and are uncounted or single-threaded objects of a
  payload kind `kind` (`State.KindHeap kind`) whose payloads the release cascade frees at the
  flags `closures`, `bigs` and `scalars` (`Payload.Cascades`), an owned local of
  `OwnedLocalsCovered` is `DecrementReady objectId source closures [] bigs scalars`: at a final
  count its object has count `1`, and its worklist is `ReleaseReady` at these flags
  (`ReleaseReady.of_kindHeap`).

At `closures = true` and `kind := (·.Cascades true)` the heap may hold closures (for example the
instance closures and closure arguments of a function), and the `dec` of an owned local whose
release reaches them is ready; at `kind := Payload.Constructor` it is
`DecrementReady.of_cascadeHeap`. At `kind := Payload.Leaf` and `bigs = true` the heap may hold
big numbers (`State.LeafCascade`), and the `dec` of an owned local whose release reaches them is
ready.
Both hold for every frame, owned locals, local and state.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- **The final `dec` of an owned local at every payload kind.** An owned local of
`OwnedLocalsCovered` is `DecrementReady` at the flags `closures`, `bigs` and `scalars` in a heap
whose objects have present synchronous children (`Source.Ownership.Invariant.ChildrenPresent`)
and satisfy `State.KindHeap kind`, at every payload kind `kind` whose payloads the release
cascade frees at these flags (`cascades`, `Payload.Cascades`): the object of the local is
single-threaded, so at a final count it has count `1`, and its worklist is `ReleaseReady` at them
(`ReleaseReady.of_kindHeap`). It holds for every frame, owned locals, local and state. -/
theorem DecrementReady.of_kindHeap {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {objectId : FVarId} {source : CertiLean.Runtime.State}
    {kind : CertiLean.Runtime.Payload → Prop} {closures bigs scalars : Bool}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (heap : source.KindHeap kind)
    (cascades : ∀ payload, kind payload → payload.Cascades closures bigs scalars) :
    DecrementReady objectId source closures [] bigs scalars := by
  intro address object read lookup final
  rcases heap address object lookup with uncounted | ⟨_, single, _⟩
  · rw [uncounted] at final
    cases final
  · rw [single] at final
    cases final
    exact .inr ⟨single, CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr
      (CertiLean.Runtime.ReleaseReady.of_kindHeap ready member read children heap cascades)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
