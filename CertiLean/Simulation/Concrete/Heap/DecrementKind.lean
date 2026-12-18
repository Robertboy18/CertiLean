/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.DecrementKnown

/-!
# The final `dec` of an owned local in a heap of any payload kind

`DecrementReady.of_cascadeHeap` makes an owned local of `OwnedLocalsCovered` ready for its final
`dec` in a heap of uncounted objects and single-threaded constructors (`State.CascadeHeap`), so the
release that the `dec` starts never reaches a closure. This module states it at every payload kind
of the heap:

* `DecrementReady.of_kindHeap`: in a heap whose objects have present synchronous children
  (`Source.Ownership.Invariant.ChildrenPresent`) and are uncounted or single-threaded objects of a
  payload kind `kind` (`State.KindHeap kind`) whose payloads the release cascade frees at the flag
  `closures` (`Payload.Cascades`), an owned local of `OwnedLocalsCovered` is
  `DecrementReady objectId source closures`: at a final count its object has count `1`, and its
  worklist is `ReleaseReady` at `closures` (`ReleaseReady.of_kindHeap`).

At `closures = true` and `kind := (·.Cascades true)` the heap may hold closures (for example the
instance closures and closure arguments of a function), and the `dec` of an owned local whose
release reaches them is ready; at `kind := Payload.Constructor` it is
`DecrementReady.of_cascadeHeap`.
Both hold for every frame, owned locals, local and state.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- **The final `dec` of an owned local at every payload kind.** An owned local of
`OwnedLocalsCovered` is `DecrementReady` at the flag `closures` in a heap whose objects have
present synchronous children (`Source.Ownership.Invariant.ChildrenPresent`) and satisfy
`State.KindHeap kind`, at every payload kind `kind` whose payloads the release cascade frees at
`closures` (`cascades`, `Payload.Cascades`): the object of the local is single-threaded, so at a
final count it has count `1`, and its worklist is `ReleaseReady` at `closures`
(`ReleaseReady.of_kindHeap`). It holds for every frame, owned locals, local and state. -/
theorem DecrementReady.of_kindHeap {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {objectId : FVarId} {source : CertiLean.Runtime.State}
    {kind : CertiLean.Runtime.Payload → Prop} {closures : Bool}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (heap : source.KindHeap kind)
    (cascades : ∀ payload, kind payload → payload.Cascades closures) :
    DecrementReady objectId source closures := by
  intro address object read lookup final
  rcases heap address object lookup with uncounted | ⟨_, single, _⟩
  · rw [uncounted] at final
    cases final
  · rw [single] at final
    cases final
    exact .inr ⟨single, CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr
      (CertiLean.Runtime.ReleaseReady.of_kindHeap ready member read children heap cascades)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
