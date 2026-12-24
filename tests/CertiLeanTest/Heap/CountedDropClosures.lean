/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Contract.Counted
import CertiLean.Simulation.Concrete.Closure.Counts

/-!
# Drops whose release cascade may reach closures

`CountedDropReady ... bigs closures` is the premise of the counted contract route at a final
`lean_dec(x)` or `lean_dec_ref(x)`. At `closures = true` the release cascade of a count-1 object
may reach closures, and the entry premise `good` must relate the source closures to their blocks
(`EmbeddedClosureHeapRelation`) at every state.

* `unbound_ready`: one example (not every program): the premise at `closures = true` holds for the
  entry premise `EmbeddedClosureHeapRelation` of any code map, at the invariant "`objectId` is
  unbound", built from the drop premise without closures (vacuous at that invariant) by
  `CountedDropReady.closures_true`. It is the satisfiable instance of the closure premise of
  `CountedDropReady`.
* `sites_closures`: the sites of a code of the counted route at any flag are its sites at
  `closures = true` for the same entry premise (`CountedSites.closures_true`), for every code.
* `tagged_ready`: one example of the weaker premise `CountedDropFrees`: a local that holds the
  tagged zero has it with `bigs = true` under the entry premise `True`, which says nothing of the
  headers of big numbers.
-/

open Lean
open CertiLean CertiLean.EmitC CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CountedDropClosures

/-- At the invariant that `objectId` is unbound, the drop of `objectId` is `CountedDropReady` with
closures for the closure heap relation of every code map. -/
theorem unbound_ready (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) (objectId : FVarId) :
    CountedDropReady projectionIds
      (fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      (some fun source => source.read objectId = none) objectId (closures := true) :=
  have ready : CountedDropReady projectionIds
      (fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      (some fun source => source.read objectId = none) objectId :=
    ⟨EmbeddedClosureHeapRelation.keepsDecrement code, EmbeddedClosureHeapRelation.keepsRelease code,
      fun _ holds _ read _ _ => (by
        simp only [InvariantHolds] at holds
        rw [holds] at read
        cases read),
      fun {_ _ _} holds _ {_ _} read _ _ => (by
        simp only [InvariantHolds] at holds
        rw [holds] at read
        cases read),
      fun holds _ decrement => (by
        simp only [InvariantHolds] at holds ⊢
        exact (decrement.preserves_read objectId).trans holds),
      nofun⟩
  ready.closures_true fun related => ⟨code, related⟩

/-- A local that holds the tagged zero is ready for its drop with big numbers in the release, under
an entry premise that says nothing of their headers. -/
theorem tagged_ready (projectionIds : ProjectionHeaderClight.Identifiers) (objectId : FVarId) :
    CountedDropFrees projectionIds (fun _ _ _ => True)
      (some fun source => source.read objectId = some (.tagged 0)) objectId true :=
  ⟨by unfold KeepsDecrement; intros; trivial, by unfold KeepsRelease; intros; trivial,
    fun {_ _ _} holds _ {_ _} read _ _ => (by
      simp only [InvariantHolds] at holds
      rw [holds] at read
      cases read),
    fun holds _ decrement => (by
      simp only [InvariantHolds] at holds ⊢
      exact (decrement.preserves_read objectId).trans holds),
    nofun⟩

/-- At the entry premise `EmbeddedClosureHeapRelation` of a code map, the sites of every code of
the counted route are its sites with closures. -/
theorem sites_closures (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops bigs closures : Bool}
    {facts : Lean.Compiler.LCNF.Code .impure → Option (CertiLean.Runtime.State → Prop)}
    {body : Lean.Compiler.LCNF.Code .impure}
    (sites : CountedSites projectionIds
      (fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      primitives pre drops bigs facts body closures) :
    CountedSites projectionIds
      (fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      primitives pre drops bigs facts body true :=
  sites.closures_true fun related => ⟨code, related⟩

end CertiLeanTest.Heap.CountedDropClosures
