/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeaf
import CertiLean.Runtime.Contract.ClosureCompare

/-!
# The premises of the covered `lean_dec_ref_known` step with big-number leaves

`LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith` asks of its further entry premise
`extra` a tie of the heap to a headed ghost (`ties`) and the five keeping laws `KeepsDecrement`,
`KeepsRelease`, `KeepsErase`, `KeepsFree` and `KeepsPreserveTarget`. Proved here, for every framed
ghost and every entry allocation: the tie `MpzTied ghost.headed entry` of the headed ghost has all
of them, so the step applies at that tie.

`CoveredRunReady.returnsAt` and `CoveredFact.decrement_kindHeap` ask of the payload kind of the
heap that it holds of every constructor payload and that the release cascade frees its payloads.
Proved here: the leaf kind `Payload.Leaf` of `State.LeafCascade` meets both, with big numbers
(`bigs = true`), so they apply at the heap of big-number leaves.

`LocatedEntryRelation.coveredKindCallLetRecursiveWith` at `Payload.Leaf` is the call `let` at
`LeafCovered`: proved here, its entry premise at that kind is the one of `LeafCovered`, by
definition.
-/

namespace CertiLeanTest.CoveredLeafKnown

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The tie `MpzTied ghost.headed entry` of a framed ghost meets every premise on `extra` of
`LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith`. -/
example {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    (∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        MpzTied ghost.headed entry allocation source memory →
          ghost.headed.Ties allocation source.heap memory) ∧
      KeepsDecrement (MpzTied ghost.headed entry) ∧ KeepsRelease (MpzTied ghost.headed entry) ∧
      KeepsErase (MpzTied ghost.headed entry) ∧ KeepsFree (MpzTied ghost.headed entry) ∧
      KeepsPreserveTarget (MpzTied ghost.headed entry) :=
  ⟨fun tied => tied.2, framed.headed.keepsDecrement entry, framed.headed.keepsRelease entry,
    MpzGhost.keepsErase _ entry, framed.headed.keepsFree entry,
    framed.headed.keepsPreserveTarget entry⟩

/-- The leaf kind `Payload.Leaf` holds of every constructor payload, and the release cascade with
big numbers frees its payloads: the kind premises of `CoveredRunReady.returnsAt`. -/
example :
    (∀ objectFields usizeFields scalarBytes,
      CertiLean.Runtime.Payload.Leaf (.constructor objectFields usizeFields scalarBytes)) ∧
      ∀ payload, CertiLean.Runtime.Payload.Leaf payload → payload.Cascades false true :=
  ⟨fun _ _ _ => .inl ⟨_, _, _, rfl⟩, fun _ payload =>
    payload.elim .inl fun big => .inr (.inr (.inl ⟨rfl, big⟩))⟩

/-- The entry premise of `LocatedEntryRelation.coveredKindCallLetRecursiveWith` at `Payload.Leaf`
is `LeafCovered` for the owned locals and the frame. -/
example (frame : List CertiLean.Runtime.Value) (owned : List Lean.FVarId) :
    (fun (_ : BlockAllocation) (state : CertiLean.Runtime.State) (_ : Memory.State) =>
      CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state) =
      fun _ state _ =>
        CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
            state.KindHeap CertiLean.Runtime.Payload.Leaf :=
  rfl

end CertiLeanTest.CoveredLeafKnown
