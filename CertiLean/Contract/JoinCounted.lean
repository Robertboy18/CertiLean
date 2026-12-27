/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Concrete.Jump.ShapedReads
public import CertiLean.Contract.Counted.Shaped

/-!
# The laws of the join route at counted entry premises

* `TieKeeps.joinLaws`: for every entry premise `good` with the laws of `TieKeeps` that survives
  target-only activity that keeps every existing block, a jump and a `let` run as a call with an
  assignment into a local block, `WithCounts headroom good` has the laws of the join route
  (`JoinLaws`) at every headroom: `KeepsPreserveTarget.withCounts`, `KeepsJump.withCounts`,
  `KeepsLetAssign.withCounts`, `TieSteps.writeCounts` at the final relation of a call's outcome
  (the store of its result), `TieSteps.freeListCounts` at the local blocks
  (`localBlock_of_mem_blocksOfLocals`, the release at a return), and `CountsReady` with `good`
  reads the source state only through its heap.
* `MpzGhost.Framed.joinLaws`: its instance at the tie of a framed ghost (`MpzGhost.Framed.keeps`,
  `MpzGhost.Framed.keepsPreserveTarget`, `MpzGhost.Framed.keepsJump`,
  `MpzGhost.Framed.keepsLetAssign`), the entry premise of the contract routes.

So `JoinedCallee.shapedCallRunAt` runs a join body at `WithCounts headroom good`. Both results
hold for every projection identifiers, entry premise with those laws and headroom.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- **The laws of the join route at `WithCounts headroom good`.** For every entry premise `good`
with the laws of `TieKeeps` (`keeps`) that survives target-only activity that keeps every existing
block (`target`), a jump (`jump`) and a `let` run as a call with an assignment into a local block
(`letAssign`): the counts survive each of those steps (`KeepsPreserveTarget.withCounts`,
`KeepsJump.withCounts`, `KeepsLetAssign.withCounts`), the store of a call's result
(`TieSteps.writeCounts` at the final relation of the outcome) and the release of the local blocks
(`TieSteps.freeListCounts`), and `CountsReady` reads the source state only through its heap. -/
theorem TieKeeps.joinLaws {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (target : KeepsPreserveTarget good)
    (jump : KeepsJump good) (letAssign : KeepsLetAssign good) (headroom : Nat) :
    JoinLaws projectionIds (WithCounts headroom good) where
  target := target.withCounts headroom
  jump := jump.withCounts headroom
  letAssign := letAssign.withCounts headroom
  heap := fun both same =>
    ⟨fun address object found => both.1 address object (same ▸ found), keeps.heap both.2 same⟩
  store := fun outcome both =>
    keeps.writeCounts both outcome.finalRelation outcome.destinationLookup outcome.assignment
  release := fun relation released both =>
    keeps.freeListCounts both relation (fun _ member => localBlock_of_mem_blocksOfLocals member)
      released

/-- The tie of a framed ghost with the counts has the laws of the join route, at every projection
identifiers, entry world and headroom: `TieKeeps.joinLaws` at `MpzGhost.Framed.keeps`. -/
theorem MpzGhost.Framed.joinLaws {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation)
    (headroom : Nat) : JoinLaws projectionIds (WithCounts headroom (MpzTied ghost entry)) :=
  (framed.keeps projectionIds entry).joinLaws (framed.keepsPreserveTarget entry)
    (framed.keepsJump entry) (framed.keepsLetAssign entry) headroom

/- A concrete instance: the ghost of the word-sized results at an entry world and heap
(`MpzGhost.withWord_framed`), at headroom `0`. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    JoinLaws projectionIds (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) :=
  (MpzGhost.withWord_framed entry entryHeap).joinLaws projectionIds entry 0

end CertiLean.CompCert.V318.Concrete.Runtime
