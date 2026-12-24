/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Decrement.Mpz
import CertiLeanTest.Heap.CountedRelease

/-!
# The counted `lean_dec` of a dropped big number: instances

* `fieldsCell_decrementReadyAt`: the local `x` of the state of `fieldsCell_write_dropsBig`, which
  reads the big number 5 at address 1, is `DecrementReadyAt x` at every world and target memory
  where the headed ghost of a ghost ties that state (`MpzTied ghost.headed entry`, the tie of the
  contract route), by `DecrementReadyAt.of_dropsBig`.
* `dropsInvariant_decrementReadyAt`: at every entry of the invariant of the checked drops of
  `drops` (`dropsInvariant drops`, `State.HeapBelowNext ∧ State.DropsBig drops`) under that tie,
  every local of `drops` is `DecrementReadyAt`: the premise `live` of
  `LocatedEntryRelation.countedDecCallAtRecursiveWith` at the entry premises of the contract
  route, for every closure flag.
* `dropsInvariant_decs_decrementReadyAt`: the same premise from the facts of
  `dropsInvariant_decs` (a headed tie and the big numbers of the local), by
  `DecrementReadyAt.of_ties`.
* `taggedCell_decrementReadyAt`: the local `x` of `taggedCell`, which reads a constructor whose one
  object field is the tagged scalar 3, is `DecrementReadyAt x` at every world and target memory
  where the headed ghost of a ghost ties its heap: the constructor case of
  `DecrementReadyAt.of_dropsReady`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.DecrementMpz

open CertiLeanTest.Heap.CountedRelease

/-- The local `x` of the state of `fieldsCell_write_dropsBig` (the big number 5 at address 1
written to `x`, then the allocation of the big number 7) is `DecrementReadyAt x` at every world
and target memory where the headed ghost of `ghost` ties that state. -/
theorem fieldsCell_decrementReadyAt {ghost : MpzGhost} {entry allocation : BlockAllocation}
    {memory : Memory.State}
    (tied :
      MpzTied ghost.headed entry allocation
        ((fieldsCell.write ⟨`x⟩ (.heap 1)).allocate
          { header := { references := .singleThreaded 1, tag := 0, other := 0 }
            payload := .mpz 7 }).1 memory) :
    DecrementReadyAt ⟨`x⟩ allocation
      ((fieldsCell.write ⟨`x⟩ (.heap 1)).allocate
        { header := { references := .singleThreaded 1, tag := 0, other := 0 }
          payload := .mpz 7 }).1 memory :=
  DecrementReadyAt.of_dropsBig tied.2 fieldsCell_write_dropsBig (List.mem_singleton_self _)

/-- At every entry of the invariant of the checked drops of `drops` under the tie of the headed
ghost of `ghost`, every local of `drops` is `DecrementReadyAt` (the premise `live` of
`LocatedEntryRelation.countedDecCallAtRecursiveWith`). -/
theorem dropsInvariant_decrementReadyAt {ghost : MpzGhost} {entry : BlockAllocation}
    {drops : List FVarId} {objectId : FVarId} {closures : Bool} (member : objectId ∈ drops) :
    ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State},
      InvariantHolds (dropsInvariant drops) source →
        MpzTied ghost.headed entry allocation source memory →
          DecrementReadyAt objectId allocation source memory closures :=
  fun {_ source _} holds tied =>
    DecrementReadyAt.of_dropsBig tied.2
      (holds : source.HeapBelowNext ∧ source.DropsBig drops).2 member

/-- The same premise from the facts that `dropsInvariant_decs` gives for every local of `drops`
(the form in which the counted route of the contract module receives them): the headed tie of
some ghost and the big numbers of every heap object of the local (`DecrementReadyAt.of_ties`). -/
theorem dropsInvariant_decs_decrementReadyAt {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) {drops : List FVarId} {objectId : FVarId} {closures : Bool}
    (member : objectId ∈ drops) :
    ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State},
      InvariantHolds (dropsInvariant drops) source →
        MpzTied ghost.headed entry allocation source memory →
          DecrementReadyAt objectId allocation source memory closures :=
  have ⟨⟨_, ties⟩, _, _, bigCells, _⟩ := dropsInvariant_decs framed entry objectId member
  fun holds tied => DecrementReadyAt.of_ties (ties tied) (bigCells holds)

/-- The state whose local `x` reads address 0, which holds a constructor whose one object field
is the tagged scalar 3. -/
def taggedCell : CertiLean.Runtime.State where
  locals := fun candidate => if candidate.name = `x then some (.heap 0) else none
  heap := CertiLean.Runtime.Heap.empty.insert 0
    { header := { references := .singleThreaded 1, tag := 0, other := 0 }
      payload := .constructor [.tagged 3] [] [] }
  next := 1

/-- The local `x` of `taggedCell` is `DecrementReadyAt x` at every world and target memory where
the headed ghost of `ghost` ties the heap of `taggedCell`: its constructor has only a tagged object
field (`DecrementReadyAt.of_dropsReady`). -/
theorem taggedCell_decrementReadyAt {ghost : MpzGhost} {allocation : BlockAllocation}
    {memory : Memory.State} {closures : Bool} {cells : List CertiLean.Runtime.Address}
    (ties : ghost.headed.Ties allocation taggedCell.heap memory) :
    DecrementReadyAt ⟨`x⟩ allocation taggedCell memory closures cells :=
  DecrementReadyAt.of_dropsReady ties fun {address object} read lookup => by
    simp [taggedCell, CertiLean.Runtime.State.read] at read
    subst read
    simp [taggedCell, CertiLean.Runtime.Heap.insert] at lookup
    subst lookup
    exact .inr ⟨[.tagged 3], [], [], rfl, by simp⟩

end CertiLeanTest.Heap.DecrementMpz

#print axioms CertiLeanTest.Heap.DecrementMpz.fieldsCell_decrementReadyAt
#print axioms CertiLeanTest.Heap.DecrementMpz.dropsInvariant_decrementReadyAt
#print axioms CertiLeanTest.Heap.DecrementMpz.dropsInvariant_decs_decrementReadyAt
#print axioms CertiLeanTest.Heap.DecrementMpz.taggedCell_decrementReadyAt
