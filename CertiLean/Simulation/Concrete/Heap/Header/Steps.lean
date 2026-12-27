/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Header.Keeps
public import CertiLean.Simulation.Concrete.Jump.Premised

/-!
# The header tags of the objects other than constructors through a `let` call and a jump

`OtherHeaders` (`Heap/HeaderKeeps.lean`) has the two laws of the contract line's predicate `good`
that `Data/ScalarProjLet.lean` and `Jump/Premised.lean` state:

* `OtherHeaders.keepsLetAssign`: the law `KeepsLetAssign`, a `let` run as a call that preserves
  every existing block, followed by the assignment of a local block;
* `OtherHeaders.keepsJump`: the law `KeepsJump`, a step that keeps the heap and, at the block of
  every heap object, the memory.

Both hold for every program, world, memory and heap.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

namespace OtherHeaders

/-- `OtherHeaders` survives a `let` run as a call that preserves every existing block
(`keepsPreserveTarget`), followed by the assignment of a local block: the block of an allocated
source address is not a local block (`AllocationStateRelation.heapBlock_not_reserved` after the
assignment), so the assignment keeps its header (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem keepsLetAssign :
    KeepsLetAssign fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ laterAllocation _ _ _ _ _ identifier block _ localType _ _ _ relation
    laterRelation heap_eq extension preservation lookup assignment others address object found
    kind valid
  have different : laterAllocation.embedding address ≠ block := fun equal =>
    laterRelation.heapBlock_not_reserved found
      (by rw [equal]; exact ⟨identifier, localType, lookup⟩)
  rw [heap_eq] at found
  have frontier := Memory.nextBlock_assignLocation assignment
  refine (keepsPreserveTarget relation extension preservation others address object found kind
    ?_).ofAgreesAt frontier (Memory.assignLocation_agreesAt_of_ne different assignment)
  change _ < _ at valid ⊢
  rw [frontier] at valid
  exact valid

/-- `OtherHeaders` survives a step that keeps the heap and, at the block of every heap object, the
memory: every heap object lies below the earlier source frontier, so its block is unchanged in the
later world (`BlockAllocation.Extends.toBlock_eq`), and its header is kept
(`HeaderTagRelation.agrees`). -/
theorem keepsJump :
    KeepsJump fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ relation heap_eq extension agrees others address object found kind valid
  rw [heap_eq] at found
  rw [extension.toBlock_eq (relation.heapAddressBelow found)] at valid ⊢
  exact (others address object found kind (relation.heapBlockValid found)).agrees valid
    (agrees address object found)

end OtherHeaders

end CertiLean.CompCert.V318.Concrete.Runtime
