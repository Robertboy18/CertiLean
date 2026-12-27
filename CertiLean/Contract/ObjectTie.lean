/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Contract.RouteLine

/-!
# Object invariants for runtime calls

The memory of an object may describe its header as well as its payload.
Block-local invariants that hold of new constructors survive the ordinary
steps of a checked call. This covers buffer storage and MPZ counts.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Runtime (HeapObject)

/-- Each live heap object satisfies `held` at its own target block. -/
def ObjectTie (held : HeapObject → Memory.State → Block → Prop)
    (a : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  ∀ ⦃addr o⦄, s.heap addr = some o → held o m (a.embedding addr)

/-- Local stores and frees miss all heap blocks. Allocation preserves the older objects
and introduces only a constructor, which satisfies `made`. -/
theorem ObjectTie.keeps (ids : ProjectionHeaderClight.Identifiers)
    {held : HeapObject → Memory.State → Block → Prop}
    (agrees : ∀ ⦃o m b out⦄, held o m b → m.AgreesAt out b → held o out b)
    (made : ∀ info fields m b, held (HeapObject.initialConstructor info fields) m b) :
    TieKeeps ids (ObjectTie held) where
  preserve := by
    intro _ _ _ _ _ _ tie rel ext preserved a o found
    rw [ext.toBlock_eq (rel.heapAddressBelow found)]
    exact agrees (tie found) (preserved.agrees _ (rel.heapBlockValid found))
  write := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie rel lookup stored a o found
    exact agrees (tie found) (Memory.assignLocation_agreesAt_of_ne
      (fun eq => rel.runtime.heapBlock_not_reserved found
        (by rw [eq]; exact rel.localBlock lookup)) stored)
  freeList := by
    intro _ _ _ m _ _ tie rel reserved freed a o found
    exact agrees (tie found) (m.freeList_agreesAt_of_blocks_ne
      (fun range mem eq => rel.heapBlock_not_reserved found
        (by rw [eq]; exact reserved range mem)) freed)
  heap := by
    intro _ _ _ _ tie same a o found
    exact tie (same ▸ found)
  allocateConstructor := by
    intro _ _ _ s _ _ info fields _ _ tie rel ext preserved a o found
    by_cases fresh : a = s.next
    · subst a
      change (s.allocateConstructor info fields).1.heap s.next = some o at found
      rw [CertiLean.Runtime.State.allocateConstructor_lookup] at found
      cases found
      exact made _ _ _ _
    · have old : s.heap a = some o :=
        (CertiLean.Runtime.State.allocate_preserves_lookup s
          (HeapObject.initialConstructor info fields) a fresh).symm.trans found
      rw [ext.toBlock_eq (rel.heapAddressBelow old)]
      exact agrees (tie old) ((preserved old).agrees _ rfl)

end CertiLean.CompCert.V318.Concrete.Runtime
