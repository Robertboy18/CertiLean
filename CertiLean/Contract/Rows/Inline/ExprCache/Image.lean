/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.HeapImage

/-!
# A concrete scalar heap witness

A well-formed heap image represents both the object fields and all
scalar areas of its constructors. This specializes the existing image
construction to an empty starting heap, with no reserved blocks.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.HeapImage

open CertiLean.CompCert.V318 Concrete CertiLean.EmitC

/-- Realize every well-formed constructor image, retaining the scalar
heap relation needed to certify reads of computed fields. -/
theorem exists_scalarHeap (ids : ProjectionHeaderClight.Identifiers) {image : HeapImage}
    (wellFormed : image.WellFormed) (initial : Memory.State) :
    ∃ allocation, AllocationStateRelation ids (fun _ => False) allocation
      image.source (image.target initial).1 ∧
      EmbeddedConstructorScalarHeapRelation allocation.embedding image.source.heap
        (image.target initial).1 := by
  have empty : Memory.LocalAllocationInvariant CompositeEnvironment.empty noLocals initial := by
    constructor <;> intros <;> simp_all [noLocals]
  have base := GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) (digits := .witness)
    (source := CertiLean.Runtime.State.empty) rfl rfl empty
  obtain ⟨allocation, relation, _, _, _, scalar⟩ :=
    exists_stateRelation_targetFrom ids image [] _ _ initial base rfl
      (by
        intro value valid
        cases value with
        | tagged payload => exact ⟨.tagged payload valid, trivial⟩
        | ref index => exact absurd valid (Nat.not_lt_zero index)) wellFormed
  exact ⟨allocation, { relation.runtime with avoidsReserved := fun _ _ no => no.elim },
    scalar (fun _ _ _ _ _ => nofun)⟩

end CertiLean.CompCert.V318.Concrete.Runtime.HeapImage
