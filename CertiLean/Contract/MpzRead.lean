/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.MallocGhost

/-! # When a digit table represents the numbers in a source heap -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace MpzGhost

/-- A ghost ties the source heap exactly when it preserves every successful reading of
`ofHeap`. This leaves its readings at all other blocks unrestricted. -/
theorem ties_iff_ofHeap {ghost : MpzGhost} {allocation : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {memory : Memory.State} :
    ghost.Ties allocation heap memory ↔
      ∀ ⦃block value⦄, (ofHeap allocation heap).mpzOf memory block = some value →
        ghost.mpzOf memory block = some value := by
  constructor
  · intro ties block value read
    simp only [ofHeap] at read
    split at read
    · rename_i mapped
      obtain ⟨below, eq⟩ := Classical.choose_spec mapped
      split at read
      · rename_i header n found
        cases read
        rw [← eq]
        exact ties below found rfl
      · contradiction
    · contradiction
  · intro agree _ _ _ below found payload
    exact agree (ofHeap_ties allocation heap memory below found payload)

/-- The heap-reading model can use any fallback outside the entry allocation, at every memory. -/
theorem ties_of_entry {ghost : MpzGhost} {allocation : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {memory : Memory.State}
    (entry : ∀ ⦃address⦄, address < allocation.sourceNext →
      ghost.mpzOf memory (allocation.embedding address) =
        (ofHeap allocation heap).mpzOf memory (allocation.embedding address)) :
    ghost.Ties allocation heap memory := by
  intro _ _ _ below found payload
  exact (entry below).trans (ofHeap_ties allocation heap memory below found payload)

/-- A digit reading requires exactly the object permissions, the pointer at byte 16 with zero
offset and the table entry at that pointer. The header is checked separately by `headed`. -/
theorem ofDigits_read_iff {table : Block → Option Int} {memory : Memory.State} {block : Block}
    {value : Int} :
    (ofDigits table).mpzOf memory block = some value ↔
      memory.maximumPermission block = objectPermissions ∧
        ∃ place, memory.load .int64 block 16 = some (.pointer place Offset.zero) ∧
          table place = some value := by
  constructor
  · intro read
    have perms := ofDigits_permissions read
    refine ⟨perms, ?_⟩
    simp only [ofDigits, perms, ↓reduceIte] at read
    split at read
    · rename_i place offset loaded
      split at read
      · subst offset
        exact ⟨place, loaded, read⟩
      · contradiction
    · contradiction
  · rintro ⟨perms, place, loaded, entry⟩
    simp only [ofDigits, perms, loaded, ↓reduceIte, entry]

/-- The runtime reading agrees with every source MPZ payload precisely on heaps with the
corresponding digit pointers. No conditions are imposed on blocks without a source MPZ. -/
theorem withMalloc_ties_iff {allocation : BlockAllocation} {heap : CertiLean.Runtime.Heap}
    {memory : Memory.State} :
    (withMalloc allocation heap).Ties allocation heap memory ↔
      ∀ ⦃block value⦄, (ofHeap allocation heap).mpzOf memory block = some value →
        memory.maximumPermission block = objectPermissions ∧
          ∃ place, memory.load .int64 block 16 = some (.pointer place Offset.zero) ∧
            allocation.digits.number place = some value := by
  simp only [ties_iff_ofHeap, withMalloc, ofDigits_read_iff]

/-- The headed model checks exactly one extra condition on each mapped MPZ object. -/
theorem headed_ties_iff {ghost : MpzGhost} {allocation : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {memory : Memory.State} :
    ghost.headed.Ties allocation heap memory ↔ ghost.Ties allocation heap memory ∧
      ∀ ⦃block value⦄, (ofHeap allocation heap).mpzOf memory block = some value →
        MpzHeader memory block := by
  rw [ties_iff_ofHeap, ties_iff_ofHeap]
  constructor
  · intro ties
    refine ⟨?_, fun _ _ read => headed_mpzHeader (ties read)⟩
    intro _ _ read
    simpa only [headed, headed_mpzHeader (ties read), ↓reduceIte] using ties read
  · rintro ⟨ties, headers⟩ _ _ read
    simp only [headed, headers read, ↓reduceIte, ties read]

end MpzGhost

end CertiLean.CompCert.V318.Concrete.Runtime
