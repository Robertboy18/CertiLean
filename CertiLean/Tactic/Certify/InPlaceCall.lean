/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ArrayTie
public import CertiLean.Contract.StepsTo

/-!
# Writes into one object in place

`lean_array_fset`, `lean_array_push`, `lean_byte_array_push` and the other writes of Lean's runtime
change an exclusive object in its own block and return it.

* `InPlaceWrite block memory later`: what such a write keeps: the frontier, every other block, and
  the count word of the object with its permission.
* `AllocationStateRelation.replaceInPlace`: the state relation survives the replacement of an object
  by one that is no constructor, with a write in place into its block.
* `KeepsWrite fresh good`: the tie `good` survives a write in place with the replacement of the
  object by one with the same count, at the condition `fresh`. The counts beside every tie with the
  law of a replacement do (`KeepsReplacement.keepsWrite`).
* `StepsTo.replaceInPlace`: **a write in place with the replacement of the object is a part of a
  call**, at every tie with that law, in the same world. What is left for each function of the
  runtime is the contents of the one block (`fresh`), whatever the other parts of the tie are.

The tie of a counted body has that law at every switch (`RouteTie.keepsReplacement`). All results
hold for every world, memory and tie, and for objects of every kind but constructors, whose fields
the state relation reads.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- What a write into the block `block` in place keeps: the frontier of the memory, every other
block, and the count word of the object at `block` with the permission to write it. -/
structure InPlaceWrite (block : Block) (memory later : Memory.State) : Prop where
  frontier : later.nextBlock = memory.nextBlock
  agrees : ∀ other, other ≠ block → memory.AgreesAt later other
  count : later.load .int32 block 0 = memory.load .int32 block 0
  access : later.validAccess .int32 block 0 .writable = memory.validAccess .int32 block 0 .writable

section

variable {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory later : Memory.State}
  {address : SourceAddress} {object replacement : CertiLean.Runtime.HeapObject}

/-- The blocks of two objects at different addresses differ. -/
theorem AllocationStateRelation.block_ne
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object) {other : SourceAddress}
    {found : CertiLean.Runtime.HeapObject} (different : other ≠ address)
    (old : state.heap other = some found) :
    allocation.embedding other ≠ allocation.embedding address :=
  fun same => different (allocation.embedding.injective_below (relation.heapAddressBelow old)
    (relation.heapAddressBelow lookup) same)

/-- **The state relation survives a write in place** with the replacement of the object by one that
is no constructor. -/
theorem AllocationStateRelation.replaceInPlace
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object)
    (wellFormed : (state.replaceObject address replacement).WellFormed RuntimeLimits.lean64)
    (kind : ∀ objectFields usizeFields scalarBytes,
      replacement.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (write : InPlaceWrite (allocation.embedding address) memory later) :
    AllocationStateRelation projectionIds reserved allocation
      (state.replaceObject address replacement) later where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := write.frontier.trans relation.targetNext_eq
  sourceWellFormed := wellFormed
  avoidsReserved := relation.avoidsReserved
  constructors := fun other found _ _ _ inserted payload => by
    by_cases same : other = address
    · subst same
      obtain rfl := Option.some.inj
        ((CertiLean.Runtime.Heap.insert_self state.heap other replacement).symm.trans inserted)
      exact absurd payload (kind _ _ _)
    · have old : state.heap other = some found :=
        (CertiLean.Runtime.Heap.insert_other _ _ _ _ same).symm.trans inserted
      exact (relation.constructors other found _ _ _ old payload).ofAgreesAt write.frontier
        (write.agrees _ (relation.block_ne lookup same old))

/-- **`KeepsWrite fresh good`: the tie `good` survives a write in place** into the block of an object
(`InPlaceWrite`) with the replacement of the object by one with the same count, from a state with
the allocation state relation, when `fresh` holds of the new object at its block. -/
def KeepsWrite
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory later : Memory.State⦄
    ⦃address : SourceAddress⦄ ⦃object replacement : CertiLean.Runtime.HeapObject⦄,
    AllocationStateRelation ids reserved allocation state memory →
    state.heap address = some object →
    replacement.header.references = object.header.references →
    InPlaceWrite (allocation.embedding address) memory later →
    fresh allocation replacement later (allocation.embedding address) →
    good allocation state memory → good allocation (state.replaceObject address replacement) later

section Keeps

variable
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- The counts beside a tie that survives a replacement survive a write in place. -/
theorem KeepsReplacement.keepsWrite {headroom : Nat} (replace : KeepsReplacement fresh good) :
    KeepsWrite fresh (WithCounts headroom good) :=
  fun _ _ _ _ _ _ _ _ _ relation lookup references write isFresh held =>
    ⟨held.1.replaceObject_kept relation lookup references write.count write.access write.agrees,
      replace relation lookup (by rw [write.frontier]; exact Nat.le_refl _)
        (fun _ _ different old => write.agrees _ (relation.block_ne lookup different old)) isFresh
        held.2⟩

/-- **A write in place with the replacement of the object is a part of a call.** `replacement` has
the count of the object at `address` and is no constructor, and the tie `good` survives a write in
place at the condition `fresh`. If a write in place into the block of the object leaves
`replacement` with its condition there, then it leads to the state with `replacement` at
`address`. -/
theorem StepsTo.replaceInPlace (keeps : KeepsWrite fresh good)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (held : good allocation state memory) (lookup : state.heap address = some object)
    (references : replacement.header.references = object.header.references)
    (kind : ∀ objectFields usizeFields scalarBytes,
      replacement.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (valid : replacement.Valid RuntimeLimits.lean64)
    (write : InPlaceWrite (allocation.embedding address) memory later)
    (isFresh : fresh allocation replacement later (allocation.embedding address)) :
    StepsTo good projectionIds reserved allocation memory allocation
      (state.replaceObject address replacement) later :=
  ⟨BlockAllocation.Extends.refl allocation,
    ⟨by rw [write.frontier]; exact Nat.le_refl _, fun block isReserved =>
      write.agrees block fun same => relation.heapBlock_not_reserved lookup (same ▸ isReserved)⟩,
    relation.replaceInPlace lookup
      (state.replaceObject_wellFormed address object _ relation.sourceWellFormed lookup valid) kind
      write,
    keeps relation lookup references write isFresh held⟩

end Keeps

end

end CertiLean.CompCert.V318.Concrete.Runtime
