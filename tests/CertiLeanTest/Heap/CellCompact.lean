/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Cell.Compact

/-!
# The block of the cell in the compact world

* `cellBlock_avoided`: for every world, state at `CellOut` and memory related to it, the compact
  world maps no address below its source frontier to the block of the cell, from
  `AllocationStateRelation.compactCell`.
* `compact_expand_roundtrip`: for every world, state at `CellOut` and memory related to it, the
  compact state put back by `AllocationStateRelation.expandCell` with no run in between is the
  state, related to the same memory in an extension of the world.
* `skipAddress` on the first five addresses of a state without the address `1`, ONE EXAMPLE.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Heap.CellCompact

/-- The compact world avoids the block of the cell, for every world, state at `CellOut` and
memory related to it. -/
theorem cellBlock_avoided {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {cell : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (out : state.CellOut cell object) :
    (allocation.compactCell cell).embedding.Avoids
      (fun block => block = allocation.embedding.toBlock cell) :=
  fun address below same => (relation.compactCell out).avoidsReserved address below (.inr same)

/-- The compact state put back with no run in between is the state, related to the same memory in
an extension of the world, for every world, state at `CellOut` and memory related to it. -/
theorem compact_expand_roundtrip {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {cell : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (out : state.CellOut cell object) :
    ∃ expanded : BlockAllocation, allocation.Extends expanded ∧
      AllocationStateRelation ids reserved expanded state memory := by
  obtain ⟨expanded, extension, -, related⟩ := relation.expandCell out (relation.compactCell out)
    (BlockAllocation.Extends.refl _) out.heapRenamed_compactCell
    (Memory.State.PreservesReservedBlocks.refl _ memory)
  refine ⟨expanded, extension, ?_⟩
  rwa [← CertiLean.Runtime.State.eraseObject_restore out.lookup] at related

/-- The addresses of a compact state without the address `1`, as addresses of the state. -/
example : (List.range 5).map (CertiLean.Runtime.skipAddress 1) = [0, 2, 3, 4, 5] := rfl

/-- The compact state is related to the same memory with the cell's block reserved and has its
counts ready, for every world, state at `CellOut`, memory related to it and headroom with the
counts ready. -/
theorem compact_relation_counts {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {cell : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {headroom : Nat} (relation : AllocationStateRelation ids reserved allocation state memory)
    (out : state.CellOut cell object) (counts : CountsReady headroom allocation state memory) :
    AllocationStateRelation ids
        (fun block => reserved block ∨ block = allocation.embedding.toBlock cell)
        (allocation.compactCell cell) ((state.eraseObject cell).compactCell cell) memory ∧
      CountsReady headroom (allocation.compactCell cell) ((state.eraseObject cell).compactCell cell)
        memory :=
  ⟨relation.compactCell out, counts.compactCell⟩

/-- The count of the cell's object stays ready after a run that keeps the cell's block, for every
world, state at `CellOut`, memories and headroom with the counts ready. -/
theorem cell_count_kept {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory memory' : Memory.State} {cell : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {headroom : Nat} (out : state.CellOut cell object)
    (counts : CountsReady headroom allocation state memory)
    (preservation :
      memory.PreservesReservedBlocks (· = allocation.embedding.toBlock cell) memory')
    (counted : object.header.references ≠ .uncounted) :
    memory'.validAccess .int32 (allocation.embedding cell) 0 .writable = true :=
  (counts.entry_of_agreesAt out.lookup (preservation.agrees _ rfl)).2.2 counted

end CertiLeanTest.Heap.CellCompact

#print axioms CertiLean.Runtime.State.CellOut.heapRenamed_compactCell
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.compactCell
#print axioms CertiLeanTest.Heap.CellCompact.cellBlock_avoided
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.expandCell
#print axioms CertiLeanTest.Heap.CellCompact.compact_expand_roundtrip
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.compactCell
#print axioms CertiLeanTest.Heap.CellCompact.compact_relation_counts
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.entry_of_agreesAt
#print axioms CertiLeanTest.Heap.CellCompact.cell_count_kept
