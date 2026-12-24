/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Contract.HeaderWarmShapedInitial
import CertiLean.Tactic.Axioms

/-!
# Instances of the premises of the warm claims at the initial memory

The theorem of `EndToEnd/Contract/HeaderWarmShapedInitial.lean` takes a predicate `good` that holds
at the empty source state at its own entry world (`start`): the predicate of the constructor
claims, the tie of the framed ghost, is one (`mpzTied_emptySourceAt`). The empty source state is
related to the entry world at every frontier and is `CountsReady`; the empty table of cells is
warm at every memory with no store; the words of object values read back at their slot chunk.
-/

namespace CertiLeanTest.Runtime.WarmShapedInitial

open Lean
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The premise `start` of the claim at the predicate of the constructor claims of the inline
header (`CalleeEntryReady.headerContractWarmShapedCallRefines_linked`). -/
example : ∀ (allocation : BlockAllocation) (memory : Memory.State),
    (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry) allocation
      CertiLean.Runtime.Heap.empty allocation
      (EndToEnd.emptySourceAt allocation.sourceNext) memory :=
  EndToEnd.mpzTied_emptySourceAt

/-- The empty source state is related to the entry world at the frontier of every memory, which
avoids every set of blocks, and its counts are ready. -/
example (ids : EmitC.ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (memory : Memory.State) :
    AllocationStateRelation ids reserved (BlockAllocation.entry memory.nextBlock)
        (EndToEnd.emptySourceAt 0) memory ∧
      CountsReady 0 (BlockAllocation.entry memory.nextBlock)
        (EndToEnd.emptySourceAt 0) memory :=
  ⟨EndToEnd.allocationStateRelation_emptySourceAt rfl fun _ below =>
      absurd below (Nat.not_lt_zero _),
    EndToEnd.countsReady_emptySourceAt 0 _ 0 memory⟩

/-- At the empty table of cells no store is needed: the memory itself is warm. -/
example (input : Clight.ProgramInput) (reserved : Block → Prop) (allocation : BlockAllocation)
    (value : Name → SourceValue) (memory : Memory.State) :
    ∃ warmMemory : Memory.State,
      (OnceStatics.mk [] value).Warm input reserved allocation warmMemory ∧
        warmMemory.nextBlock = memory.nextBlock ∧
        ∀ block, ¬ OnceStatics.CellBlock input [] block → memory.AgreesAt warmMemory block :=
  OnceStatics.warm_of_coldStores (fun _ member => nomatch member) List.nodup_nil
    (fun _ member => nomatch member)

/-- The word of a boxed scalar reads back at its slot chunk, the premise `targets` of
`HeaderContractWarmShapedCallRefines.cellInitialRuns` at the stored value `lean_box(n)`. -/
example {allocation : BlockAllocation} {n : Nat} {target : Value}
    (related : EmbeddedValueRelation allocation.embedding (.tagged n) target) :
    Memory.decode (OnceStatics.slotChunk (.tagged n))
      (Memory.encode (OnceStatics.slotChunk (.tagged n)) target) = target :=
  OnceStatics.readBack_of_isObject related trivial

/--
info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms OnceStatics.warm_of_coldStores OnceStatics.readBack_of_isObject
  EndToEnd.emptySourceAt_heap_ne EndToEnd.allocationStateRelation_emptySourceAt
  EndToEnd.countsReady_emptySourceAt
  EndToEnd.mpzTied_emptySourceAt EndToEnd.HeaderContractWarmShapedCallRefines.cellInitialRuns

end CertiLeanTest.Runtime.WarmShapedInitial
