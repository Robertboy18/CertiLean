/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.Counted
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Simulation.Concrete.Jump.Frontier

/-!
# The closure blocks up to a return

`EmbeddedClosureHeapRelation` (every closure object of the source heap related to its block)
across the steps of the contract line, in the shapes of the laws of `TieKeeps`, and at a `return`:

* `EmbeddedClosureHeapRelation.of_preservesExistingBlocks`: a step that keeps the source state and
  every existing block;
* `EmbeddedClosureHeapRelation.write_of_assignLocation`: the write of a source local with the
  assignment of a local block;
* `EmbeddedClosureHeapRelation.freeList`: the release of blocks that the world of the heap avoids
  (the local blocks at a `return`);
* `EmbeddedClosureHeapRelation.of_heap_eq`: a source state with the same heap;
* `EmbeddedClosureHeapRelation.allocateConstructor_of_frames`: the allocation of a constructor
  object with the write of its local, at a later memory that keeps the frontier and the block of
  each heap address (`Memory.State.PreservesReservedBlocks` at that block), and its corollary
  `EmbeddedClosureHeapRelation.allocateConstructor` at a later memory whose frontier is not below
  the earlier one;
* `EmbeddedClosureHeapRelation.tieKeeps`: the closure blocks have every law of `TieKeeps`, whose
  `allocateConstructor` law gives the frame of the block of each heap address.
* `CountsReady.freeList`: the counts across the same release;
* `ClosureCountedRecursiveWith.returnAt`: the `return` of the closure route at the result relation
  `ResultRelationAt (WithCounts headroom …)` of the counts and the closure blocks.

All of them hold for every program, closure code map, world, state and memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace EmbeddedClosureHeapRelation

variable {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}

/-- The closure blocks survive a step that keeps the source state and every existing block: the
heap objects lie below the frontier of the world (`AllocationStateRelation.heapAddressBelow`), so
each block keeps its relation in the later world and memory (`transport`). -/
theorem of_preservesExistingBlocks {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    EmbeddedClosureHeapRelation laterAllocation.embedding code state.heap laterMemory :=
  closures.transport (fun _ _ lookup => relation.heapAddressBelow lookup) extension preserved

/-- The closure blocks survive the write of a source local with the assignment of a local block:
no heap object has a local block (`AllocationStateRelation.heapBlock_not_reserved`), so the
assignment keeps every closure block (`Memory.assignLocation_agreesAt_of_ne`) and the frontier
(`Memory.nextBlock_assignLocation`). -/
theorem write_of_assignLocation {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value} {identifier : Clight.Ident} {block : Block}
    {localType assignedType : Clight.CType} {offset : Offset} {bitfield : Bitfield}
    {assigned : Value}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (laterRelation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation
        (state.write fvarId value) laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield
          assigned = some laterMemory) :
    EmbeddedClosureHeapRelation allocation.embedding code (state.write fvarId value).heap
      laterMemory :=
  EmbeddedClosureHeapRelation.ofAgreesAt (sourceHeap := (_ : CertiLean.Runtime.State).heap)
    closures (Memory.nextBlock_assignLocation assignment)
    fun _ _ found =>
      Memory.assignLocation_agreesAt_of_ne
        (fun equal => laterRelation.runtime.heapBlock_not_reserved found
          (by rw [equal]; exact laterRelation.localBlock lookup)) assignment

/-- The closure blocks survive the release of blocks of `reserved`, which the world of the heap
avoids (`AllocationStateRelation.avoidsReserved`): the release keeps every other block
(`Memory.State.freeList_agreesAt_of_blocks_ne`) and the frontier
(`Memory.State.nextBlock_freeList`). At a `return`, `reserved` is the set of local blocks. -/
theorem freeList {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory freed : Memory.State}
    {ranges : List (Block × Int × Int)}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    EmbeddedClosureHeapRelation allocation.embedding code state.heap freed :=
  closures.ofAgreesAt (Memory.State.nextBlock_freeList freedEquation)
    fun address _ lookup =>
      memory.freeList_agreesAt_of_blocks_ne
        (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow lookup)
          (by rw [equal]; exact freedReserved range member)) freedEquation

/-- The closure blocks read the source state only through its heap. -/
theorem of_heap_eq {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (same : later.heap = state.heap) :
    EmbeddedClosureHeapRelation allocation.embedding code later.heap memory := by
  rw [same]
  exact closures

/-- The closure blocks survive the allocation of a constructor object and the write of a source
local, in a later world and a later memory that keeps the frontier and the block of every
allocated source address (`frames`, as `Memory.State.PreservesReservedBlocks` at that block): each
old closure object keeps its block in the later world (`BlockAllocation.Extends.toBlock_eq`), is
related in the memory with the later contents and the earlier frontier
(`ClosureBlockRelation.ofAgreesAt`) and from there in the later memory and world
(`ClosureBlockRelation.transport`), and the new object is a constructor, no closure
(`HeapObject.initialConstructor`). The frontier comes from the frame of the closure's own
address, so an empty heap needs none. -/
theorem allocateConstructor_of_frames {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {info : CtorInfo}
    {fields : List CertiLean.Runtime.Value} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (frames :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.PreservesReservedBlocks (· = allocation.embedding address) laterMemory) :
    EmbeddedClosureHeapRelation laterAllocation.embedding code
      ((state.allocateConstructor info fields).1.write fvarId value).heap laterMemory := by
  intro address object function arity fixedArgs lookup payload
  by_cases fresh : address = state.next
  · subst fresh
    simp [CertiLean.Runtime.State.write, CertiLean.Runtime.State.allocateConstructor,
      CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_self] at lookup
    subst lookup
    simp [CertiLean.Runtime.HeapObject.initialConstructor] at payload
  · have old : state.heap address = some object := by
      simpa [CertiLean.Runtime.State.write, CertiLean.Runtime.State.allocateConstructor,
        CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
        using lookup
    have frame := frames old
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    have agreement := frame.agrees _ rfl
    have sameFrontier :=
      (closures address object function arity fixedArgs old payload).ofAgreesAt
        (laterMemory := { laterMemory with nextBlock := memory.nextBlock }) rfl
        ⟨agreement.contents, agreement.currentPermission, agreement.maximumPermission⟩
    exact sameFrontier.transport extension ⟨frame.frontierMonotone, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- The closure blocks survive the allocation of a constructor object and the write of a source
local, in a later world and a later memory whose frontier is not below the earlier one
(`frontier`) and that keeps the block of every allocated source address (`agrees`):
`allocateConstructor_of_frames` at the frame of each address made of the frontier and its block. -/
theorem allocateConstructor {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {info : CtorInfo}
    {fields : List CertiLean.Runtime.Value} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (frontier : memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    EmbeddedClosureHeapRelation laterAllocation.embedding code
      ((state.allocateConstructor info fields).1.write fvarId value).heap laterMemory :=
  allocateConstructor_of_frames closures relation extension fun _ _ lookup =>
    ⟨frontier, fun _ same => same ▸ agrees lookup⟩

/-- **The closure blocks have every law of `TieKeeps`.** For every projection ids and closure code
map, `EmbeddedClosureHeapRelation allocation.embedding code state.heap memory` survives the steps
of the contract line: a step that keeps every existing block (`of_preservesExistingBlocks`), the
write of a local (`write_of_assignLocation`), the release of reserved blocks (`freeList`), a state
with the same heap (`of_heap_eq`), and a constructor allocation at frames of the heap blocks
(`allocateConstructor_of_frames`). -/
theorem tieKeeps (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    TieKeeps projectionIds fun allocation state memory =>
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory where
  preserve := fun _ _ _ _ _ _ closures relation extension preserved =>
    closures.of_preservesExistingBlocks relation extension preserved
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ closures laterRelation lookup assignment =>
    closures.write_of_assignLocation laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ closures relation freedReserved freedEquation =>
    closures.freeList relation freedReserved freedEquation
  heap := fun _ _ _ _ closures same => closures.of_heap_eq same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ closures relation extension frames =>
    closures.allocateConstructor_of_frames relation extension frames

end EmbeddedClosureHeapRelation

/-- The counts survive the release of blocks of `reserved`, which the world of the heap avoids:
`TieKeeps.freeListCounts` at the predicate `True`, which has every law of `TieKeeps`. -/
theorem CountsReady.freeList {projectionIds : ProjectionHeaderClight.Identifiers}
    {headroom : Nat} {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory freed : Memory.State}
    {ranges : List (Block × Int × Int)}
    (counts : CountsReady headroom allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    CountsReady headroom allocation state freed :=
  (TieKeeps.freeListCounts (good := fun _ _ _ => True)
    ⟨by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
      by intros; trivial⟩
    ⟨counts, trivial⟩ relation freedReserved freedEquation).1

/--
**A `return` of the closure route with the counts and the closure blocks at the return.** For
every program, closure code map `code`, headroom, fact and further entry premises `extra`, a
`return` of a local with the representation of `returnType` has a `ClosureCountedRecursiveWith`
simulation at the result relation `ResultRelationAt (WithCounts headroom …)` framed at
`returnType`: the returned value and state are related in the world of the entry, at the memory
after the release of the callee's local blocks, where `CountsReady headroom`
(`CountsReady.freeList`) and the closure blocks (`EmbeddedClosureHeapRelation.freeList`) still
hold. It is `LocatedRecursiveWith.returnLocal_at` at the root frame of `returnType`, whose
premises do not read the frame's type, under the stronger entry premises of the closure route
(`LocatedRecursiveWith.of_entryPremises_imp`).
-/
theorem ClosureCountedRecursiveWith.returnAt
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)} {code : Name → Value}
    {headroom : Nat} {fact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (fvarId : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt
          (WithCounts headroom fun allocation state memory =>
            EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
          program runtime primitives projectionIds executionContinuation.callContinuation
          targetLocals rootAllocation))
      code headroom fact extra (.return fvarId) :=
  LocatedRecursiveWith.of_entryPremises_imp
    (entryPremises :=
      [WithCounts headroom fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory])
    (fun _ _ _ held premise member => by
      rw [List.mem_singleton.mp member]
      exact ⟨held _ List.mem_cons_self,
        held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
    (LocatedRecursiveWith.returnLocal_at (frame := some ⟨reserved, rootMemory, returnType⟩)
      (fvarId := fvarId)
      (fun _ _ _ _ relation freedEquation held =>
        ⟨held.1.freeList relation (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation,
          held.2.freeList relation (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation⟩)
      ready)

end CertiLean.CompCert.V318.Concrete.Runtime
