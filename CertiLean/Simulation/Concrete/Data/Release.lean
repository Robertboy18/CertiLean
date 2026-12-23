/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.ReleaseFields

/-!
# Releasing a constructor or a big number whose count reaches zero

The source and target facts that the final `dec x` of a constructor needs, for a constructor
whose object fields stay alive (`KeptFields`, `Runtime.RefCount.KeptFields`), and those of a big
number:

* `State.PreservesExistingBlocks.freeExisting`, `State.PreservesExistingBlocks.mallocFreeExisting`,
  `LocalAllocationInvariant.free_of_ne`, `LocalAllocationInvariant.ofAgreesAt` and
  `LocalAllocationInvariant.ofAgreesAt_of_le`: a free (or a `malloc` free) of a block that was
  valid earlier succeeds later, and a free of a non-local block, or any change that keeps (or
  does not lower) the frontier and keeps the local blocks, keeps the frame invariant.
* `AllocationStateRelation.release`, `GeneratedFunctionStateRelation.release`,
  `CountsReady.release` and `CountsAbove.eraseObject`: the world relations and count
  invariants survive the pair of the source erasure and the target free.
* `DecRef.exists_decRefColdExecution_of_coldRelease`: one complete Clight1 call
  `lean_dec_ref(o)` on an object whose count word is neither above 1 nor 0 (a count of 1, a
  thread-shared count or a stuck one), whose call of the external `lean_dec_ref_cold` is a
  `ColdRelease` transition of the runtime layer, given that transition from every memory that
  preserves the entry blocks; `DecRef.coldRelease_of_preservesExistingBlocks` moves that
  premise to a later memory, and `DecRef.exists_decHeapColdExecution_of_coldRelease` is the
  heap path of `lean_dec(o)` around the same call.
* `LocatedEntryRelation.exists_finalReleaseStep_of_keptFields`: the step for a
  constructor of count 1 whose fields stay alive, for any target call that runs from a cold
  release of the block (the deletion loop drops each field and frees the block,
  `GeneratedFunctionStateRelation.exists_fieldDrops`) to a memory past that release; the
  final memory keeps every valid block set that the world avoids.
* `SpecialHeader kind memory block`: the header of an object of the special kind `kind` that
  `lean_del_core` reads before it frees the block, the `m_tag` byte of `kind` and a size word
  whose range `free` may release; `MpzHeader` is its case at a big number (`LeanMPZ`, 250).
  `SpecialHeader.iff_of_agreesAt` and `SpecialHeader.iff_of_storeCount`: it depends on the block
  only and not on its count word. `SpecialHeader.mallocFree`: on such a block the `mi_free` of
  `lean_del_core` succeeds. `MpzHeader.mpzRelease`: on the block of a big number with the header
  `lean_del_core` frees the block (`RefCountRuntimeLayer.MpzRelease`).
* `LocatedEntryRelation.exists_finalReleaseStep_of_mpz`: the step for a big number of count 1
  whose block has the header, for the same target calls (the cold release reads the count and
  frees the block, `RefCountRuntimeLayer.Cascade.mpz`). `Freeable`: an object that one of the two
  steps frees.
* `LocatedEntryRelation.exists_finalDecRefStep`: that step for the Clight1 `lean_dec_ref`, with
  the extension of every recursive simulation of the continuation, at every result relation;
  `LocatedEntryRelation.exists_finalDecStep` is the same for the Clight1 `lean_dec`, on a tagged
  value, an uncounted (persistent) object, whose count 0 makes `lean_dec_ref` return at once
  (`DecRef.exists_decHeapZeroExecution`), a stuck object, which `lean_dec_ref_cold` keeps, a
  thread-shared object of count above 1, whose count word `lean_dec_ref_cold` raises by one, or a
  `Freeable` object (such a constructor or such a big number) of a final count, single-threaded
  or thread-shared 1.
* `LocatedEntryRelation.decReleaseSimulation_of_keptFields` and
  `checkedDecReleaseSimulation_of_keptFields`: the recursive basic-block cases of
  `dec x 1 false false none; next` and `dec x 1 true false none; next` for a constructor whose
  fields stay alive (and, for the checked form, a tagged value), the final counterparts of
  `countedDecRecursive` and `countedCheckedDecRecursive` (`Heap/Counted.lean`).
* `LocatedEntryRelation.decReleasePairRecursive`: the unchecked decrement as a
  `FactLocatedRecursive` combinator at the fact `CountsAbove floor ∧ PairCell x y fieldCount`,
  which discharges the release premise (`PairCell.keptFields`); the checked decrement takes the
  same premise in `checkedDecReleaseSimulation_of_keptFields`.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

/--
The same free of a block that was valid in an earlier memory succeeds in every later memory
that preserves the earlier memory's blocks, and the later free preserves the blocks of the
earlier free.
-/
theorem State.PreservesExistingBlocks.freeExisting
    {earlier memory earlierFreed : State} {block : Block} {low high : Int}
    (preservation : earlier.PreservesExistingBlocks memory)
    (valid : earlier.validBlock block)
    (earlierFree : earlier.free block low high = some earlierFreed) :
    ∃ freed,
      memory.free block low high = some freed ∧
        earlierFreed.PreservesExistingBlocks freed := by
  have agreement := preservation.agrees block valid
  have earlierRange :
      earlier.rangePermission .current block low high .freeable = true := by
    unfold State.free at earlierFree
    split at earlierFree
    · assumption
    · contradiction
  have laterRange :
      memory.rangePermission .current block low high .freeable = true := by
    rw [← agreement.rangePermission]
    exact earlierRange
  obtain ⟨freed, freedEquation⟩ :=
    memory.free_exists_of_rangePermission block low high laterRange
  refine ⟨freed, freedEquation, ?_⟩
  have earlierEquation := earlierFree
  have laterEquation := freedEquation
  simp only [State.free, earlierRange, laterRange, ↓reduceIte, Option.some.injEq]
    at earlierEquation laterEquation
  subst earlierEquation
  subst laterEquation
  exact {
    frontierMonotone := preservation.frontierMonotone
    agrees := by
      intro observed observedValid
      have outer := preservation.agrees observed observedValid
      exact {
        contents := outer.contents
        currentPermission := by
          funext offset
          simp only [clearRange]
          rw [outer.currentPermission]
        maximumPermission := by
          funext offset
          simp only [clearRange]
          rw [outer.maximumPermission] } }

/--
`State.mallocFree` of a block that was valid in an earlier memory succeeds in every later memory
that preserves the earlier memory's blocks (the size word at byte `-8` is unchanged), and the later
one preserves the blocks of the earlier one.
-/
theorem State.PreservesExistingBlocks.mallocFreeExisting
    {earlier memory earlierFreed : State} {block : Block}
    (preservation : earlier.PreservesExistingBlocks memory)
    (valid : earlier.validBlock block)
    (earlierFree : earlier.mallocFree block = some earlierFreed) :
    ∃ freed,
      memory.mallocFree block = some freed ∧
        earlierFreed.PreservesExistingBlocks freed := by
  obtain ⟨size, word, freeEquation⟩ := State.mallocFree_eq_some earlierFree
  obtain ⟨freed, freedEquation, preserved⟩ := preservation.freeExisting valid freeEquation
  refine ⟨freed, ?_, preserved⟩
  unfold State.mallocFree
  rw [← (preservation.agrees block valid).load .int64 (-8), word]
  exact freedEquation
/--
Freeing a block that no local of the frame `locals` occupies keeps the local-allocation
invariant of the frame.
-/
theorem LocalAllocationInvariant.free_of_ne
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory freed : State} {freedBlock : Block} {low high : Int}
    (invariant : LocalAllocationInvariant composites locals memory)
    (different :
      ∀ {identifier block type}, locals identifier = some (block, type) → block ≠ freedBlock)
    (freedEquation : memory.free freedBlock low high = some freed) :
    LocalAllocationInvariant composites locals freed where
  blockValid := by
    intro identifier block type lookup
    rw [State.validBlock, State.nextBlock_free freedEquation]
    exact invariant.blockValid lookup
  rangeFreeable := by
    intro identifier block type lookup
    rw [← (State.free_agreesAt_of_ne (different lookup) freedEquation).rangePermission]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [← (State.free_agreesAt_of_ne (different lookup) freedEquation).validAccess]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [← (State.free_agreesAt_of_ne (different lookup) freedEquation).validAccess]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit

/--
A memory with the same frontier that agrees with `memory` on every local block of the frame
`locals` keeps the local-allocation invariant of the frame.
-/
theorem LocalAllocationInvariant.ofAgreesAt
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory later : State}
    (invariant : LocalAllocationInvariant composites locals memory)
    (nextEq : later.nextBlock = memory.nextBlock)
    (agree :
      ∀ {identifier block type},
        locals identifier = some (block, type) → memory.AgreesAt later block) :
    LocalAllocationInvariant composites locals later where
  blockValid := by
    intro identifier block type lookup
    rw [State.validBlock, nextEq]
    exact invariant.blockValid lookup
  rangeFreeable := by
    intro identifier block type lookup
    rw [← (agree lookup).rangePermission]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [← (agree lookup).validAccess]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [← (agree lookup).validAccess]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit


/--
A later memory whose frontier is not below that of `memory` and that agrees with `memory` on every
block of `locals` keeps the local allocation invariant of `locals`.
-/
theorem LocalAllocationInvariant.ofAgreesAt_of_le
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory later : State}
    (invariant : LocalAllocationInvariant composites locals memory)
    (frontier : memory.nextBlock.toNat ≤ later.nextBlock.toNat)
    (agreement :
      ∀ {identifier block type}, locals identifier = some (block, type) →
        memory.AgreesAt later block) :
    LocalAllocationInvariant composites locals later where
  blockValid := by
    intro identifier block type lookup
    have valid := invariant.blockValid lookup
    unfold State.validBlock at valid ⊢
    omega
  rangeFreeable := by
    intro identifier block type lookup
    rw [← (agreement lookup).rangePermission .current 0 (sizeOf composites type) .freeable]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [← (agreement lookup).validAccess chunk 0 .writable]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index lookup accessEquation inside
      indexFit
    rw [← (agreement lookup).validAccess chunk (sizeOf composites elementType * Int.ofNat index)
      .writable]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace AllocationStateRelation

/--
The world-indexed state relation survives the pair of the source erasure of the object at
`address` and a free of a range of its block: every other source object maps to a different
block (`BlockEmbedding.injective_below`), which the free leaves unchanged.
-/
theorem release
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory freed : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {low high : Int}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (freedEquation : memory.free (allocation.embedding address) low high = some freed) :
    AllocationStateRelation ids reserved allocation (source.eraseObject address) freed where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := (Memory.State.nextBlock_free freedEquation).trans relation.targetNext_eq
  sourceWellFormed :=
    CertiLean.Runtime.State.eraseObject_wellFormed _ _ relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors := by
    intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup
      payload
    have different : candidate ≠ address := by
      intro equal
      subst equal
      simp [CertiLean.Runtime.State.eraseObject] at candidateLookup
    have sourceLookup : source.heap candidate = some candidateObject := by
      simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase,
        different] using candidateLookup
    have blockDifferent : allocation.embedding candidate ≠ allocation.embedding address :=
      fun equal =>
        different
          (allocation.embedding.injective_below (relation.heapAddressBelow sourceLookup)
            (relation.heapAddressBelow lookup) equal)
    exact
      (relation.constructors candidate candidateObject objectFields usizeFields scalarBytes
          sourceLookup payload).ofAgreesAt
        (Memory.State.nextBlock_free freedEquation)
        (Memory.State.free_agreesAt_of_ne blockDifferent freedEquation)

end AllocationStateRelation

namespace GeneratedFunctionStateRelation

/--
The generated-function state relation survives the pair of the source erasure of the object
at `address` and a free of a range of its block, which is no local block.
-/
theorem release
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory freed : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {low high : Int}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (lookup : source.heap address = some object)
    (freedEquation : memory.free (allocation.embedding address) low high = some freed) :
    GeneratedFunctionStateRelation ids composites locals allocation
      (source.eraseObject address) freed where
  runtime := relation.runtime.release lookup freedEquation
  callerLocals :=
    relation.callerLocals.free_of_ne
      (fun lookupLocal equal =>
        relation.runtime.heapBlock_not_reserved lookup ⟨_, _, equal ▸ lookupLocal⟩)
      freedEquation

end GeneratedFunctionStateRelation

/--
`CountsReady` after the pair of the source erasure of the object at `address` and a free of a
range of its block: every remaining object keeps its count, and its block, which differs
from the freed one, keeps its writable `m_rc` field.
-/
theorem CountsReady.release
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory freed : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {low high : Int}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (freedEquation : memory.free (allocation.embedding address) low high = some freed) :
    CountsReady headroom allocation (source.eraseObject address) freed := by
  intro candidate candidateObject candidateLookup
  have different : candidate ≠ address := by
    intro equal
    subst equal
    simp [CertiLean.Runtime.State.eraseObject] at candidateLookup
  have sourceLookup : source.heap candidate = some candidateObject := by
    simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase,
      different] using candidateLookup
  have blockDifferent : allocation.embedding candidate ≠ allocation.embedding address :=
    fun equal =>
      different
        (allocation.embedding.injective_below (relation.heapAddressBelow sourceLookup)
          (relation.heapAddressBelow lookup) equal)
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts candidate candidateObject sourceLookup
  have agreement := Memory.State.free_agreesAt_of_ne blockDifferent freedEquation
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess]
    exact writable

/--
`KeepsRelease premise`: the entry premise `premise` (on a world, a source state and a target
memory) survives the pair of the source erasure of the object at `address` and a free of a range
of its block, from a state with the allocation state relation (the premises of
`CountsReady.release` other than `CountsReady` itself).
-/
def KeepsRelease
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory freed : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {low high : Int},
    AllocationStateRelation ids reserved allocation source memory →
    source.heap address = some object →
    memory.free (allocation.embedding address) low high = some freed →
    premise allocation source memory → premise allocation (source.eraseObject address) freed

/--
`KeepsErase premise`: the entry premise `premise` (on a world, a source state and a target memory)
survives the source erasure of a heap object with no target write, from a state with the
allocation state relation. `lean_dec_ref_known` on an exclusive constructor erases the object
before it releases the fields and frees the block (`ReferenceDecrement.knownExclusive`).
-/
def KeepsErase
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject},
    AllocationStateRelation ids reserved allocation source memory →
    source.heap address = some object →
    premise allocation source memory → premise allocation (source.eraseObject address) memory

/--
`KeepsFree premise`: the entry premise `premise` (on a world, a source state and a target memory)
survives the free of a range of a block that holds no live object of the source state (the
premise `BlockAllocation.AvoidsLive source (· = block)` unfolded), from a state with the
allocation state relation.
-/
def KeepsFree
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory freed : Memory.State} {block : Block} {low high : Int},
    AllocationStateRelation ids reserved allocation source memory →
    (∀ {address : SourceAddress} {object : CertiLean.Runtime.HeapObject},
      source.heap address = some object → ¬ allocation.embedding address = block) →
    memory.free block low high = some freed →
    premise allocation source memory → premise allocation source freed

/--
`CountsAbove floor` after the source erasure of an object whose count is final: no local with a
positive floor reads it, since `CountsAbove` reads single-threaded counts above the floor and a
final single-threaded count is 1, and every other object is unchanged.
-/
theorem CountsAbove.eraseObject {floor : FVarId → Nat} {source : Runtime.State}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (above : CountsAbove floor source)
    (lookup : source.heap address = some object)
    (final : object.header.references.Final) :
    CountsAbove floor (source.eraseObject address) := by
  intro fvarId candidate positive read
  obtain ⟨found, n, foundLookup, foundSingle, gt⟩ := above fvarId candidate positive read
  by_cases same : candidate = address
  · subst same
    obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
    rw [foundSingle] at final
    cases final
    omega
  · exact
      ⟨found, n,
        by simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase,
          same] using foundLookup,
        foundSingle, gt⟩

namespace DecRef

open CertiLean.EmitC.CtorReleaseHeaderClight

/--
One complete Clight1 call `lean_dec_ref(o)` on the concrete model that runs a cold release:
entered from `memory` with the object at offset zero of an existing `block` whose count word
`rc` is neither above 1 nor 0 (a count of 1, a thread-shared count or a stuck one), both reads
of the count by `lean_internal_get_rc` return `rc`, so the `count > 1` test fails and the
`count != 0` test passes, and the call of the external `lean_dec_ref_cold` runs a
`RefCountRuntimeLayer.ColdRelease` transition of the runtime (`includes`). The premise `cold`
gives that transition from every memory `inner` that preserves the blocks of `memory`, to a
memory that preserves the blocks of `cascadeMemory`, has the frontier of `inner` and agrees
with `inner` on every block that is not valid in `memory`; `cascadeMemory` has the frontier of
`memory`. The program defines `lean_internal_get_rc` as the Clight1 body and
`lean_dec_ref_cold` as the declared external, and neither name nor either call temporary is
the parameter `o`. The final memory preserves every block of `cascadeMemory`.
-/
theorem exists_decRefColdExecution_of_coldRelease (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold, .function (decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter)
    {memory cascadeMemory : Memory.State} {block : Block} {rc : Int32}
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero rc)
    (notAbove : ¬ 1 < rc)
    (nonzero : rc ≠ 0)
    (cascadeNext : cascadeMemory.nextBlock = memory.nextBlock)
    (cold :
      ∀ inner, memory.PreservesExistingBlocks inner →
        ∃ innerFinal,
          RefCountRuntimeLayer.ColdRelease inner block innerFinal ∧
            cascadeMemory.PreservesExistingBlocks innerFinal ∧
            innerFinal.nextBlock = inner.nextBlock ∧
            ∀ other, ¬ memory.validBlock other → inner.AgreesAt innerFinal other) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [ids.projection.objectPointerType] .void
                  Clight.defaultCallingConvention))
              (.pointer block Offset.zero) (.int rc.toUInt32)
              (Scalar.valueOfBool false) (.int rc.toUInt32)
              (Scalar.valueOfBool true) .undefined memory entryMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids)
      ids.projection.objectParameter ids.projection.objectPointerType (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have entryInvariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent := fun identifier => entry.localAbsent_of_ne (identifier := identifier) rfl
  have entryValid : entryMemory.validBlock block := entryPreservation.validBlock valid
  have entryCount : CountAt entryMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨countMemory, ⟨⟨_, getRc⟩⟩, countPreservation⟩ :=
    exists_getRcExecution program runtime objectLayout entryValid entryCount
  have countValid : countMemory.validBlock block := countPreservation.validBlock entryValid
  have countCount : CountAt countMemory block Offset.zero rc :=
    entryCount.of_preservesExistingBlocks entryValid countPreservation
  obtain ⟨innerCountMemory, ⟨⟨_, innerGetRc⟩⟩, innerPreservation⟩ :=
    exists_getRcExecution program runtime objectLayout countValid countCount
  have toInner : memory.PreservesExistingBlocks innerCountMemory :=
    (entryPreservation.trans countPreservation).trans innerPreservation
  obtain ⟨callMemory, release, callPreservation, callNext, callAgree⟩ :=
    cold innerCountMemory toInner
  have notGreater : FixedWord.signedLess (UInt32.ofNat 1) rc.toUInt32 = false :=
    (show _ = decide (1 < rc) from rfl).trans (decide_eq_false notAbove)
  have notEqual : FixedWord.equal rc.toUInt32 (UInt32.ofNat 0) = false := by
    simp only [FixedWord.equal, FixedWord.toBits, FixedWidth.equal, beq_eq_false_iff_ne, ne_eq]
    intro equal
    exact nonzero (Int32.toBitVec_inj.mp equal)
  have externalEq :
      RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref_cold" =
        ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
          (ToClight.externalSignature [ids.projection.objectPointerType] .void
            Clight.defaultCallingConvention) := by
    unfold RefCountRuntimeLayer.unaryExternal
    rw [pointerType]
  have externalCall :
      runtime.externalCall
        (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
          (ToClight.externalSignature [ids.projection.objectPointerType] .void
            Clight.defaultCallingConvention))
        [.pointer block Offset.zero] innerCountMemory runtime.emptyTrace .undefined
        callMemory := by
    rw [← externalEq]
    exact includes.call (.decRefCold release)
  have callInvariant :=
    (entryInvariant.ofPreservesExistingBlocks
        (countPreservation.trans innerPreservation)).ofAgreesAt callNext
      (fun {identifier localBlock type} localLookup =>
        callAgree localBlock (fun localValid => by
          have member :
              (localBlock, (0 : Int), sizeOf program.composites type) ∈
                blocksOfLocals program.composites locals :=
            List.mem_map.mpr
              ⟨(identifier, (localBlock, type)), (locals.elementsLookup _ _).mpr localLookup,
                rfl⟩
          exact fresh _ member localValid))
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsOfInvariant program runtime entry callInvariant cascadeNext
      callPreservation
  let coldResolution :=
    (Laws.globalEnvironment program runtime innerCountMemory).resolveFunctionMember
      namesNodup decRefColdMember locals (absent _ decRefColdDistinct)
  refine
    ⟨finalMemory, ⟨⟨entryMemory, countMemory, innerCountMemory, callMemory, ?_⟩⟩,
      preservation⟩
  exact
    { inner :=
        { common :=
            { locals := locals
              temps := temps
              entry := entry
              parameter := parameter
              secondCallTemporary_ne_objectParameter := secondDistinct
              callTemporary_ne_objectParameter := callDistinct
              argumentCast := rfl
              classifyGetRc := rfl
              getRcResolution :=
                ((Laws.globalEnvironment program runtime
                      entryMemory).toProgramGlobalEnvironment namesNodup).resolveInternal
                  locals _ _ _ (absent _ getRcDistinct) rfl getRcMember
              getRcCallee := getRc.callee ids.secondCallTemporary locals temps
              comparison :=
                (show _ = some (Scalar.valueOfBool
                    (FixedWord.signedLess (UInt32.ofNat 1) rc.toUInt32)) from rfl).trans
                  (by rw [notGreater]; rfl)
              condition := rfl }
          parameter :=
            Laws.LocalRead.afterEntryPreservation entry parameter countPreservation
          argumentCast := rfl
          getRcResolution :=
            ((Laws.globalEnvironment program runtime
                  countMemory).toProgramGlobalEnvironment namesNodup).resolveInternal
              locals _ _ _ (absent _ getRcDistinct) rfl getRcMember
          getRcCallee :=
            innerGetRc.callee ids.projection.callTemporary locals
              (temps.set ids.secondCallTemporary (.int rc.toUInt32))
          comparison :=
            (show _ = some (Scalar.valueOfBool
                (!FixedWord.equal rc.toUInt32 (UInt32.ofNat 0))) from rfl).trans
              (by rw [notEqual]; rfl)
          condition := rfl }
      parameter :=
        Laws.LocalRead.afterEntryPreservation entry parameter
          (countPreservation.trans innerPreservation)
      argumentCast := rfl
      classify := rfl
      resolution := coldResolution
      trace := runtime.emptyTrace
      externalCall := externalCall
      freeLocals := freeLocals }

/--
A cold release family from `memory` restricts to every memory `later` that preserves the
blocks of `memory`. Suppose that from every memory `inner` that preserves the blocks of
`memory` there is a `ColdRelease` of `block` to a memory that preserves the blocks of
`cascadeMemory`, has the frontier of `inner` and agrees with `inner` on every block not valid
in `memory` (`cold`), where `cascadeMemory` has the frontier of `memory`. Then there is a
memory `laterCascade` with the frontier of `later` that preserves the blocks of
`cascadeMemory` and agrees with `later` on every block not valid in `memory`, and the same
family holds from `later` with `laterCascade` in place of `cascadeMemory`.
-/
theorem coldRelease_of_preservesExistingBlocks
    {memory cascadeMemory later : Memory.State} {block : Block}
    (cascadeNext : cascadeMemory.nextBlock = memory.nextBlock)
    (cold :
      ∀ inner, memory.PreservesExistingBlocks inner →
        ∃ innerFinal,
          RefCountRuntimeLayer.ColdRelease inner block innerFinal ∧
            cascadeMemory.PreservesExistingBlocks innerFinal ∧
            innerFinal.nextBlock = inner.nextBlock ∧
            ∀ other, ¬ memory.validBlock other → inner.AgreesAt innerFinal other)
    (preservation : memory.PreservesExistingBlocks later) :
    ∃ laterCascade,
      cascadeMemory.PreservesExistingBlocks laterCascade ∧
        laterCascade.nextBlock = later.nextBlock ∧
        (∀ other, ¬ memory.validBlock other → later.AgreesAt laterCascade other) ∧
        ∀ inner, later.PreservesExistingBlocks inner →
          ∃ innerFinal,
            RefCountRuntimeLayer.ColdRelease inner block innerFinal ∧
              laterCascade.PreservesExistingBlocks innerFinal ∧
              innerFinal.nextBlock = inner.nextBlock ∧
              ∀ other, ¬ later.validBlock other → inner.AgreesAt innerFinal other := by
  obtain ⟨laterCascade, _, cascadePreservation, laterNext, laterAgree⟩ :=
    cold later preservation
  refine ⟨laterCascade, cascadePreservation, laterNext, laterAgree, fun inner toInner => ?_⟩
  obtain ⟨innerFinal, release, innerPreservation, innerNext, innerAgree⟩ :=
    cold inner (preservation.trans toInner)
  refine
    ⟨innerFinal, release, ⟨?_, fun other cascadeValid => ?_⟩, innerNext,
      fun other notValid =>
        innerAgree other (fun valid => notValid (preservation.validBlock valid))⟩
  · rw [laterNext, innerNext]
    exact toInner.frontierMonotone
  · have laterValid : later.validBlock other := by
      unfold Memory.State.validBlock at cascadeValid ⊢
      rw [laterNext] at cascadeValid
      exact cascadeValid
    by_cases memoryValid : memory.validBlock other
    · have valid : cascadeMemory.validBlock other := by
        unfold Memory.State.validBlock at memoryValid ⊢
        rw [cascadeNext]
        exact memoryValid
      exact (cascadePreservation.agrees other valid).symm.trans
        (innerPreservation.agrees other valid)
    · exact (laterAgree other memoryValid).symm.trans
        ((toInner.agrees other laterValid).trans (innerAgree other memoryValid))

/--
On the concrete model, the Clight1 `lean_dec` runs its heap path on `(block, 0)` when the
runtime answers `lean_is_scalar` with 0 on that pointer (`isScalarHeap`, as
`IsScalarRuntimeLayer.heap_external` does), and its inner `lean_dec_ref` call runs the cold
release of `exists_decRefColdExecution_of_coldRelease`, under the same premises on `block`, its
count word `rc`, `cascadeMemory` and `cold`: a complete heap-path call exists whose final memory
preserves every block of `cascadeMemory`. The program also defines `lean_dec_ref` as the Clight1
body and `lean_is_scalar` as the declared external, and neither name is the parameter `o`.
-/
theorem exists_decHeapColdExecution_of_coldRelease (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold, .function (decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions)
    (decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions)
    (isScalarMember : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter)
    (decRefDistinct : ids.decRef ≠ ids.projection.objectParameter)
    (isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter)
    {memory cascadeMemory : Memory.State} {block : Block} {rc : Int32}
    (isScalarHeap :
      ∀ memory : Memory.State,
        runtime.externalCall AdaptedHeader.isScalar [.pointer block Offset.zero] memory
          runtime.emptyTrace (.int (UInt32.ofNat 0)) memory)
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero rc)
    (notAbove : ¬ 1 < rc)
    (nonzero : rc ≠ 0)
    (cascadeNext : cascadeMemory.nextBlock = memory.nextBlock)
    (cold :
      ∀ inner, memory.PreservesExistingBlocks inner →
        ∃ innerFinal,
          RefCountRuntimeLayer.ColdRelease inner block innerFinal ∧
            cascadeMemory.PreservesExistingBlocks innerFinal ∧
            innerFinal.nextBlock = inner.nextBlock ∧
            ∀ other, ¬ memory.validBlock other → inner.AgreesAt innerFinal other) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ decrementedMemory,
            GeneratedMain.Clight1Execution.RefCount.DecHeapExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int (UInt32.ofNat 0))
              (.int (UInt32.ofNat 1)) memory entryMemory decrementedMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
      ids.projection.objectParameter ids.projection.objectPointerType (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have entryInvariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent := fun identifier => entry.localAbsent_of_ne (identifier := identifier) rfl
  obtain ⟨entryCascade, entryCascadePreservation, entryCascadeNext, entryAgree, entryCold⟩ :=
    coldRelease_of_preservesExistingBlocks cascadeNext cold entryPreservation
  obtain ⟨decrementedMemory, ⟨⟨_, _, _, _, coldExecution⟩⟩, coldPreservation⟩ :=
    exists_decRefColdExecution_of_coldRelease program runtime includes pointerType objectLayout
      namesNodup getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct
      decRefColdDistinct (entryPreservation.validBlock valid)
      (count.of_preservesExistingBlocks valid entryPreservation) notAbove nonzero entryCascadeNext
      entryCold
  have decrementedInvariant :=
    (entryInvariant.ofAgreesAt entryCascadeNext
        (fun {identifier localBlock type} localLookup =>
          entryAgree localBlock (fun localValid => by
            have member :
                (localBlock, (0 : Int), sizeOf program.composites type) ∈
                  blocksOfLocals program.composites locals :=
              List.mem_map.mpr
                ⟨(identifier, (localBlock, type)), (locals.elementsLookup _ _).mpr localLookup,
                  rfl⟩
            exact fresh _ member localValid))).ofPreservesExistingBlocks
      coldPreservation
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsOfInvariant program runtime entry decrementedInvariant
      cascadeNext (entryCascadePreservation.trans coldPreservation)
  refine ⟨finalMemory, ⟨⟨entryMemory, decrementedMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      parameter := parameter
      callTemporary_ne_objectParameter := callDistinct
      argumentCast := rfl
      classifyIsScalar := rfl
      isScalarResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          locals ids.isScalar (isScalarFundef ids) (absent _ isScalarDistinct) isScalarMember
      scalarTest := isScalarHeap entryMemory
      logicalNot := rfl
      condition := rfl
      classifyDecRef := rfl
      decRefResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveInternal
          locals _ _ _ (absent _ decRefDistinct) rfl decRefMember
      decRefCallee := coldExecution.callee locals (temps.set ids.projection.callTemporary _)
      freeLocals := freeLocals }

end DecRef

/--
The header of an object of the special kind `kind` at the block `block` of `memory`, as
`lean_del_core` of Lean 4.37 `object.cpp` reads it when it frees the block:

* `tagRead`: the `m_tag` byte (bits 24 to 31 of the 32-bit word at byte 4) is the tag of `kind`
  (`SpecialTag.encode kind`: `LeanMPZ` 250, `LeanString` 249, `LeanScalarArray` 248, `LeanArray`
  246, `LeanThunk` 251, `LeanRef` 253);
* `sizeWord`: the 64-bit word at byte `-8` is a size `size` (the word `malloc` stores) and the
  bytes from `-8` to `size` are freeable, so CompCert's `free` of the block succeeds;
* `sized`: a string, an array and a scalar array have their capacity word at byte 16, and the size
  that the C computes from it is the size word (`RefCountRuntimeLayer.SizedBlock`). It asks nothing
  of the other kinds.
-/
structure SpecialHeader (kind : CertiLean.Runtime.SpecialTag) (memory : Memory.State)
    (block : Block) : Prop where
  tagRead :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode kind)))
  sizeWord :
    ∃ size : UInt64, memory.load .int64 block (-8) = some (.long size) ∧
      memory.rangePermission .current block (-8) (Int.ofNat size.toNat) .freeable = true
  sized : RefCountRuntimeLayer.SizedBlock kind memory block

/-- The header of a big number at the block `block` of `memory` (`m_tag` 250). -/
abbrev MpzHeader (memory : Memory.State) (block : Block) : Prop :=
  SpecialHeader .mpz memory block

namespace SpecialHeader

variable {kind : CertiLean.Runtime.SpecialTag}

/-- The header depends on the `m_tag` byte, the size word and the permissions of the block only, and
of the kinds whose release computes the size of the block (`RefCountRuntimeLayer.SizedBlock`) also
on what it reads for that: the capacity word of a string, an array or a scalar array (`capacityEq`),
and the field `m_other` of a scalar array (`otherEq`). For every other kind, a big number for
example, `nofun` proves the last two, which is their default. -/
theorem iff_of_eq {memory later : Memory.State} {block : Block}
    (tagEq :
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType later block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8))
    (sizeEq : later.load .int64 block (-8) = memory.load .int64 block (-8))
    (permissionEq : ∀ high : Int,
      later.rangePermission .current block (-8) high .freeable =
        memory.rangePermission .current block (-8) high .freeable)
    (capacityEq : kind = .string ∨ kind = .array ∨ kind = .scalarArray →
      later.load .int64 block 16 = memory.load .int64 block 16 := by nofun)
    (otherEq : kind = .scalarArray →
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType later block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) =
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) := by nofun) :
    SpecialHeader kind later block ↔ SpecialHeader kind memory block := by
  have read : ∀ {position : Int},
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType later block
          Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) =
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) →
      ∀ {value : Value},
        Memory.dereference ProjectionHeaderClight.signedIntType later block
            Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) value ↔
          Memory.dereference ProjectionHeaderClight.signedIntType memory block
            Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) value := by
    intro _ same _
    unfold Memory.dereference
    rw [same]
  constructor <;> intro header <;> obtain ⟨size, word, freeable⟩ := header.sizeWord
  · exact ⟨(read tagEq).mp header.tagRead, ⟨size, sizeEq ▸ word, permissionEq _ ▸ freeable⟩,
      header.sized.of_eq (fun scalar _ => (read (otherEq scalar)).mp)
        (fun sized => (capacityEq sized).symm) sizeEq.symm⟩
  · exact ⟨(read tagEq).mpr header.tagRead,
      ⟨size, sizeEq.trans word, (permissionEq _).trans freeable⟩,
      header.sized.of_eq (fun scalar _ => (read (otherEq scalar)).mpr) capacityEq sizeEq⟩

/-- A change that keeps the contents and permissions of the block keeps the header. -/
theorem iff_of_agreesAt {memory later : Memory.State} {block : Block}
    (agreement : memory.AgreesAt later block) :
    SpecialHeader kind later block ↔ SpecialHeader kind memory block :=
  iff_of_eq (agreement.dereferenceLocation _ _ _).symm (agreement.load _ _).symm
    (fun _ => (agreement.rangePermission _ _ _ _).symm) (fun _ => (agreement.load _ _).symm)
    fun _ => (agreement.dereferenceLocation _ _ _).symm

/-- A store of the count word at byte 0 of the block (the `int32` store of `lean_inc` and of a
non-final `lean_dec`) keeps the header. -/
theorem iff_of_storeCount {memory later : Memory.State} {block : Block} {word : Value}
    (stored : memory.store .int32 block 0 word = some later) :
    SpecialHeader kind later block ↔ SpecialHeader kind memory block :=
  iff_of_eq (dereferenceLocation_store_int32_zero stored (.inr (by decide)) _ _)
    (Memory.State.load_store_other_same_block stored (.inr (by decide)))
    (fun high => Memory.State.rangePermission_store stored .current block (-8) high .freeable)
    (fun _ => Memory.State.load_store_other_same_block stored (.inl (by decide)))
    fun _ => dereferenceLocation_store_int32_zero stored (.inr (by decide)) _ _

/-- On a block with the header, the `mi_free` of `lean_del_core` succeeds: CompCert's `free` of
the range that the size word names. -/
theorem mallocFree {memory : Memory.State} {block : Block}
    (header : SpecialHeader kind memory block) :
    ∃ freed high, memory.mallocFree block = some freed ∧
      memory.free block (-8) high = some freed := by
  obtain ⟨size, word, freeable⟩ := header.sizeWord
  obtain ⟨freed, freeing⟩ :
      ∃ freed, memory.free block (-8) (Int.ofNat size.toNat) = some freed := by
    unfold Memory.State.free
    rw [ite_eq_left freeable]
    exact ⟨_, rfl⟩
  refine ⟨freed, _, ?_, freeing⟩
  unfold Memory.State.mallocFree
  rw [word]
  exact freeing

end SpecialHeader

/-- On a block with the header of a big number, `lean_del_core` frees the block, by CompCert's
`free` of the range that the size word names. -/
theorem MpzHeader.mpzRelease {memory : Memory.State} {block : Block}
    (header : MpzHeader memory block) :
    ∃ freed high, RefCountRuntimeLayer.MpzRelease memory block freed ∧
      memory.free block (-8) high = some freed := by
  obtain ⟨freed, high, mallocFreed, freeing⟩ := header.mallocFree
  exact ⟨freed, high, .intro header.tagRead mallocFreed, freeing⟩

/--
An object at `address` that the final `lean_dec` frees, at the world `allocation`, the source
state `source` and the memory `memory`: a constructor whose object fields the source release
keeps alive (`KeptFields`), at most `heapFields` of them heap objects
(`LocatedEntryRelation.exists_finalReleaseStep_of_keptFields`), or a big number whose block has
the header of a big number (`MpzHeader`, `LocatedEntryRelation.exists_finalReleaseStep_of_mpz`).
-/
def Freeable (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) (heapFields : Nat) (address : SourceAddress)
    (object : CertiLean.Runtime.HeapObject) : Prop :=
  (∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
        CertiLean.Runtime.KeptFields source objectFields ∧
        CertiLean.Runtime.heapCount objectFields ≤ heapFields) ∨
    (∃ value, object.payload = .mpz value) ∧ MpzHeader memory (allocation.embedding address)

namespace LocatedEntryRelation

section ExistsFinalReleaseStepOfKeptFields

open CertiLean.EmitC.CtorReleaseHeaderClight

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {childSurface : List Surface.Statement}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}

include program runtime projectionIds directContext function functionStringTable
    functionContinuation loweringState targetLocals targetTemps allocation targetMemory sourceJoins
    sourceState laterState objectId count check objects next clightTail root surfaceFunction
    surfaceArguments clightFunction clightArguments childSurface address object

/--
The final `dec x n c false k; next` emitted as one void call, on the constructor at
`address` of a final count (single-threaded or thread-shared 1, encoded by `1` or `-1`,
`RefCount.Final.encodes_eq`) whose object fields the source release keeps alive
(`kept`: each is tagged, an uncounted object, or a single-threaded object whose count is above
the number of times the fields name it). The source release from `sourceState` to `laterState`
(`release`) erases the object and decrements its heap fields in order; the C deletion loop of
`lean_dec_ref_cold` on the object's block runs `FieldDrops` over the same fields, a count write
`rc - 1` or a skip for each, and frees the block (`exists_fieldDrops`), reaching a memory
`cascadeMemory` related to `laterState`. Suppose that, given a word `rc` that encodes the count,
the block's validity, its count `rc`, the frontier of `cascadeMemory` and a `ColdRelease` of the
block from every memory that preserves the blocks of `targetMemory`, to a memory that preserves
the blocks of `cascadeMemory`, has the same frontier and agrees on every block not valid in
`targetMemory`, the target call reaches a memory satisfying `Call` that preserves every block of
`cascadeMemory` (`call`). Then there are a final memory satisfying `Call` and a world extending
`allocation` such that the located entry of `next` holds at the later world, `laterState` and the
final memory, and so do `CountsReady headroom` and `CountsAbove` at `floor` lowered by the
number of heap fields. The final memory keeps every set of blocks `reserved` that is valid in
`targetMemory` and that `allocation.embedding` avoids: the deletion loop writes only counts of
heap objects and frees the object's block. Every further entry premise kept by the count writes
(`KeepsDecrement`), the free (`KeepsRelease`) and target-only activity preserving every existing
block (`KeepsPreserveTarget`) holds at the later world, `laterState` and the final memory if it
holds at the start. `DecRef.exists_decRefColdExecution_of_coldRelease`
gives `call` for `lean_dec_ref`.
-/
theorem exists_finalReleaseStep_of_keptFields
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {Call : Memory.State → Prop}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState (.dec objectId count check false objects next) clightTail root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (lookup : sourceState.heap address = some object)
    (final : object.header.references.Final)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (kept : CertiLean.Runtime.KeptFields sourceState objectFields)
    (release :
      CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState)
    (call :
      ∀ {cascadeMemory : Memory.State} {rc : Int32},
        object.header.references.Encodes rc →
        targetMemory.validBlock (allocation.embedding address) →
        DecRef.CountAt targetMemory (allocation.embedding address) Offset.zero rc →
        cascadeMemory.nextBlock = targetMemory.nextBlock →
        (∀ inner, targetMemory.PreservesExistingBlocks inner →
          ∃ innerFinal,
            RefCountRuntimeLayer.ColdRelease inner (allocation.embedding address) innerFinal ∧
              cascadeMemory.PreservesExistingBlocks innerFinal ∧
              innerFinal.nextBlock = inner.nextBlock ∧
              ∀ other, ¬ targetMemory.validBlock other → inner.AgreesAt innerFinal other) →
        ∃ finalMemory, Call finalMemory ∧ cascadeMemory.PreservesExistingBlocks finalMemory)
    (parentEmission :
      Direct.emitBasicBlock directContext
          (.dec objectId count check false objects next) =
        .ok
          (.expression (.call surfaceFunction surfaceArguments .void) ::
            childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next = .ok childSurface)
    (functionLowering :
      (ToClight.lowerExpr LP64ClightContext.context surfaceFunction).run
          loweringState =
        .ok ({ setup := [], value := clightFunction }, loweringState))
    (argumentsLowering :
      (ToClight.lowerExprList LP64ClightContext.context
          surfaceArguments).run loweringState =
        .ok (([], clightArguments), loweringState)) :
    ∃ finalMemory laterAllocation,
      Call finalMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext function functionStringTable functionContinuation
          loweringState targetLocals targetTemps laterAllocation finalMemory sourceJoins
          laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - CertiLean.Runtime.heapCount objectFields)
          laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        ∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState finalMemory := by
  have relation := located.entry.invariant.state
  have constructor :=
    relation.runtime.constructors address object objectFields usizeFields scalarBytes lookup
      payload
  have validObject := relation.runtime.sourceWellFormed.validObjects address object lookup
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
  obtain ⟨_, tagBound, otherEq, fieldsBound, scalarBound, _⟩ := validObject
  have fieldsFit : objectFields.length < 256 := fieldsBound
  have scalarsFit : 8 * usizeFields.length + scalarBytes.length < 1024 := scalarBound
  obtain ⟨rc, rcRead, encodes⟩ := constructor.headerRead.rcRead
  have cold : CertiLean.Runtime.RcModel.decRefCold rc = none := by
    rcases final.encodes_eq encodes with rfl | rfl <;> decide
  have finalCount : object.header.references.Final := final
  have fieldRelease :
      CertiLean.Runtime.SynchronousRelease objectFields (sourceState.eraseObject address) []
        laterState := by
    cases release with
    | tail step rest =>
        cases step with
        | uncounted lookup' references =>
            obtain rfl := Option.some.inj (lookup.symm.trans lookup')
            rw [references] at finalCount
            cases finalCount
        | nonfinal lookup' decrement =>
            obtain rfl := Option.some.inj (lookup.symm.trans lookup')
            rw [finalCount.decrementNonfinal_eq_none] at decrement
            cases decrement
        | final lookup' _ children =>
            obtain rfl := Option.some.inj (lookup.symm.trans lookup')
            rw [payload] at children
            simp only [CertiLean.Runtime.Payload.synchronousChildren?,
              Option.some.injEq] at children
            subst children
            simpa using rest
  obtain ⟨kept', dropped, drops, droppedRelation, droppedCounts, droppedKeeps, droppedAbove, agree,
      droppedFrame, keptLookup, keptReads, laterEq, innerDrops⟩ :=
    GeneratedFunctionStateRelation.exists_fieldDrops payload objectFields (index := 0)
      List.drop_zero relation counts countsAbove lookup kept fieldRelease
  subst laterEq
  have droppedConstructor :=
    droppedRelation.runtime.constructors address object objectFields usizeFields scalarBytes
      keptLookup payload
  have fits :
      constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length <
        2 ^ 64 := by
    have := constructorBlockBytes_toNat_lt fieldsFit scalarsFit
    have := Int.self_le_toNat
      (constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length)
    omega
  obtain ⟨cascadeMemory, mallocFreed, freedEquation⟩ :=
    droppedConstructor.headerRead.storage.mallocFree_exists
      (fun uncounted => by
        rw [uncounted] at finalCount
        cases finalCount)
      fits
  have cascadeRelation := droppedRelation.release keptLookup freedEquation
  have valid := relation.runtime.heapBlockValid lookup
  have droppedValid := droppedRelation.runtime.heapBlockValid keptLookup
  have otherRead := constructor.headerRead.otherRead (by omega)
  rw [otherEq] at otherRead
  have cascadeNext : cascadeMemory.nextBlock = targetMemory.nextBlock :=
    (Memory.State.nextBlock_free freedEquation).trans
      (droppedRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm)
  obtain ⟨finalMemory, execution, preservation⟩ :=
    call encodes valid rcRead cascadeNext
      (fun inner toInner => by
        have read :
            ∀ {type offset bitfield value},
              Memory.dereference type targetMemory (allocation.embedding address) offset bitfield
                  value →
                Memory.dereference type inner (allocation.embedding address) offset bitfield
                  value := by
          intro type offset bitfield value dereference
          unfold Memory.dereference at dereference ⊢
          rw [← toInner.dereferenceLocation valid]
          exact dereference
        obtain ⟨innerDropped, innerFieldDrops, droppedPreservation, nextEq, agreeOff⟩ :=
          innerDrops inner toInner
        obtain ⟨innerFinal, innerFreed, finalPreservation⟩ :=
          droppedPreservation.mallocFreeExisting droppedValid mallocFreed
        exact
          ⟨innerFinal,
            .released (DecRef.CountAt.of_preservesExistingBlocks rcRead valid toInner) cold
              (.next
                (.intro (read constructor.layout.tagRead) (by omega) (read otherRead)
                  (Nat.lt_trans fieldsFit (by decide))
                  innerFieldDrops innerFreed)
                .done),
            finalPreservation, (Memory.State.nextBlock_mallocFree innerFreed).trans nextEq,
            fun other notValid =>
              (agreeOff other notValid).trans
                (Memory.State.mallocFree_agreesAt_of_ne
                  (fun equal => notValid (by rw [equal]; exact valid)) innerFreed)⟩)
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    cascadeRelation.preserveTarget preservation
  have agreeLocal :
      ∀ block, LocalBlock targetLocals block → targetMemory.AgreesAt cascadeMemory block :=
    fun block localBlock =>
      (agree block localBlock).trans
        (Memory.State.free_agreesAt_of_ne
          (fun equal =>
            droppedRelation.runtime.heapBlock_not_reserved keptLookup
              (by subst equal; exact localBlock))
          freedEquation)
  exact
    ⟨finalMemory, laterAllocation, execution, extension,
      located.afterDecrement keptReads agreeLocal cascadeRelation.callerLocals extension
        preservation laterRelation parentEmission childEmission functionLowering
        argumentsLowering,
      (droppedCounts.release droppedRelation.runtime keptLookup freedEquation).preserveTarget
        cascadeRelation.runtime extension preservation,
      droppedAbove.eraseObject keptLookup final,
      fun reserved reservedValid avoids => by
        have freeFrame : dropped.PreservesReservedBlocks reserved cascadeMemory :=
          { frontierMonotone := by
              rw [Memory.State.nextBlock_free freedEquation]
              exact Nat.le_refl _
            agrees := fun block member =>
              Memory.State.free_agreesAt_of_ne
                (fun equal : block = allocation.embedding address =>
                  avoids address (relation.runtime.heapAddressBelow lookup) (equal ▸ member))
                freedEquation }
        exact ((droppedFrame reserved avoids).trans freeFrame).trans
          (preservation.preservesReservedBlocks fun block member => by
            have validBefore := reservedValid block member
            unfold Memory.State.validBlock at validBefore ⊢
            rw [cascadeNext]
            exact validBefore),
      fun _ keepsDecrement keepsRelease keepsPreserve holds =>
        keepsPreserve cascadeRelation.runtime extension preservation
          (keepsRelease droppedRelation.runtime keptLookup freedEquation
            (droppedKeeps _ keepsDecrement holds))⟩

/--
The final `dec x n c false k; next` emitted as one void call, on the big number at `address` of
a final count (single-threaded or thread-shared 1, encoded by `1` or `-1`) whose block has the
header of a big number (`header`, `MpzHeader`). The source release from `sourceState` to
`laterState` (`release`) erases the object, which names no other object; the deletion loop of
`lean_dec_ref_cold` on the block runs `lean_del_core` on the big number, which frees the block
(`RefCountRuntimeLayer.Cascade.mpz`, `MpzHeader.mpzRelease`), reaching a memory `cascadeMemory`
related to `laterState`. Given the premise `call` of `exists_finalReleaseStep_of_keptFields` (the
target call reaches a memory satisfying `Call` that preserves every block of `cascadeMemory` from
the cold release of the block), there are a final memory satisfying `Call` and a world extending
`allocation` such that the located entry of `next` holds at the later world, `laterState` and the
final memory, and so do `CountsReady headroom` and `CountsAbove floor`. The final memory keeps
every set of blocks `reserved` that is valid in `targetMemory` and that `allocation.embedding`
avoids, and every further entry premise kept by the free (`KeepsRelease`) and target-only activity
preserving every existing block (`KeepsPreserveTarget`) holds at the later world, `laterState` and
the final memory if it holds at the start.
-/
theorem exists_finalReleaseStep_of_mpz
    {value : Int}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {Call : Memory.State → Prop}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState (.dec objectId count check false objects next) clightTail root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (lookup : sourceState.heap address = some object)
    (final : object.header.references.Final)
    (payload : object.payload = .mpz value)
    (header : MpzHeader targetMemory (allocation.embedding address))
    (release :
      CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState)
    (call :
      ∀ {cascadeMemory : Memory.State} {rc : Int32},
        object.header.references.Encodes rc →
        targetMemory.validBlock (allocation.embedding address) →
        DecRef.CountAt targetMemory (allocation.embedding address) Offset.zero rc →
        cascadeMemory.nextBlock = targetMemory.nextBlock →
        (∀ inner, targetMemory.PreservesExistingBlocks inner →
          ∃ innerFinal,
            RefCountRuntimeLayer.ColdRelease inner (allocation.embedding address) innerFinal ∧
              cascadeMemory.PreservesExistingBlocks innerFinal ∧
              innerFinal.nextBlock = inner.nextBlock ∧
              ∀ other, ¬ targetMemory.validBlock other → inner.AgreesAt innerFinal other) →
        ∃ finalMemory, Call finalMemory ∧ cascadeMemory.PreservesExistingBlocks finalMemory)
    (parentEmission :
      Direct.emitBasicBlock directContext
          (.dec objectId count check false objects next) =
        .ok
          (.expression (.call surfaceFunction surfaceArguments .void) ::
            childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next = .ok childSurface)
    (functionLowering :
      (ToClight.lowerExpr LP64ClightContext.context surfaceFunction).run
          loweringState =
        .ok ({ setup := [], value := clightFunction }, loweringState))
    (argumentsLowering :
      (ToClight.lowerExprList LP64ClightContext.context
          surfaceArguments).run loweringState =
        .ok (([], clightArguments), loweringState)) :
    ∃ finalMemory laterAllocation,
      Call finalMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext function functionStringTable functionContinuation
          loweringState targetLocals targetTemps laterAllocation finalMemory sourceJoins
          laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove floor laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        ∀ premise, KeepsRelease premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState finalMemory := by
  have relation := located.entry.invariant.state
  have finalCount : object.header.references.Final := final
  obtain rfl : laterState = sourceState.eraseObject address := by
    cases release with
    | tail step rest =>
        cases step with
        | uncounted found references =>
            obtain rfl := Option.some.inj (lookup.symm.trans found)
            rw [references] at finalCount
            cases finalCount
        | nonfinal found decrement =>
            obtain rfl := Option.some.inj (lookup.symm.trans found)
            rw [finalCount.decrementNonfinal_eq_none] at decrement
            cases decrement
        | final found _ children =>
            obtain rfl := Option.some.inj (lookup.symm.trans found)
            rw [payload] at children
            obtain rfl : _ = [] := (Option.some.inj children).symm
            cases rest with
            | refl => rfl
            | tail step _ => cases step
  obtain ⟨⟨rc, rcRead, encodes⟩, _, _⟩ := counts _ _ lookup
  have cold : CertiLean.Runtime.RcModel.decRefCold rc = none := by
    rcases final.encodes_eq encodes with rfl | rfl <;> decide
  obtain ⟨cascadeMemory, _, mpzRelease, freedEquation⟩ := header.mpzRelease
  have mallocFreed :
      targetMemory.mallocFree (allocation.embedding address) = some cascadeMemory := by
    cases mpzRelease with
    | intro _ freeing => exact freeing
  have cascadeRelation := relation.release lookup freedEquation
  have valid := relation.runtime.heapBlockValid lookup
  have cascadeNext : cascadeMemory.nextBlock = targetMemory.nextBlock :=
    Memory.State.nextBlock_free freedEquation
  obtain ⟨finalMemory, execution, preservation⟩ :=
    call encodes valid rcRead cascadeNext
      (fun inner toInner => by
        obtain ⟨innerFinal, innerFree, finalPreservation⟩ :=
          toInner.mallocFreeExisting valid mallocFreed
        have innerTag := header.tagRead
        unfold Memory.dereference at innerTag
        rw [toInner.dereferenceLocation valid] at innerTag
        exact
          ⟨innerFinal,
            .released (DecRef.CountAt.of_preservesExistingBlocks rcRead valid toInner) cold
              (.mpz (.intro innerTag innerFree) .done),
            finalPreservation, Memory.State.nextBlock_mallocFree innerFree,
            fun other notValid =>
              Memory.State.mallocFree_agreesAt_of_ne
                (fun equal => notValid (by rw [equal]; exact valid)) innerFree⟩)
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    cascadeRelation.preserveTarget preservation
  have agreeLocal :
      ∀ block, LocalBlock targetLocals block → targetMemory.AgreesAt cascadeMemory block :=
    fun block localBlock =>
      Memory.State.free_agreesAt_of_ne
        (fun equal =>
          relation.runtime.heapBlock_not_reserved lookup (by subst equal; exact localBlock))
        freedEquation
  exact
    ⟨finalMemory, laterAllocation, execution, extension,
      located.afterDecrement (fun _ => rfl) agreeLocal cascadeRelation.callerLocals extension
        preservation laterRelation parentEmission childEmission functionLowering
        argumentsLowering,
      (counts.release relation.runtime lookup freedEquation).preserveTarget
        cascadeRelation.runtime extension preservation,
      countsAbove.eraseObject lookup final,
      fun reserved reservedValid avoids => by
        have freeFrame : targetMemory.PreservesReservedBlocks reserved cascadeMemory :=
          { frontierMonotone := by
              rw [cascadeNext]
              exact Nat.le_refl _
            agrees := fun block member =>
              Memory.State.free_agreesAt_of_ne
                (fun equal : block = allocation.embedding address =>
                  avoids address (relation.runtime.heapAddressBelow lookup) (equal ▸ member))
                freedEquation }
        exact freeFrame.trans
          (preservation.preservesReservedBlocks fun block member => by
            have validBefore := reservedValid block member
            unfold Memory.State.validBlock at validBefore ⊢
            rw [cascadeNext]
            exact validBefore),
      fun _ keepsRelease keepsPreserve holds =>
        keepsPreserve cascadeRelation.runtime extension preservation
          (keepsRelease relation.runtime lookup freedEquation holds)⟩

end ExistsFinalReleaseStepOfKeptFields

section ExistsFinalDecRefStep

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    program runtime primitives ids directContext lowered functionContinuation executionContinuation
    targetLocals

/--
One final step of a nonpersistent single decrement `dec x 1 false false none`, emitted as
`lean_dec_ref(x)`, for every result relation. From a located entry of the `dec` at
`targetMemory` where `CountsReady headroom` and `CountsAbove floor` hold, a typed source state,
`x` reading a constructor at `address` of single-threaded count 1 whose object fields the source
release keeps alive (`kept`: each is tagged, an uncounted object, or a single-threaded object
whose count is above the number of times the fields name it) and a source decrement of it,
there are a final memory and a world extending `allocation` at which the located entry of
`next`, `CountsReady headroom`, `CountsAbove` at `floor` lowered by the number of heap fields
and the source typing hold of the released state. The call keeps every set of blocks that is
valid in `targetMemory` and that the world avoids
(`exists_finalReleaseStep_of_keptFields`), and every further entry premise kept by
`KeepsDecrement`, `KeepsRelease` and `KeepsPreserveTarget` holds at the later world, state and
memory if it holds at the start. Every recursive simulation of `next` from there, for
any result relation and source result, extends to one of the `dec` from `targetMemory`: the
target runs one call of the Clight1 `lean_dec_ref`, whose call of `lean_dec_ref_cold` is the
`ColdRelease.released` transition of a runtime that includes the reference-count layer
(`includes`). The premises `decrementRefinement`, `checkedProgramInput`, `release`,
`objectLayout`, `namesNodup` and `functionNames` are those of `exists_nonfinalDecRefStep`.
-/
theorem exists_finalDecRefStep
    {sourceJoins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : CertiLean.Runtime.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (located :
      LocatedEntryRelation program runtime ids.projection
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 false false none next) [])
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead :
      (Runtime.model primitives).read sourceState objectId = some (.heap address))
    (decrementStep :
      (Runtime.model primitives).decrement (.heap address) 1 false false none sourceState
        laterState)
    (lookup : sourceState.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (kept : CertiLean.Runtime.KeptFields sourceState objectFields) :
    ∃ finalMemory laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime ids.projection
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          finalMemory sourceJoins laterState next [] ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - CertiLean.Runtime.heapCount objectFields)
          laterState ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps finalMemory
              sourceJoins laterState next sourceResult [] →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.dec objectId 1 false false none next)
                sourceResult []) := by
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  have synchronous :
      CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState := by
    cases decrementRefinement.decrement decrementStep with
    | genericHeap _ synchronous => exact synchronous
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead (by intro _ equality; cases equality)
      read.argumentEmission
  obtain ⟨statement_eq, functionLowering⟩ :=
    DecRef.decrementCall_lowering release read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  have decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefMember
  have getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.getRcMember
  have decRefColdMember :
      (ids.decRefCold,
          .function (CtorReleaseHeaderClight.decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefColdMember
  have secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have getRcDistinct : ids.getRc ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.getRcIdentifier_eq release.objectParameterIdentifier_eq
  have decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.decRefColdIdentifier_eq release.objectParameterIdentifier_eq
  obtain
      ⟨finalMemory, laterAllocation,
        ⟨⟨entryMemory, countMemory, innerCountMemory, callMemory, execution⟩⟩,
        extension, childLocated, laterCounts, cascadeAbove, frame, keeps⟩ :=
    exists_finalReleaseStep_of_keptFields located counts countsAbove lookup
      (by rw [single]; exact .singleThreaded) payload kept synchronous
      (fun encodes valid count cascadeNext cold => by
        rw [single] at encodes
        obtain rfl : _ = (1 : Int32) := Int32.toInt_inj.mp (by simpa using encodes.2)
        exact DecRef.exists_decRefColdExecution_of_coldRelease program runtime includes
          (DecRef.objectPointerType_eq release) objectLayout namesNodup getRcMember
          decRefColdMember secondDistinct callDistinct getRcDistinct decRefColdDistinct valid
          count (by decide) (by decide) cascadeNext cold)
      parentEmission childEmission functionLowering argumentsLowering
  refine
    ⟨finalMemory, laterAllocation, extension, childLocated, laterCounts, cascadeAbove,
      sourceTyped.ofReads reads, frame, keeps, ?_⟩
  intro resultRelation sourceResult child
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have pointer : read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [ids.projection.objectPointerType]
        [.pointer (allocation.embedding address) Offset.zero] := by
    rw [← DecRef.objectPointerType_eq release, ← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        (read.toTargetRead.objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program runtime) (locals := targetLocals)
          (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.decRef = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec_ref" ids.decRef
        (OwnershipDecrementFunctionNames.generatedNameSeparation false none)
        release.decRefIdentifier_eq))
  have callSteps :=
    DecRef.unaryVoidCall_steps_of_member program runtime namesNodup decRefMember
      (GeneratedMain.Clight1Execution.RefCount.decRefFunction_type ids)
      (caller := lowered.function)
      (continuation :=
        .sequence
          (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ []))
          executionContinuation)
      localAbsent arguments (execution.callee targetLocals targetTemps)
  have statementSteps :=
    ClightSemantics.Steps.cons ClightSemantics.Step.sequence
      (ClightSemantics.Steps.cons ClightSemantics.Step.skipSequence callSteps)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.decrement valueRead decrementStep child.simulation.sourceExecution) parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps (by intro equality; cases equality)⟩

/--
A nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`,
at an entry where `x` reads a constructor at `address` of single-threaded count 1 whose
object fields the source release keeps alive (`cascade`: each field is tagged, an uncounted
object, or a single-threaded object whose count is above the number of times the fields name
it; at most `heapFields` fields are heap objects), extends a counted recursive simulation of
its continuation `next` at `headroom` and `floor` lowered by `heapFields` to a recursive
basic-block simulation of `dec x 1 false false none; next` at that entry. The source release
erases the object and decrements its heap fields; the target runs one call of the Clight1
`lean_dec_ref`, whose call of `lean_dec_ref_cold` is the `ColdRelease.released` transition of
a runtime that includes the reference-count layer (`includes`): the deletion loop drops the
fields in order and frees the block (`exists_finalDecRefStep`). The primitive decrement refines
the concrete one (`decrementRefinement`), the runtime header of the checked program carries the
Clight1 release chain `release`, `checkedProgramInput` fixes the checked program,
`objectLayout` the `lean_object` composite, `namesNodup` the distinct global names and
`functionNames` the function's emitted names.
-/
theorem decReleaseSimulation_of_keptFields
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {heapFields : Nat}
    (nextRecursive :
      CountedLocatedRecursive program runtime primitives ids.projection
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom
        (fun fvarId => floor fvarId - heapFields) next)
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State}
    (located :
      LocatedEntryRelation program runtime ids.projection
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 false false none next) [])
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.dec objectId 1 false false none next) sourceResult)
    (cascade :
      ∀ address, sourceState.read objectId = some (.heap address) →
        ∃ object objectFields usizeFields scalarBytes,
          sourceState.heap address = some object ∧
            object.header.references = .singleThreaded 1 ∧
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            CertiLean.Runtime.KeptFields sourceState objectFields ∧
            CertiLean.Runtime.heapCount objectFields ≤ heapFields) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (ResultRelation program runtime primitives
            ids.projection executionContinuation.callContinuation targetLocals rootAllocation)
          sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.dec objectId 1 false false none next) sourceResult []) := by
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases decrementRefinement.decrement decrementStep with
    | genericHeap _ _ => exact ⟨_, rfl⟩
  obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, kept,
      heapBound⟩ :=
    cascade address valueRead
  obtain ⟨_, _, extension, childLocated, laterCounts, cascadeAbove, laterTyped, _, _, extend⟩ :=
    exists_finalDecRefStep (certified := certified)
      (executionContinuation := executionContinuation) decrementRefinement
      checkedProgramInput release includes objectLayout namesNodup functionNames located
      counts countsAbove sourceTyped valueRead decrementStep lookup single payload kept
  obtain ⟨child⟩ :=
    nextRecursive childLocated laterCounts (cascadeAbove.mono (fun _ => by omega)) laterTyped
      (rootExtension.trans extension) nextExecution
  exact extend child

end ExistsFinalDecRefStep

section ExistsFinalDecStep

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    program base primitives ids directContext lowered functionContinuation executionContinuation
    targetLocals

omit moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified in
/-- Complete a final or cold decrement using the heap helper selected by
the checked unit. The source, frame, and recursive simulation are common
to internal and external helpers. -/
theorem exists_finalDecStepWith
    {sourceJoins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (site : DecRef.CheckedSite program ids)
    (zeroRun : ∀ {memory : Memory.State} {block : Block},
      memory.validBlock block → DecRef.CountAt memory block Offset.zero 0 →
      DecRef.PointerRun program (IsScalarRuntimeLayer.extend base) ids block memory memory)
    (coldRun : ∀ (locals : ClightSemantics.LocalEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
        (temps : ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
        {memory cascadeMemory : Memory.State} {block : Block} {rc : Int32},
      memory.validBlock block → DecRef.CountAt memory block Offset.zero rc →
      ¬ 1 < rc → rc ≠ 0 → cascadeMemory.nextBlock = memory.nextBlock →
      (∀ inner, memory.PreservesExistingBlocks inner →
        ∃ dropped, RefCountRuntimeLayer.ColdRelease inner block dropped ∧
          cascadeMemory.PreservesExistingBlocks dropped ∧ dropped.nextBlock = inner.nextBlock ∧
          ∀ other, ¬ memory.validBlock other → inner.AgreesAt dropped other) →
      ∃ final, Nonempty (CtorReleaseExecution.UnaryVoidInternalCalleeExecution
        (clightModel program (IsScalarRuntimeLayer.extend base))
        (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        (GeneratedMain.DataRuntimeHeaderClight.decFunction ids) (.pointer block Offset.zero)
        locals temps memory final) ∧ cascadeMemory.PreservesExistingBlocks final)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {heapFields : Nat}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : CertiLean.Runtime.State}
    {value : SourceValue}
    (located :
      LocatedEntryRelation program (IsScalarRuntimeLayer.extend base)
        projectionIds directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 true false none next)
        clightTail root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead : (Runtime.model primitives).read sourceState objectId = some value)
    (decrementStep :
      (Runtime.model primitives).decrement value 1 true false none sourceState laterState)
    (cascade :
      ∀ address, value = .heap address →
        ∃ object,
          sourceState.heap address = some object ∧
            (((object.header.references = .uncounted ∨ object.header.references = .stuck) ∨
                ∃ references, object.header.references = .multiThreaded (references + 2)) ∨
              object.header.references.Final ∧
                Freeable allocation sourceState targetMemory heapFields address object)) :
    ∃ finalMemory laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program (IsScalarRuntimeLayer.extend base) projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          finalMemory sourceJoins laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - heapFields) laterState ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
              executionContinuation targetLocals targetTemps finalMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.dec objectId 1 true false none next)
                sourceResult clightTail) := by
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  have shape :
      (∃ payload, value = .tagged payload ∧ laterState = sourceState) ∨
        ∃ address, value = .heap address ∧
          CertiLean.Runtime.SynchronousRelease [.heap address] sourceState []
            laterState := by
    cases decrementRefinement.decrement decrementStep with
    | taggedChecked payload => exact .inl ⟨payload, rfl, rfl⟩
    | genericHeap _ synchronous => exact .inr ⟨_, rfl, synchronous⟩
  have object : ∀ scalar, value ≠ .scalar scalar := by
    rcases shape with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> (intro _ equality; cases equality)
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  obtain ⟨read⟩ : Nonempty _ := ⟨lexicalEntry.capturedReads.capture inScope valueRead⟩
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead object read.argumentEmission
  obtain ⟨statement_eq, functionLowering⟩ :=
    DecRef.decrementCall_loweringAt (check := true) site.pointer site.decIdentifier_eq
      read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  obtain ⟨pointer, decName, decMember, isScalarMember, callDistinct, isScalarDistinct⟩ := site
  obtain
      ⟨finalMemory, laterAllocation, ⟨callee⟩, extension, childLocated, laterCounts,
        laterAbove, frame, keeps⟩ :
      ∃ finalMemory laterAllocation,
        Nonempty
            (CtorReleaseExecution.UnaryVoidInternalCalleeExecution
              (clightModel program (IsScalarRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
              (GeneratedMain.DataRuntimeHeaderClight.decFunction ids) read.targetValue
              targetLocals targetTemps targetMemory finalMemory) ∧
          allocation.Extends laterAllocation ∧
          LocatedEntryRelation program (IsScalarRuntimeLayer.extend base)
            projectionIds
            directContext lowered.function lowered.stringTable functionContinuation
            loweringState targetLocals targetTemps laterAllocation finalMemory sourceJoins
            laterState next clightTail root ∧
          CountsReady headroom laterAllocation laterState finalMemory ∧
          CountsAbove (fun fvarId => floor fvarId - heapFields) laterState ∧
          (∀ reserved : Block → Prop,
            (∀ block, reserved block → targetMemory.validBlock block) →
            allocation.embedding.Avoids reserved →
            targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
          ∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory := by
    rcases shape with ⟨payload, rfl, rfl⟩ | ⟨address, rfl, synchronous⟩
    · have tagged : read.targetValue = .long (taggedWord payload) := by
        have representation := read.valueRelated.representation
        revert representation
        generalize read.targetValue = target
        intro representation
        cases representation
        rfl
      have relation := located.entry.invariant.state
      obtain ⟨finalMemory, ⟨⟨_, execution⟩⟩, preservation⟩ :=
        DecRef.exists_decScalarExecution program base namesNodup isScalarMember
          callDistinct isScalarDistinct targetMemory payload
      obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
        relation.preserveTarget preservation
      rw [tagged]
      exact
        ⟨finalMemory, laterAllocation, ⟨execution.callee targetLocals targetTemps⟩, extension,
          located.afterDecrement reads (fun _ _ => .refl _ _) relation.callerLocals extension
            preservation laterRelation parentEmission childEmission functionLowering
            argumentsLowering,
          counts.preserveTarget relation.runtime extension preservation,
          countsAbove.mono (fun _ => by omega),
          fun _ valid _ => preservation.preservesReservedBlocks valid,
          fun _ _ _ keepsPreserve holds =>
            keepsPreserve relation.runtime extension preservation holds⟩
    · obtain ⟨object, lookup, (kept | ⟨references, multi⟩) | ⟨final, freeable⟩⟩ :=
        cascade address rfl
      · have unchanged : laterState = sourceState := by
          rcases kept with persistent | stuck
          · exact synchronous.eq_of_decrementNonfinal_self lookup (by rw [persistent]; rfl)
              (fun final => by rw [persistent] at final; cases final)
          · exact synchronous.eq_of_decrementNonfinal_self lookup (by rw [stuck]; rfl)
              (fun final => by rw [stuck] at final; cases final)
        subst unchanged
        have relation := located.entry.invariant.state
        obtain ⟨rc, countRead, encodes⟩ := (counts address object lookup).1
        have valid := relation.runtime.heapBlockValid lookup
        obtain ⟨finalMemory, execution, preservation⟩ :
            ∃ finalMemory, Nonempty (CtorReleaseExecution.UnaryVoidInternalCalleeExecution
              (clightModel program (IsScalarRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
              (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
              (.pointer (allocation.embedding address) Offset.zero)
              targetLocals targetTemps targetMemory finalMemory) ∧
                targetMemory.PreservesExistingBlocks finalMemory := by
          rcases kept with persistent | stuck
          · rw [persistent] at encodes
            have zero : rc = 0 := encodes
            subst zero
            exact zeroRun valid countRead targetLocals targetTemps
          · rw [stuck] at encodes
            have band : (-0x60000000 : Int) ≥ rc.toInt :=
              (CertiLean.Runtime.RcModel.isDropStopped_iff rc).mp encodes
            have notAbove : ¬ 1 < rc := by
              rw [Int32.lt_iff_toInt_lt, Int32.toInt_one]
              omega
            have nonzero : rc ≠ 0 := by
              intro equal
              rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_zero] at equal
              omega
            have retained : CertiLean.Runtime.RcModel.decRefCold rc = some rc := by
              have drop := CertiLean.Runtime.RcModel.decRef_of_isDropStopped encodes
              have nonzeroWord : (rc != 0) = true := bne_iff_ne.mpr nonzero
              simp only [CertiLean.Runtime.RcModel.decRef, GT.gt, notAbove, nonzeroWord,
                ↓reduceIte] at drop
              exact drop
            exact coldRun targetLocals targetTemps valid countRead notAbove nonzero
              rfl (fun inner preserved =>
                ⟨inner,
                  .retained (countRead.of_preservesExistingBlocks valid preserved) retained,
                  preserved, rfl, fun _ _ => .refl _ _⟩)
        obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
          relation.preserveTarget preservation
        rw [(EmbeddedValueRelation.heap_iff.mp read.valueRelated).2]
        exact
          ⟨finalMemory, laterAllocation, execution, extension,
            located.afterDecrement reads (fun _ _ => .refl _ _) relation.callerLocals extension
              preservation laterRelation parentEmission childEmission functionLowering
              argumentsLowering,
            counts.preserveTarget relation.runtime extension preservation,
            countsAbove.mono (fun _ => by omega),
            fun _ valid _ => preservation.preservesReservedBlocks valid,
            fun _ _ _ keepsPreserve holds =>
              keepsPreserve relation.runtime extension preservation holds⟩
      · have step :
            CertiLean.Runtime.DecrementNonfinal (.heap address) true false none sourceState
              laterState :=
          synchronous.decrementNonfinal_of_not_final lookup
            (fun final => by
              rw [multi] at final
              generalize equal : references + 2 = count at final
              cases final
              omega)
            true none
        have laterAbove : CountsAbove floor laterState := by
          cases step with
          | heap found _ =>
              rw [lookup] at found
              cases found
              refine countsAbove.replaceObject lookup (fun _ => Nat.le_refl _) ?_
              intro _ _ _ single
              rw [multi] at single
              cases single
        obtain ⟨rc, countRead, encodes⟩ := (counts address object lookup).1
        rw [multi] at encodes
        have bound : references + 2 < 0x60000000 := encodes.2.1
        have encoded : rc.toInt = -((references + 2 : Nat) : Int) := encodes.2.2
        have live : CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP < rc := by
          rw [Int32.lt_iff_toInt_lt, CertiLean.Runtime.RcModel.toInt_LEAN_RC_STICKY_DROP]
          omega
        have belowOne : rc < -1 := by
          rw [Int32.lt_iff_toInt_lt, CertiLean.Runtime.RcModel.toInt_neg_one]
          omega
        have notAbove : ¬ 1 < rc := by
          rw [Int32.lt_iff_toInt_lt, Int32.toInt_one]
          omega
        have nonzero : rc ≠ 0 := by
          intro equal
          rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_zero] at equal
          omega
        have dropped := CertiLean.Runtime.RcModel.decRef_of_live_mt live belowOne
        have cold : CertiLean.Runtime.RcModel.decRefCold rc = some (rc + 1) := by
          have nonzeroWord : (rc != 0) = true := bne_iff_ne.mpr nonzero
          have drop := dropped
          simp only [CertiLean.Runtime.RcModel.decRef, GT.gt, notAbove, nonzeroWord,
            ↓reduceIte] at drop
          exact drop
        have changed : rc + 1 ≠ rc := by
          intro equal
          have values := congrArg Int32.toInt equal
          rw [CertiLean.Runtime.RcModel.toInt_add_one belowOne] at values
          omega
        obtain
            ⟨finalMemory, laterAllocation, execution, extension, childLocated,
              laterCounts, frame, keeps⟩ :=
          exists_nonfinalDecrementStep located counts step reads countRead nonzero dropped
            (fun valid stored storedEquation =>
              coldRun targetLocals targetTemps valid countRead notAbove
                nonzero (Memory.State.nextBlock_store storedEquation)
                (fun inner preserved => by
                  obtain ⟨innerFinal, innerStore, innerPreservation⟩ :=
                    preserved.storeExisting valid storedEquation
                  exact
                    ⟨innerFinal,
                      .counted (countRead.of_preservesExistingBlocks valid preserved) cold
                        changed innerStore,
                      innerPreservation, Memory.State.nextBlock_store innerStore,
                      fun other notValid =>
                        Memory.State.store_agreesAt_of_ne
                          (fun same => notValid (by rw [same]; exact valid)) innerStore⟩))
            parentEmission childEmission functionLowering argumentsLowering
        rw [(EmbeddedValueRelation.heap_iff.mp read.valueRelated).2]
        exact
          ⟨finalMemory, laterAllocation, execution, extension,
            childLocated, laterCounts, laterAbove.mono (fun _ => by omega), frame,
            fun premise keepsDecrement _ keepsPreserve holds =>
              keeps premise keepsDecrement keepsPreserve holds⟩
      rw [(EmbeddedValueRelation.heap_iff.mp read.valueRelated).2]
      rcases freeable with
        ⟨objectFields, usizeFields, scalarBytes, payload, kept, fieldsBound⟩ |
          ⟨⟨mpzValue, payload⟩, header⟩
      · obtain
            ⟨finalMemory, laterAllocation, execution, extension, childLocated,
              laterCounts, cascadeAbove, frame, keeps⟩ :=
          exists_finalReleaseStep_of_keptFields located counts countsAbove lookup final payload
            kept synchronous
            (fun encodes valid count cascadeNext cold => by
              rcases final.encodes_eq encodes with rfl | rfl <;>
              exact coldRun targetLocals targetTemps valid count (by decide)
                (by decide) cascadeNext cold)
            parentEmission childEmission functionLowering argumentsLowering
        exact
          ⟨finalMemory, laterAllocation, execution, extension,
            childLocated, laterCounts, cascadeAbove.mono (fun _ => by omega), frame, keeps⟩
      · obtain
            ⟨finalMemory, laterAllocation, execution, extension, childLocated,
              laterCounts, cascadeAbove, frame, keeps⟩ :=
          exists_finalReleaseStep_of_mpz located counts countsAbove lookup final payload header
            synchronous
            (fun encodes valid count cascadeNext cold => by
              rcases final.encodes_eq encodes with rfl | rfl <;>
              exact coldRun targetLocals targetTemps valid count (by decide)
                (by decide) cascadeNext cold)
            parentEmission childEmission functionLowering argumentsLowering
        exact
          ⟨finalMemory, laterAllocation, execution, extension,
            childLocated, laterCounts, cascadeAbove.mono (fun _ => by omega), frame,
            fun premise _ keepsRelease keepsPreserve => keeps premise keepsRelease keepsPreserve⟩
  refine
    ⟨finalMemory, laterAllocation, extension, childLocated, laterCounts, laterAbove,
      sourceTyped.ofReads reads, frame, keeps, ?_⟩
  intro resultRelation sourceResult child
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have arguments :
      ClightSemantics.EvalExprList (clightModel program (IsScalarRuntimeLayer.extend base))
        targetLocals targetTemps targetMemory
        [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [ids.projection.objectPointerType] [read.targetValue] := by
    rw [← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        (read.toTargetRead.objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program (IsScalarRuntimeLayer.extend base))
          (locals := targetLocals) (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.dec = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec" ids.dec
        (OwnershipDecrementFunctionNames.generatedNameSeparation true none)
        decName))
  have callSteps :=
    DecRef.unaryVoidCall_steps_of_member program (IsScalarRuntimeLayer.extend base)
      namesNodup decMember
      (GeneratedMain.Clight1Execution.RefCount.decFunction_type ids)
      (caller := lowered.function)
      (continuation :=
        .sequence
          (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
          executionContinuation)
      localAbsent arguments callee
  have statementSteps :=
    ClightSemantics.Steps.cons ClightSemantics.Step.sequence
      (ClightSemantics.Steps.cons ClightSemantics.Step.skipSequence callSteps)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.decrement valueRead decrementStep child.simulation.sourceExecution) parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps (by intro equality; cases equality)⟩

/--
One step of a nonpersistent single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`,
other than the store of `rc - 1` at a single-threaded count above 1 (`exists_nonfinalDecStep`),
for every result relation, on the concrete model whose runtime includes the adapted
`lean_is_scalar` (`IsScalarRuntimeLayer.extend base`) and the reference-count layer (`includes`).
From a located entry of the `dec` at `targetMemory` where `CountsReady headroom` and `CountsAbove
floor` hold, a typed source state, `x` reading `value` and a source decrement of it to `laterState`,
where a heap `value` is an uncounted (persistent) object, a stuck object, a thread-shared object of
count above 1 or an object of a final count (`RefCount.Final`: single-threaded or thread-shared 1,
encoded by `1` or `-1`) that the final `lean_dec` frees (`cascade`, `Freeable`: a constructor whose
object fields the source release keeps alive, at most `heapFields` of them heap objects, or a big
number whose block has the header of a big number),
there are a final memory and a world extending `allocation` at which the located entry of `next`,
`CountsReady headroom`, `CountsAbove` at `floor` lowered by `heapFields` and the source typing hold
of `laterState`. The call keeps every set of blocks that is valid in `targetMemory` and that the
world avoids, and every further entry premise kept by `KeepsDecrement`, `KeepsRelease` and
`KeepsPreserveTarget` holds at the later world, state and memory if it holds at the start. Every
recursive simulation of `next` from there, for any result relation and source result, extends to one
of the `dec` from `targetMemory`. On a tagged value the source state is unchanged and the target
runs the scalar path of the Clight1 `lean_dec` (`DecRef.exists_decScalarExecution`). On the
uncounted object the source state is unchanged too, and the target runs the heap path of
`lean_dec`, whose inner `lean_dec_ref` reads the count 0 twice and returns
(`DecRef.exists_decHeapZeroExecution`). On the stuck object the source state is unchanged as
well, and the inner `lean_dec_ref` calls `lean_dec_ref_cold`, which returns at once on a word of
the drop band (`RefCountRuntimeLayer.ColdRelease.retained`,
`DecRef.exists_decHeapColdExecution_of_coldRelease`). On the thread-shared object of count above 1
the source decrement lowers its count by one, and the inner `lean_dec_ref` calls
`lean_dec_ref_cold`, which adds one to the negative count word and stores it
(`RcModel.decRef_of_live_mt`, `RefCountRuntimeLayer.ColdRelease.counted`,
`exists_nonfinalDecrementStep`). On the constructor the source release
erases the object and decrements its heap fields, and the target runs the heap path of `lean_dec`,
whose inner `lean_dec_ref` call is the cold release that drops the fields in order and frees the
block (`exists_finalReleaseStep_of_keptFields` with
`DecRef.exists_decHeapColdExecution_of_coldRelease`).
On the big number the source release erases the object and the cold release frees its block
(`exists_finalReleaseStep_of_mpz`). The premises `decrementRefinement`, `checkedProgramInput`,
`release`, `objectLayout`, `namesNodup` and `functionNames` are those of `exists_finalDecRefStep`.
-/
theorem exists_finalDecStep
    {sourceJoins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {heapFields : Nat}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : CertiLean.Runtime.State}
    {value : SourceValue}
    (located :
      LocatedEntryRelation program (IsScalarRuntimeLayer.extend base)
        ids.projection directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 true false none next)
        clightTail root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueRead : (Runtime.model primitives).read sourceState objectId = some value)
    (decrementStep :
      (Runtime.model primitives).decrement value 1 true false none sourceState laterState)
    (cascade :
      ∀ address, value = .heap address →
        ∃ object,
          sourceState.heap address = some object ∧
            (((object.header.references = .uncounted ∨ object.header.references = .stuck) ∨
                ∃ references, object.header.references = .multiThreaded (references + 2)) ∨
              object.header.references.Final ∧
                Freeable allocation sourceState targetMemory heapFields address object)) :
    ∃ finalMemory laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program (IsScalarRuntimeLayer.extend base) ids.projection
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          finalMemory sourceJoins laterState next clightTail root ∧
        CountsReady headroom laterAllocation laterState finalMemory ∧
        CountsAbove (fun fvarId => floor fvarId - heapFields) laterState ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop,
          (∀ block, reserved block → targetMemory.validBlock block) →
          allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsPreserveTarget premise →
            premise allocation sourceState targetMemory →
            premise laterAllocation laterState finalMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
              executionContinuation targetLocals targetTemps finalMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.dec objectId 1 true false none next)
                sourceResult clightTail) := by
  have decMember :
      (ids.dec,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decMember
  have decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefMember
  have getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.getRcMember
  have decRefColdMember :
      (ids.decRefCold,
          .function (CtorReleaseHeaderClight.decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefColdMember
  have isScalarMember :
      (ids.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef ids)) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.isScalarMember
  have secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter :=
    DecRef.freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq
  have getRcDistinct : ids.getRc ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.getRcIdentifier_eq release.objectParameterIdentifier_eq
  have decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.decRefColdIdentifier_eq release.objectParameterIdentifier_eq
  have decRefDistinct : ids.decRef ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.decRefIdentifier_eq release.objectParameterIdentifier_eq
  have isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter :=
    LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.isScalarIdentifier_eq release.objectParameterIdentifier_eq
  apply exists_finalDecStepWith (lowered := lowered)
    (executionContinuation := executionContinuation) decrementRefinement
    ⟨DecRef.objectPointerType_eq release, release.decIdentifier_eq, decMember,
      isScalarMember, callDistinct, isScalarDistinct⟩ _ _ namesNodup functionNames
    located counts countsAbove sourceTyped valueRead decrementStep cascade
  · intro memory block valid countRead locals temps
    obtain ⟨final, ⟨⟨_, _, execution⟩⟩, frame⟩ :=
      DecRef.exists_decHeapZeroExecution program _ objectLayout namesNodup
        getRcMember decRefMember isScalarMember secondDistinct callDistinct getRcDistinct
        decRefDistinct isScalarDistinct (fun _ => IsScalarRuntimeLayer.heap_external _)
        valid countRead
    exact ⟨final, ⟨execution.callee locals temps⟩, frame⟩
  · intro locals temps memory cascadeMemory block rc valid count notAbove nonzero frontier cold
    obtain ⟨final, ⟨⟨_, _, execution⟩⟩, frame⟩ :=
      DecRef.exists_decHeapColdExecution_of_coldRelease program _ includes
        (DecRef.objectPointerType_eq release) objectLayout namesNodup getRcMember
        decRefColdMember decRefMember isScalarMember secondDistinct callDistinct
        getRcDistinct decRefColdDistinct decRefDistinct isScalarDistinct
        (fun _ => IsScalarRuntimeLayer.heap_external _) valid count notAbove nonzero frontier cold
    exact ⟨final, ⟨execution.callee locals temps⟩, frame⟩

/--
A nonpersistent single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, at an
entry where `x` reads a tagged value or a constructor at `address` of single-threaded count 1
whose object fields the source release keeps alive (`cascade`: each field is tagged, an
uncounted object, or a single-threaded object whose count is above the number of times the
fields name it; at most `heapFields` fields are heap objects), extends a counted recursive
simulation of its continuation `next` at `headroom` and `floor` lowered by `heapFields` to a
recursive basic-block simulation of `dec x 1 true false none; next` at that entry, on the
concrete model whose runtime includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.extend base`) and the reference-count layer (`includes`). On a tagged
value the source state is unchanged and the target runs the scalar path of the Clight1
`lean_dec` (`DecRef.exists_decScalarExecution`). On the constructor the source release erases
the object and decrements its heap fields, and the target runs the heap path of `lean_dec`,
whose inner `lean_dec_ref` call is the cold release that drops the fields in order and frees
the block (`exists_finalDecStep`). The primitive decrement refines the
concrete one (`decrementRefinement`), the runtime header of the checked program carries the
Clight1 release chain `release`, `checkedProgramInput` fixes the checked program,
`objectLayout` the `lean_object` composite, `namesNodup` the distinct global names and
`functionNames` the function's emitted names.
-/
theorem checkedDecReleaseSimulation_of_keptFields
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {heapFields : Nat}
    (nextRecursive :
      CountedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        ids.projection directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom
        (fun fvarId => floor fvarId - heapFields) next)
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State}
    (located :
      LocatedEntryRelation program (IsScalarRuntimeLayer.extend base)
        ids.projection directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.dec objectId 1 true false none next) [])
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (countsAbove : CountsAbove floor sourceState)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.dec objectId 1 true false none next) sourceResult)
    (cascade :
      ∀ address, sourceState.read objectId = some (.heap address) →
        ∃ object objectFields usizeFields scalarBytes,
          sourceState.heap address = some object ∧
            object.header.references = .singleThreaded 1 ∧
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            CertiLean.Runtime.KeptFields sourceState objectFields ∧
            CertiLean.Runtime.heapCount objectFields ≤ heapFields) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (ResultRelation program (IsScalarRuntimeLayer.extend base) primitives
            ids.projection executionContinuation.callContinuation targetLocals rootAllocation)
          sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.dec objectId 1 true false none next) sourceResult []) := by
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, extension, childLocated, laterCounts, laterAbove, laterTyped, _, _, extend⟩ :=
    exists_finalDecStep (certified := certified)
      (executionContinuation := executionContinuation) (heapFields := heapFields)
      decrementRefinement checkedProgramInput release includes objectLayout namesNodup
      functionNames located counts countsAbove sourceTyped valueRead decrementStep
      (fun address equal => by
        obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, kept,
            bound⟩ :=
          cascade address (equal ▸ valueRead)
        exact ⟨object, lookup, .inr ⟨single ▸ .singleThreaded, .inl ⟨objectFields, usizeFields,
          scalarBytes, payload, kept, bound⟩⟩⟩)
  obtain ⟨child⟩ :=
    nextRecursive childLocated laterCounts laterAbove laterTyped
      (rootExtension.trans extension) nextExecution
  exact extend child

end ExistsFinalDecStep

/--
A nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`,
extends a counted recursive simulation of its continuation `next` at `headroom` and `floor`
lowered by one to a recursive simulation of `dec x 1 false false none; next` at `headroom` and
the fact `CountsAbove floor ∧ PairCell x y fieldCount` with `1 < fieldCount`: `x` reads a
constructor of count 1 with object fields `[v, .tagged n]`, `y` reads `v`, and `v` is tagged
or an object of count `fieldCount`.  `PairCell.keptFields` gives the release premise of
`decReleaseSimulation_of_keptFields` with one heap field; the other hypotheses are those of
`decReleaseSimulation_of_keptFields`.
-/
theorem decReleasePairRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fieldId : FVarId}
    {fieldCount : Nat}
    (fieldCount_gt : 1 < fieldCount)
    (nextRecursive :
      CountedLocatedRecursive program runtime primitives ids.projection
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom
        (fun fvarId => floor fvarId - 1) next) :
    FactLocatedRecursive program runtime primitives ids.projection
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult headroom
      (fun source => CountsAbove floor source ∧
        CertiLean.Runtime.PairCell objectId fieldId fieldCount source)
      (.dec objectId 1 false false none next) :=
  fun located counts holds sourceTyped rootExtension sourceExecution =>
    decReleaseSimulation_of_keptFields (certified := certified) (heapFields := 1)
      decrementRefinement checkedProgramInput release includes objectLayout
      namesNodup functionNames nextRecursive located counts holds.1
      sourceTyped rootExtension sourceExecution
      (holds.2.keptFields fieldCount_gt)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
