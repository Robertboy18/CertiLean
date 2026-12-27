/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseFields

/-!
# The cold path of a decrement

A free preserves the other blocks and their count invariants. The Clight calls to
`lean_dec_ref` and `lean_dec` reach the cold release under the stated memory conditions.
The release proof uses these calls to handle the final decrement.
-/

@[expose] public section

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

end CertiLean.CompCert.V318.Concrete.Runtime
