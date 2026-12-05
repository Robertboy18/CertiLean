/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Main.Init

/-!
# The successful initializer terminal in the concrete model

The terminal `return lean_io_result_mk_ok(lean_box(0));` of an LP64 module
initializer in the concrete model with CompCert's `function_entry1`, and the
execution `Clight1.MkOkExecution.BodyExecution` of the source-stage
`lean_io_result_mk_ok(value)` of the runtime header it calls:

* `InitializationAllocationResources.localAllocationInvariant`: the
  initializer's two locals satisfy the local-allocation invariant in the
  memory after their allocation;
* `lp64_mkOkTemporary_ne`: at the identifiers that
  `RuntimeHeaderClight.identifiers` builds for the LP64 context, the
  parameter `value` and the local `result` differ from the generated
  temporary of the `lean_alloc_ctor` call;
* `lp64_mkOkEntry_nonempty`: the entry of that body runs from every memory
  on every argument;
* `lp64_objectPointerCast_of_canonical`: the cast of a canonical value of
  the LP64 object pointer type to itself returns the value;
* `MkOkCalls`: the runtime includes the constructor rules and the calls
  `lean_alloc_ctor` and `lean_ctor_set` of that body resolve to the external
  declarations of the header;
* `lp64_mkOkBodyExecution_nonempty`: under `MkOkCalls`, the body runs from
  every memory on every canonical argument, returns a pointer to a block
  that was not valid in that memory, and preserves every block of that
  memory; in the final memory the block is valid, carries the header of a
  single-threaded constructor with reference count 1, tag 0 and one object
  field, and holds the argument in that field. The release of the locals is derived from the local-allocation
  invariant after the two stores: the store into `result` writes a block
  that is valid after the entry, so the memory after the entry is not
  preserved, but the memory before the entry is;
* `lp64_finalReturnExecution_nonempty`: under `MkOkCalls`, the terminal runs
  from every memory in which the initializer's locals satisfy the
  local-allocation invariant (`FinalReturnExecutionResources`): it
  returns a pointer to a block that was not valid in that memory, the
  memory before the release of the locals preserves every block of it, and
  after the release the block is that constructor cell, holding
  `lean_box(0)`.

`Memory.LocalAllocationInvariant.ne_of_mem_blocksOfLocals` gives the
distinctness of a block not valid in the invariant's memory from every
block `blocks_of_env` frees; `ConstructorAllocationMemory.constructorHeaderRelation`
(SC/Main/Init.lean) gives the header of the fresh cell.

`Config.lp64_initializerBody` (SC/Main/Init.lean) takes these resources as
the `terminal` field of the initializer's remainder.
-/
namespace LeanCodegen.CompCert.V318.Concrete.Memory

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

/--
Under the local-allocation invariant of `locals` in `memory`, a block that
is not valid in `memory` differs from the block of every range of
`blocksOfLocals composites locals`.
-/
theorem LocalAllocationInvariant.ne_of_mem_blocksOfLocals
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory : State}
    (invariant : LocalAllocationInvariant composites locals memory)
    {block : Block}
    (fresh : ¬ memory.validBlock block) :
    ∀ range ∈ blocksOfLocals composites locals, block ≠ range.1 := by
  intro range member same
  simp only [blocksOfLocals] at member
  obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
  have lookup : locals entry.1 = some entry.2 :=
    (locals.elementsLookup entry.1 entry.2).mp entryMember
  apply fresh
  rw [same]
  exact invariant.blockValid lookup

end LeanCodegen.CompCert.V318.Concrete.Memory

namespace LeanCodegen.EmitC.InitializationSimulation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

/--
In the concrete model of `program` over `runtime`, the locals that the
allocation of a module initializer's parameter and automatic binds satisfy
the local-allocation invariant in the memory after that allocation.
-/
theorem InitializationAllocationResources.localAllocationInvariant
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved boundary context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {initialMemory : Memory.State}
    (allocation :
      InitializationAllocationResources data (clightModel program runtime)
        (allocator program runtime) initialMemory) :
    Memory.LocalAllocationInvariant program.composites allocation.locals
      allocation.allocatedMemory := by
  apply Memory.LocalAllocationInvariant.ofAllocateVariables program runtime
    allocation.allocation
  exact {
    blockValid := by
      intro identifier block type lookup
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
    rangeFreeable := by
      intro identifier block type lookup
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
    scalarWritable := by
      intro identifier block type chunk lookup accessEquation
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
    arrayElementWritable := by
      intro identifier block elementType length attributes chunk index
        lookup accessEquation inside indexFit
      simp [ClightSemantics.emptyLocalEnvironment] at lookup }

end LeanCodegen.EmitC.InitializationSimulation

namespace LeanCodegen.EmitC.InitializationTerminalExecution

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws

/--
At the identifiers that `RuntimeHeaderClight.identifiers` builds for the LP64
context, the parameter `value` and the local `result` of
`lean_io_result_mk_ok` differ from the temporary that receives the result of
its `lean_alloc_ctor` call, the fresh identifier 0.
-/
theorem lp64_mkOkTemporary_ne
    {ids : InitializationHeaderClight.Identifiers}
    (resolved :
      RuntimeHeaderClight.identifiers LP64ClightContext.context = .ok ids) :
    ids.mkOkParameter ≠ ids.mkOkAllocTemporary ∧
      ids.mkOkResult ≠ ids.mkOkAllocTemporary := by
  have built :
      RuntimeHeaderClight.identifiers LP64ClightContext.context =
        .ok {
          box := LP64ClightContext.sourceIdentifier "lean_box"
          boxParameter := LP64ClightContext.sourceIdentifier "n"
          mkOk := LP64ClightContext.sourceIdentifier "lean_io_result_mk_ok"
          mkOkParameter := LP64ClightContext.sourceIdentifier "value"
          mkOkResult := LP64ClightContext.sourceIdentifier "result"
          mkOkAllocTemporary := LP64ClightContext.freshIdentifier 0
          allocCtor := LP64ClightContext.sourceIdentifier "lean_alloc_ctor"
          ctorSet := LP64ClightContext.sourceIdentifier "lean_ctor_set" } :=
    rfl
  rw [built] at resolved
  injection resolved with ids_eq
  subst ids_eq
  exact ⟨LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _,
    LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _⟩

/--
In the concrete model with CompCert's `function_entry1`, the entry of the
source-stage `lean_io_result_mk_ok` at LP64 identifiers runs from every
memory on every argument.
-/
theorem lp64_mkOkEntry_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate
        LP64ClightContext.context ids)
    (argument : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1.InitializationHeader.mkOkFunction LP64ClightContext.context
          ids)
        [argument] initialMemory locals temps bodyMemory := by
  have declarations :
      (Clight1.InitializationHeader.mkOkFunction LP64ClightContext.context
            ids).parameters ++
          (Clight1.InitializationHeader.mkOkFunction
            LP64ClightContext.context ids).variables =
        [(ids.mkOkParameter,
            InitializationHeaderClight.objectPointerType
              LP64ClightContext.context),
          (ids.mkOkResult,
            InitializationHeaderClight.objectPointerType
              LP64ClightContext.context)] :=
    rfl
  have parameters :
      (Clight1.InitializationHeader.mkOkFunction LP64ClightContext.context
          ids).parameters =
        [(ids.mkOkParameter,
            InitializationHeaderClight.objectPointerType
              LP64ClightContext.context)] :=
    rfl
  have different := lp64_mkOkParameter_ne_result certificate
  refine Laws.functionEntry_nonempty program runtime _ [argument]
    initialMemory ?_ ?_ (by rw [parameters]; rfl)
  · rw [declarations]
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true]
    exact ⟨different, not_false⟩
  · rw [parameters]
    intro parameter member
    rw [List.mem_singleton] at member
    subst member
    exact .pointer _ _

/--
In the concrete model, the cast of a value that is canonical for the LP64
object pointer type (a pointer or a 64-bit integer) from that type to itself
returns the value, in every memory.
-/
theorem lp64_objectPointerCast_of_canonical
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {value : Value}
    (canonical :
      Scalar.CanonicalFor
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) value)
    (memory : Memory.State) :
    (clightModel program runtime).cast value
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context)
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) memory =
      some value := by
  cases value with
  | long word => exact lp64_objectPointerCast_long program runtime word memory
  | pointer block offset =>
      exact lp64_objectPointerCast_pointer program runtime block offset memory
  | undefined => exact canonical.elim
  | int bits => exact canonical.elim
  | float bits => exact canonical.elim
  | single bits => exact canonical.elim

/--
The callees of the source-stage `lean_io_result_mk_ok` at the LP64
identifiers `ids` in the concrete model of `program` over `runtime`: the
runtime includes the constructor rules over `projectionIds`, and in every
local environment that does not bind them, every temporary environment and
every memory, the calls of `lean_alloc_ctor` and `lean_ctor_set` resolve to
the external declarations `allocCtorFundef` and `ctorSetFundef` of the
header.
-/
structure MkOkCalls
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : InitializationHeaderClight.Identifiers) : Type where
  /-- The identifiers of the constructor rules. -/
  projectionIds : ProjectionHeaderClight.Identifiers
  /-- The constructor rules are external calls of `runtime`. -/
  includes :
    Runtime.ConstructorRuntimeLayer.Includes runtime program
      projectionIds
  /-- The call of `lean_alloc_ctor` resolves to the header's declaration. -/
  allocationTarget :
    ∀ (locals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
      locals ids.allocCtor = none →
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        ResolvedHeaderFundefTarget (clightModel program runtime) locals temps
          memory ids.allocCtor
          (InitializationHeaderClight.allocCtorFundef
            LP64ClightContext.context)
          [InitializationHeaderClight.uint32Type,
            InitializationHeaderClight.uint32Type,
            InitializationHeaderClight.uint32Type]
          (InitializationHeaderClight.objectPointerType
            LP64ClightContext.context)
          Clight.defaultCallingConvention
  /-- The call of `lean_ctor_set` resolves to the header's declaration. -/
  setterTarget :
    ∀ (locals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
      locals ids.ctorSet = none →
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        ResolvedHeaderFundefTarget (clightModel program runtime) locals temps
          memory ids.ctorSet
          (InitializationHeaderClight.ctorSetFundef LP64ClightContext.context)
          [InitializationHeaderClight.objectPointerType
              LP64ClightContext.context,
            InitializationHeaderClight.uint32Type,
            InitializationHeaderClight.objectPointerType
              LP64ClightContext.context]
          .void Clight.defaultCallingConvention

/--
In the concrete model of `program` over `runtime` with CompCert's
`function_entry1`, at the identifiers `ids` that
`RuntimeHeaderClight.identifiers` builds for the LP64 context and under
`MkOkCalls`, the source-stage `lean_io_result_mk_ok(argument)` runs from
every memory `initialMemory` on every argument canonical for the object
pointer type: it returns a pointer to offset 0 of a block that is not valid
in `initialMemory`, and its final memory `finalMemory` preserves every block
of `initialMemory`. In `finalMemory` that block is valid, carries the header
of a single-threaded constructor with reference count 1, tag 0 and one
object field (`ConstructorHeaderRelation`), and an 8-byte load of its object
field at byte offset 8 returns `argument`.
-/
theorem lp64_mkOkBodyExecution_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InitializationHeaderClight.Identifiers}
    (resolved :
      RuntimeHeaderClight.identifiers LP64ClightContext.context = .ok ids)
    (calls : MkOkCalls program runtime ids)
    {argument : Value}
    (canonical :
      Scalar.CanonicalFor
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) argument)
    (initialMemory : Memory.State) :
    ∃ block finalMemory,
      Nonempty
        (Clight1.MkOkExecution.BodyExecution LP64ClightContext.context
          (clightModel program runtime) (Clight1FunctionEntry program runtime)
          ids argument (.pointer block Offset.zero) initialMemory
          finalMemory) ∧
        ¬ initialMemory.validBlock block ∧
        initialMemory.PreservesExistingBlocks finalMemory ∧
        finalMemory.validBlock block ∧
        Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩
          1 0 0 finalMemory block ∧
        finalMemory.load .int64 block 8 = some argument := by
  have certificate :=
    Clight1.RuntimeHeader.initializationIdentifierCertificate_of_identifiers
      LP64ClightContext.context ids resolved
  obtain ⟨parameter_ne, result_ne⟩ := lp64_mkOkTemporary_ne resolved
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    lp64_mkOkEntry_nonempty program runtime certificate argument initialMemory
  obtain ⟨-, ⟨resultBlock, resultLookup⟩, allocAbsent, setAbsent⟩ :=
    lp64_mkOkEntry_locals certificate entry
  have invariant :=
    Memory.functionEntry_localAllocationInvariant program runtime entry
  have entryPreservation :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨allocatedMemory, allocation⟩ :=
    Runtime.ConstructorAllocationMemory.exists_transition
      bodyMemory 0 1 0 0
  obtain ⟨savedMemory, save, resultBlock_ne, writable, savedInvariant⟩ :=
    lp64_mkOkSave program runtime invariant allocation resultLookup
      (.pointer bodyMemory.nextBlock Offset.zero)
  obtain ⟨storedMemory, setterAssignment⟩ :=
    exists_mkOkSetterAssignment program.composites calls.projectionIds
      argument writable
  obtain ⟨argumentRead⟩ := lp64_mkOkArgumentRead_nonempty canonical entry
  have argumentBlock_ne : resultBlock ≠ argumentRead.block := by
    intro same
    exact lp64_mkOkParameter_ne_result certificate
      (Memory.functionEntry_localBlocksInjective program runtime entry
        argumentRead.lookup resultLookup same.symm)
  obtain ⟨storedArgumentRead⟩ :=
    localReadOfAllocationAndOtherAssign argumentRead invariant allocation
      argumentBlock_ne save
  let objectRead :=
    lp64_objectLocalReadOfAssign program runtime resultLookup
      (value := .pointer bodyMemory.nextBlock Offset.zero) trivial save
  have returnRead :=
    localReadOfOtherAssign objectRead resultBlock_ne.symm setterAssignment
  have storedInvariant := savedInvariant.assign setterAssignment
  obtain ⟨finalMemory, freed⟩ :=
    storedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh : ¬ initialMemory.validBlock bodyMemory.nextBlock := fun valid =>
    bodyMemory.validBlock_ne_nextBlock _ (entryPreservation.validBlock valid)
      rfl
  have resultFresh : ¬ initialMemory.validBlock resultBlock := fun valid =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals program runtime entry
      valid resultLookup rfl
  have preservation : initialMemory.PreservesExistingBlocks finalMemory :=
    (((entryPreservation.trans allocation.preservesExistingBlocks).assignLocation
        resultFresh save).assignLocation fresh setterAssignment).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freed
  have cellStored :
      Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩
        1 0 0 storedMemory bodyMemory.nextBlock :=
    (allocation.constructorHeaderRelation.assignOther resultBlock_ne
      save).objectFieldAssignment (by decide) setterAssignment
  have fieldStore :
      savedMemory.store .int64 bodyMemory.nextBlock 8 argument =
        some storedMemory :=
    Runtime.objectFieldAssignment_store (index := 0) (by decide)
      setterAssignment
  have cellAgreement : storedMemory.AgreesAt finalMemory bodyMemory.nextBlock :=
    Memory.State.freeList_agreesAt_of_blocks_ne
      (invariant.ne_of_mem_blocksOfLocals fun valid =>
        bodyMemory.validBlock_ne_nextBlock _ valid rfl)
      freed
  have cellValid : finalMemory.validBlock bodyMemory.nextBlock := by
    have allocated := allocation.validBlock
    unfold Memory.State.validBlock at allocated ⊢
    rw [Memory.State.nextBlock_freeList freed,
      Memory.State.nextBlock_store fieldStore,
      Memory.nextBlock_assignLocation save]
    exact allocated
  have fieldRead :
      finalMemory.load .int64 bodyMemory.nextBlock 8 = some argument := by
    rw [← cellAgreement.load .int64 8, Memory.State.load_store_same fieldStore,
      Memory.decode_encode_of_canonical
        (type :=
          InitializationHeaderClight.objectPointerType
            LP64ClightContext.context)
        (chunk := .int64) (by rfl) canonical]
  let allocationTarget :=
    calls.allocationTarget locals allocAbsent temps bodyMemory
  let setterTarget :=
    calls.setterTarget locals setAbsent
      (temps.set ids.mkOkAllocTemporary
        (.pointer bodyMemory.nextBlock Offset.zero))
      savedMemory
  obtain ⟨zeroCast, oneCast⟩ := lp64_mkOkIntegerCasts program runtime bodyMemory
  refine ⟨bodyMemory.nextBlock, finalMemory, ⟨{
    parameter_ne
    result_ne
    bodyMemory
    locals
    temps
    entry
    allocationTarget := allocationTarget.target
    allocationFunction_eq := allocationTarget.calledFunction_eq
    allocationZeroCast := zeroCast
    allocationOneCast := oneCast
    allocatedValue := .pointer bodyMemory.nextBlock Offset.zero
    allocatedMemory
    allocationTraces := [runtime.emptyTrace, runtime.emptyTrace]
    executeAllocation := fun continuation => by
      rw [allocationTarget.calledFunction_eq]
      exact lp64_mkOkAllocation_steps program runtime calls.includes
        (Clight1FunctionEntry program runtime) allocation _ _ locals temps
        continuation
    resultBlock
    resultLookup
    savedValue := .pointer bodyMemory.nextBlock Offset.zero
    saveCast :=
      lp64_objectPointerCast_pointer program runtime _ _ allocatedMemory
    savedMemory
    save
    setterTarget := setterTarget.target
    setterFunction_eq := setterTarget.calledFunction_eq
    objectValue := .pointer bodyMemory.nextBlock Offset.zero
    objectRead
    objectArgument := .pointer bodyMemory.nextBlock Offset.zero
    objectCast := lp64_objectPointerCast_pointer program runtime _ _ savedMemory
    setterIndexCast := (lp64_mkOkIntegerCasts program runtime savedMemory).1
    storedArgument := argument
    argumentRead := storedArgumentRead
    valueArgument := argument
    argumentCast :=
      lp64_objectPointerCast_of_canonical program runtime canonical savedMemory
    storedMemory
    setterTraces := [runtime.emptyTrace, runtime.emptyTrace]
    executeSetter := fun continuation => by
      rw [setterTarget.calledFunction_eq]
      exact lp64_mkOkSetter_steps program runtime calls.includes
        (Clight1FunctionEntry program runtime) setterAssignment _ locals _
        continuation
    returnedObject := .pointer bodyMemory.nextBlock Offset.zero
    returnRead
    returnCast :=
      lp64_objectPointerCast_pointer program runtime _ _ storedMemory
    freeLocals := freed }⟩, fresh, preservation, cellValid,
      cellStored.ofAgreesAt cellAgreement, fieldRead⟩

/--
In the concrete model of `program` over `runtime` with CompCert's
`function_entry1`, at the identifiers that `RuntimeHeaderClight.identifiers`
builds for the LP64 context and under `MkOkCalls`, the successful terminal
`return lean_io_result_mk_ok(lean_box(0));` of an LP64 module initializer
runs from every memory `initialMemory` in which the initializer's locals
satisfy the local-allocation invariant: `lean_box(0)` returns the word `1`,
`lean_io_result_mk_ok` returns a pointer to offset 0 of a block that is not
valid in `initialMemory`, the cast to the initializer's return type returns
that pointer, and the locals are released. The memory `secondMemory` after
the two calls preserves every block of `initialMemory`. In the memory
`finalMemory` after the release, the returned block is valid, carries the
header of a single-threaded constructor with reference count 1, tag 0 and
one object field (`ConstructorHeaderRelation`), and an 8-byte load of its
object field at byte offset 8 returns `lean_box(0)`, the word 1.
-/
theorem lp64_finalReturnExecution_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved boundary LP64ClightContext.context header main}
    {occurrence : InitializationSimulation.SelectedOccurrence executable}
    {data : InitializationSimulation.LoweringData occurrence}
    {shape : InitializationSimulation.PhaseBodyShape occurrence}
    (okZero : InitializationSimulation.OkZeroFinalReturnLoweringData data shape)
    {ids : InitializationHeaderClight.Identifiers}
    (identifiers_eq :
      RuntimeHeaderClight.identifiers LP64ClightContext.context = .ok ids)
    (calls : MkOkCalls program runtime ids)
    {allocationInitialMemory : Memory.State}
    (allocation :
      InitializationSimulation.InitializationAllocationResources data
        (clightModel program runtime) (allocator program runtime)
        allocationInitialMemory)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    {initialMemory : Memory.State}
    (invariant :
      Memory.LocalAllocationInvariant program.composites allocation.locals
        initialMemory) :
    ∃ boxMemory secondMemory finalMemory,
      ∃ resources :
        FinalReturnExecutionResources okZero ids
          (clightModel program runtime)
          (ClightSemantics.functionEntry1 (clightModel program runtime)
            (allocator program runtime))
          (allocator program runtime) allocation temps initialMemory
          boxMemory secondMemory finalMemory,
        (∃ block, resources.returnedValue = .pointer block Offset.zero ∧
          ¬ initialMemory.validBlock block ∧
          finalMemory.validBlock block ∧
          Runtime.ConstructorHeaderRelation
            ⟨.singleThreaded 1, 0, 1⟩ 1 0 0 finalMemory block ∧
          finalMemory.load .int64 block 8 = some (.long Word64.one)) ∧
        initialMemory.PreservesExistingBlocks secondMemory := by
  obtain ⟨boxMemory, box, boxValue_eq, boxPreservation⟩ :=
    lp64_finalReturnBoxCall_nonempty program runtime ids initialMemory
  have canonical :
      Scalar.CanonicalFor
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) box.resultValue := by
    rw [boxValue_eq]
    trivial
  obtain ⟨block, secondMemory, ⟨mkOk⟩, fresh, mkOkPreservation, cellValid,
      cell, fieldRead⟩ :=
    lp64_mkOkBodyExecution_nonempty program runtime identifiers_eq calls
      canonical boxMemory
  have secondPreservation := boxPreservation.trans mkOkPreservation
  obtain ⟨finalMemory, freed⟩ :=
    (invariant.ofPreservesExistingBlocks secondPreservation).freeLocalsExists
      (Memory.allocateVariables_blocksInjective program runtime
        allocation.allocation)
  have initialFresh : ¬ initialMemory.validBlock block := fun valid =>
    fresh (boxPreservation.validBlock valid)
  have agreement : secondMemory.AgreesAt finalMemory block :=
    Memory.State.freeList_agreesAt_of_blocks_ne
      (invariant.ne_of_mem_blocksOfLocals initialFresh) freed
  have finalValid : finalMemory.validBlock block := by
    unfold Memory.State.validBlock at cellValid ⊢
    rw [Memory.State.nextBlock_freeList freed]
    exact cellValid
  have finalField :
      finalMemory.load .int64 block 8 = some (.long Word64.one) := by
    rw [← agreement.load .int64 8, fieldRead, boxValue_eq]
  refine ⟨boxMemory, secondMemory, finalMemory, {
    box
    mkOkResultValue := .pointer block Offset.zero
    mkOk
    returnedValue := .pointer block Offset.zero
    returnCast := by
      rw [data.returnType_eq]
      exact lp64_objectPointerCast_pointer program runtime block Offset.zero
        secondMemory
    freeLocals := freed }, ⟨block, rfl, initialFresh, finalValid,
      cell.ofAgreesAt agreement, finalField⟩, secondPreservation⟩

end LeanCodegen.EmitC.InitializationTerminalExecution
