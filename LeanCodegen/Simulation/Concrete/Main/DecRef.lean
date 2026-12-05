/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Main.Init
import LeanCodegen.Simulation.Concrete.Layers.RefCount
import LeanCodegen.Runtime.Concrete.CtorData

/-!
# `lean_dec_ref` as an external runtime call of the module initializer

The exact runtime header of generated `main`
(`GeneratedMain.InlineRuntimeHeaderClight.build`) declares `lean_dec_ref` as
the external function `void lean_dec_ref(lean_object *)`, and the module
initializer calls it on the result of every imported initializer. This module
gives that call the specification of its `lean.h` body and executes the
decrement of one imported initializer group:

* `DecRefRuntimeLayer.Release` (`Layers/RefCount.lean`, where the
  reference-count rule `RefCountRuntimeLayer.Call.heapDec` uses it too): the
  memory effect of `lean_dec_ref(o)` (`lean.h:721-727` of Lean 4.35): above a
  count of 1 it stores the count minus 1; at a nonzero count of at most 1 it
  has the effect of `lean_dec_ref_cold(o)`, `RefCountRuntimeLayer.ColdRelease`;
  at count 0 it does nothing;
* `DecRefRuntimeLayer.Includes`: the `lean_dec_ref` external call of a
  runtime interface has every effect `Release` allows (the reference-count
  rule `RefCountRuntimeLayer.Call.heapDec` gives it);
* `DecRefRuntimeLayer.exists_release_ofImportedInitializer`: `lean_dec_ref`
  on the cell an imported initializer returns has an effect: the cell has
  count 1, so the deletion loop frees it;
* `Representation.Result.ok_of_constructorCell`: a valid block with the
  header of a constructor of tag 0 whose object field holds a canonical
  object pointer `payload` represents `IO.Result.ok payload`;
* `InlineRuntimeHeaderClight.decRefMember_of_build` and
  `ImportedDecrementLoweringData.targetInAdapter`: the header
  declaration of `lean_dec_ref` and the callee of the decrement in the
  adapted program;
* `Config.decRef_externalCall` and `Config.importedDecrement`: the decrement
  `lean_dec_ref(res);` of one imported initializer group in a configured
  runtime over the layer;
* `Config.importedGroup`: one complete imported initializer group, the
  assignment, the guard on its success branch and the decrement, followed by
  the remaining groups;
* `DecRefRuntimeLayer.exists_importedInitializerStep` and
  `Config.importedInitialization_nonempty`: the memory effect of one group,
  and the execution of every imported initializer group from a memory in
  which `builtin` holds 1 and the `res` cell is writable;
  `Config.lp64_importedInitialization_nonempty`: the imported initializer
  groups of a module initializer from the memory after its flag write, in
  the concrete LP64 model.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.Runtime

/--
The external function CompCert emits for the header declaration
`void lean_dec_ref(lean_object * o);`.
-/
def external (context : ToClight.Context) : Clight.ExternalFunction :=
  RefCountRuntimeLayer.unaryExternal context "lean_dec_ref"

/--
The `lean_dec_ref` external call of `runtime` has every effect `Release` allows. The
reference-count layer of the dispatcher has it (`RefCountRuntimeLayer.Call.heapDec`).
-/
structure Includes (runtime : Runtime.Interface) (context : ToClight.Context) : Prop where
  call :
    ∀ {memory finalMemory : Memory.State} {block : Block},
      Release memory block finalMemory →
        runtime.externalCall (external context) [.pointer block Offset.zero] memory
          runtime.emptyTrace .undefined finalMemory

/--
The unsigned 8-bit field at bit 24 (`m_tag`) of a block whose header word is
`packedConstructorHeader tag objectFields blockBytes` reads `tag`.
-/
theorem tagRead_of_headerLoad
    {memory : Memory.State}
    {block : Block}
    {tag objectFields : Nat}
    {blockBytes : Int}
    (loaded :
      memory.load .int32 block 4 =
        some (.int (packedConstructorHeader tag objectFields blockBytes)))
    (tagFits : tag < 256) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat tag)) := by
  unfold Memory.dereference
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.signedIntType]
  have rangeValid :
      Memory.bitfieldRangeValid .i32 24 8 = true := by
    decide
  have valueSignedness :
      Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by
    decide
  have packedOffset :
      Int.ofNat (Offset.ofInt 4).toNat = 4 := by
    apply Offset.intOfNat_toNat_ofInt <;> decide
  simp [rangeValid, valueSignedness, Memory.bitfieldCarrierChunk,
    Layout.packedHeaderOffset]
  change
    (match
        memory.load .int32 block
          (Int.ofNat (Offset.ofInt 4).toNat) with
      | some (Value.int carrier) =>
          some
            (Value.int
              (Memory.extractBitfield .i32 .unsigned 24 8 carrier))
      | _ => none) =
      some (Value.int (UInt32.ofNat tag))
  rw [packedOffset, loaded]
  simp [extractBitfield_packedConstructorHeader tag objectFields _ tagFits]

/--
`lean_dec_ref` on the cell an imported module initializer returns (the
`importedInitializer` rule of `GeneratedMain.Call`: `lean_alloc_ctor(0, 1, 0)`
with object field 0 set to `lean_box(0)`), after the store of a value into a
block `resultBlock` that is valid before the call, has an effect: the cell
has count 1, so `lean_dec_ref_cold` runs, and the deletion loop frees the
cell, whose one object field holds the scalar word 1: the memory after the
call is that of freeing the cell from byte `-8` (its `malloc` size word) to its end at
`constructorBlockBytes 1 0 0`.
-/
theorem exists_release_ofImportedInitializer
    {memory allocatedMemory callMemory finalMemory : Memory.State}
    {resultBlock : Block}
    {resultValue : Value}
    (resultValid : memory.validBlock resultBlock)
    (resultAllocation :
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0)
    (payload :
      allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
        some callMemory)
    (resultStore :
      callMemory.store .int64 resultBlock 0 resultValue = some finalMemory) :
    ∃ releasedMemory,
      Release finalMemory memory.nextBlock releasedMemory ∧
        finalMemory.free memory.nextBlock (-8) (constructorBlockBytes 1 0 0) =
          some releasedMemory := by
  have agreement : callMemory.AgreesAt finalMemory memory.nextBlock :=
    Memory.State.store_agreesAt_of_ne
      (Memory.State.validBlock_ne_nextBlock memory _ resultValid).symm
      resultStore
  have preserved :
      ∀ offset : Int, offset + 4 ≤ 8 →
        callMemory.load .int32 memory.nextBlock offset =
          allocatedMemory.load .int32 memory.nextBlock offset := by
    intro offset before
    apply Memory.State.load_store_other_same_block payload
    right
    simp [Memory.chunkSize]
    omega
  have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
  have callHeader :
      ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0 callMemory
        memory.nextBlock := {
    rcRead := ⟨1, by
        rw [one_eq, preserved 0 (by decide)]
        exact resultAllocation.referenceCountRead,
      (⟨by decide, by decide⟩ :
        LeanCodegen.Runtime.RefCount.Encodes (.singleThreaded 1) 1)⟩
    headerWordRead :=
      (preserved 4 (by decide)).trans resultAllocation.headerRead
    storage :=
      .heap
        ((Memory.State.rangePermission_store payload _ _ _ _ _).trans
          resultAllocation.rangePermission_nextBlock)
        ((Memory.State.load_store_other_same_block payload
          (by right; simp [Memory.chunkSize])).trans resultAllocation.sizeWordRead)
  }
  have header := callHeader.ofAgreesAt agreement
  have count : DecRef.CountAt finalMemory memory.nextBlock Offset.zero 1 := by
    have zero_eq : Int.ofNat Offset.zero.toNat = 0 := by decide
    unfold DecRef.CountAt
    rw [zero_eq, ← agreement.load .int32 0, preserved 0 (by decide), one_eq]
    exact resultAllocation.referenceCountRead
  have fieldRead :
      finalMemory.load .int64 memory.nextBlock 8 = some (.long 1) := by
    rw [← agreement.load .int64 8, Memory.State.load_store_same payload,
      Memory.decode_encode_of_canonical
        (type := ProjectionHeaderClight.uint64Type)
        (chunk := .int64)
        (value := .long 1)
        (by rfl) trivial]
  obtain ⟨releasedMemory, freed, freeEquation⟩ :=
    header.storage.mallocFree_exists nofun (by decide)
  have drops :
      RefCountRuntimeLayer.FieldDrops memory.nextBlock 0 1 finalMemory []
        finalMemory [] :=
    RefCountRuntimeLayer.FieldDrops.of_tagged (fun index below => by
      have zero : index = 0 := by omega
      subst zero
      exact ⟨1, fieldRead, by decide⟩)
  refine
    ⟨releasedMemory,
      .cold count (by decide) (by decide)
        (.released count (by decide)
          (.next
            (.intro (tag := 0) (objectFields := 1)
              (tagRead_of_headerLoad header.headerWordRead (by decide))
              (by decide) (header.otherRead (by decide)) (by decide)
              drops freed)
            .done)),
      freeEquation⟩

/--
One imported module initializer call and its `lean_dec_ref`, from a memory in
which the block `resultBlock` is valid and writable as an `int64` cell at
offset 0: the `importedInitializer` rule allocates the `IO.Result.ok ()` cell
(`lean_alloc_ctor(0, 1, 0)`) and stores `lean_box(0)` into its object field,
`res = …` stores the cell pointer into `resultBlock`, and `lean_dec_ref`
frees the cell. Afterwards the allocation frontier has not moved back, every
other block valid before the call is unchanged, the `resultBlock` cell is
still writable, and every range-permission query on `resultBlock` has its
answer in `memory`.
-/
theorem exists_importedInitializerStep
    {memory : Memory.State}
    {resultBlock : Block}
    (resultValid : memory.validBlock resultBlock)
    (resultWritable :
      memory.validAccess .int64 resultBlock 0 .writable = true) :
    ∃ allocatedMemory callMemory resultMemory releasedMemory,
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0 ∧
      allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
        some callMemory ∧
      callMemory.store .int64 resultBlock 0
          (.pointer memory.nextBlock Offset.zero) =
        some resultMemory ∧
      Release resultMemory memory.nextBlock releasedMemory ∧
      memory.nextBlock.toNat ≤ releasedMemory.nextBlock.toNat ∧
      (∀ block, memory.validBlock block → block ≠ resultBlock →
        memory.AgreesAt releasedMemory block) ∧
      releasedMemory.validAccess .int64 resultBlock 0 .writable = true ∧
      (∀ kind low high requested,
        releasedMemory.rangePermission kind resultBlock low high requested =
          memory.rangePermission kind resultBlock low high requested) := by
  obtain ⟨allocatedMemory, callMemory, resultAllocation, payload⟩ :=
    GeneratedMain.Configuration.exists_importedInitializerMemory memory
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  have preserved : memory.PreservesExistingBlocks callMemory :=
    resultAllocation.preservesExistingBlocks.store fresh payload
  obtain ⟨resultMemory, resultStore⟩ :=
    callMemory.store_exists_of_validAccess .int64 resultBlock 0
      (.pointer memory.nextBlock Offset.zero)
      (by
        rw [← (preserved.agrees resultBlock resultValid).validAccess]
        exact resultWritable)
  obtain ⟨releasedMemory, release, freed⟩ :=
    exists_release_ofImportedInitializer resultValid resultAllocation payload
      resultStore
  have resultFreed : resultMemory.AgreesAt releasedMemory resultBlock :=
    Memory.State.free_agreesAt_of_ne
      (Memory.State.validBlock_ne_nextBlock memory _ resultValid) freed
  refine
    ⟨allocatedMemory, callMemory, resultMemory, releasedMemory,
      resultAllocation, payload, resultStore, release, ?_, ?_, ?_, ?_⟩
  · rw [Memory.State.nextBlock_free freed,
      Memory.State.nextBlock_store resultStore]
    exact preserved.frontierMonotone
  · intro block valid different
    exact
      ((preserved.agrees block valid).trans
          (Memory.State.store_agreesAt_of_ne different resultStore)).trans
        (Memory.State.free_agreesAt_of_ne
          (Memory.State.validBlock_ne_nextBlock memory _ valid) freed)
  · rw [← resultFreed.validAccess, Memory.State.validAccess_store resultStore,
      ← (preserved.agrees resultBlock resultValid).validAccess]
    exact resultWritable
  · intro kind low high requested
    rw [← resultFreed.rangePermission,
      Memory.State.rangePermission_store resultStore,
      ← (preserved.agrees resultBlock resultValid).rangePermission]

end LeanCodegen.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
A block that is valid in `memory`, carries the header of a constructor of
tag 0 (`ConstructorHeaderRelation`), and whose 8-byte load at byte offset 8
(object field 0) returns a value `payload` canonical for the object pointer
type represents `IO.Result.ok payload` at offset 0: it is the cell
`lean_io_result_mk_ok(payload)` returns.
-/
theorem Result.ok_of_constructorCell
    {ids : ProjectionHeaderClight.Identifiers}
    {references : LeanCodegen.Runtime.RefCount}
    {other objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    {payload : Value}
    (valid : memory.validBlock block)
    (cell :
      ConstructorHeaderRelation ⟨references, 0, other⟩
        objectFields usizeFields scalarBytes memory block)
    (field : memory.load .int64 block 8 = some payload)
    (canonical :
      Scalar.CanonicalFor (ProjectionHeaderClight.objectPointerType ids)
        payload) :
    Result ids (.pointer block Offset.zero) memory (.ok payload) := by
  refine ⟨block, Offset.zero, rfl, valid, ?_, ?_, canonical⟩
  · have tagOffset :
        Offset.add Offset.zero Runtime.Layout.packedHeaderOffset =
          Layout.packedHeaderOffset := by
      decide
    rw [tagOffset]
    exact DecRefRuntimeLayer.tagRead_of_headerLoad
      cell.headerWordRead (by decide)
  · have payloadOffset :
        Int.ofNat (Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset).toNat = 8 := by
      decide
    unfold Memory.dereference
    simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.objectPointerType, accessMode]
    rw [payloadOffset]
    exact field

end LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

namespace LeanCodegen.CompCert.V318.Concrete.Memory

/--
A later memory whose allocation frontier has not moved back, which agrees
with `memory` on every block valid in `memory` other than `block`, and whose
range-permission queries on `block` have their answers in `memory`, keeps the
local-allocation invariant of every frame whose invariant holds in `memory`.
-/
theorem LocalAllocationInvariant.ofAgreesExcept
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory later : State}
    {block : Block}
    (invariant : LocalAllocationInvariant composites locals memory)
    (frontier : memory.nextBlock.toNat ≤ later.nextBlock.toNat)
    (agrees :
      ∀ other, memory.validBlock other → other ≠ block →
        memory.AgreesAt later other)
    (permissions :
      ∀ kind low high requested,
        later.rangePermission kind block low high requested =
          memory.rangePermission kind block low high requested) :
    LocalAllocationInvariant composites locals later := by
  have access :
      ∀ chunk offset requested,
        later.validAccess chunk block offset requested =
          memory.validAccess chunk block offset requested := by
    intro chunk offset requested
    simp only [State.validAccess]
    rw [permissions]
  constructor
  · intro identifier other type lookup
    have valid := invariant.blockValid lookup
    unfold State.validBlock at valid ⊢
    omega
  · intro identifier other type lookup
    by_cases same : other = block
    · subst same
      rw [permissions]
      exact invariant.rangeFreeable lookup
    · rw [← (agrees other (invariant.blockValid lookup) same).rangePermission]
      exact invariant.rangeFreeable lookup
  · intro identifier other type chunk lookup accessEquation
    by_cases same : other = block
    · subst same
      rw [access]
      exact invariant.scalarWritable lookup accessEquation
    · rw [← (agrees other (invariant.blockValid lookup) same).validAccess]
      exact invariant.scalarWritable lookup accessEquation
  · intro identifier other elementType length attributes chunk index
      lookup accessEquation inside indexFit
    by_cases same : other = block
    · subst same
      rw [access]
      exact invariant.arrayElementWritable lookup accessEquation inside indexFit
    · rw [← (agrees other (invariant.blockValid lookup) same).validAccess]
      exact invariant.arrayElementWritable lookup accessEquation inside indexFit

end LeanCodegen.CompCert.V318.Concrete.Memory

namespace LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/--
Every successful header build declares `lean_dec_ref` as the external
function `void lean_dec_ref(lean_object *)`.
-/
theorem decRefMember_of_build
    {context : ToClight.Context}
    {imported : List String}
    {header : Program.HeaderBoundary}
    (built : build context imported = .ok header)
    {identifier : Clight.Ident}
    (identifier_eq : context.identifier "lean_dec_ref" = some identifier) :
    (identifier,
      .function
        (RuntimeHeaderClight.externalFundef context
          ⟨"lean_dec_ref", [RuntimeHeaderClight.objectPointerType context],
            .void⟩)) ∈
      header.definitions :=
  externalSpecMember_of_build built
    (List.mem_append_left _
      (mem_externalSpecs (by simp [RuntimeHeaderClight.externalSpecs])
        (by simp [isTransparentName, transparentNames])))
    identifier_eq

end LeanCodegen.EmitC.GeneratedMain.InlineRuntimeHeaderClight

namespace LeanCodegen.EmitC.InitializationSimulation

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

section

variable
  {moduleName : Name}
  {declarationNames : Array Name}
  {output : String}
  {resolved : Resolve.FunctionSection}
  {runtime : Resolve.RuntimeBoundary}
  {context : ToClight.Context}
  {header : Program.HeaderBoundary}
  {main : Clight.Ident}
  {executable :
    Program.ExecutableCertificate moduleName declarationNames
      output resolved runtime context header main}
  {occurrence : SelectedOccurrence executable}
  {data : LoweringData occurrence}
  {name : String}
  {initialLoweringState finalLoweringState : ToClight.State}
  {lowering :
    ImportedCallLoweringData context name initialLoweringState
      finalLoweringState}
  (shape : ImportedDecrementLoweringData data lowering)
  (adapter : EntryAdapter.Certificate executable)
  {imported : List String}
  (headerBuilt :
    GeneratedMain.InlineRuntimeHeaderClight.build context imported =
      .ok header)
  {model : ClightSemantics.Model}
  {allocator : ClightSemantics.LocalAllocator model}
  {allocationInitialMemory : model.Memory}
  (allocation :
    InitializationAllocationResources data model allocator
      allocationInitialMemory)
  (globalLaws :
    LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
      model adapter.program)
  (classification :
    GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
  (temps : ClightSemantics.TempEnvironment model)
  (memory : model.Memory)

/--
`lean_dec_ref`, called at the end of an imported initializer group, resolves
in the adapted program to the header's declaration.
-/
def ImportedDecrementLoweringData.targetInAdapter :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model allocation.locals
      temps memory shape.functionIdentifier
      [GeneratedMain.objectPointerType context] .void
      Clight.defaultCallingConvention :=
  have headerMember :=
    GeneratedMain.InlineRuntimeHeaderClight.decRefMember_of_build
      headerBuilt shape.functionIdentifier_eq
  have adaptedMember :=
    adapter.originalDefinition_mem
      (executable.assembled.headerDefinition_mem headerMember)
  GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
    ((globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
      adapter.definitionNamesNodup adaptedMember)
    (allocation.localAbsentOfSourceName shape.functionIdentifier_eq
      (by decide) (by decide))
    rfl
    (classification.classifyFunctionType _ _ _)

end

end LeanCodegen.EmitC.InitializationSimulation

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.InitializationSimulation
open LeanCodegen.EmitC.InitializationRemainderExecution

/--
In a configured runtime whose base has the `lean_dec_ref` rule, `lean_dec_ref` on the
object at `block` returns with every effect `Release` allows.
-/
theorem Config.decRef_externalCall
    {base : Runtime.Interface}
    {context : ToClight.Context}
    (configuration : Config base)
    (decRef : DecRefRuntimeLayer.Includes base context)
    {memory finalMemory : Memory.State}
    {block : Block}
    (release : DecRefRuntimeLayer.Release memory block finalMemory) :
    (configuration.runtime context).externalCall
      (DecRefRuntimeLayer.external context)
      [.pointer block Offset.zero] memory base.emptyTrace .undefined
      finalMemory :=
  Or.inl (decRef.call release)

/--
The decrement `lean_dec_ref(res);` of one imported initializer group, in a
configured runtime whose base has the `lean_dec_ref` rule: the callee resolves to the
header's `lean_dec_ref` and runs that rule (`decRef`). The premises: `res` holds
a pointer to the object at `block` in `memory`, and the effect `release` of
`lean_dec_ref` on it.
-/
noncomputable def Config.importedDecrement
    {base : Runtime.Interface}
    {context : ToClight.Context}
    (configuration : Config base)
    (decRef : DecRefRuntimeLayer.Includes base context)
    (program : CheckedProgram)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    {lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState}
    (shape : ImportedDecrementLoweringData data lowering)
    (adapter : EntryAdapter.Certificate executable)
    (programInput_eq : program.input = adapter.program)
    {imported : List String}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build context imported =
        .ok header)
    {allocator :
      ClightSemantics.LocalAllocator
        (clightModel program (configuration.runtime context))}
    {allocationInitialMemory : Memory.State}
    (allocation :
      InitializationAllocationResources data
        (clightModel program (configuration.runtime context)) allocator
        allocationInitialMemory)
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (configuration.runtime context)))
    {memory finalMemory : Memory.State}
    {block : Block}
    (resultLoad :
      memory.load .int64 allocation.resultBlock 0 =
        some (.pointer block Offset.zero))
    (release : DecRefRuntimeLayer.Release memory block finalMemory) :
    ImportedDecrementExecutionResources data lowering shape
      (clightModel program (configuration.runtime context))
      allocation.locals temps memory finalMemory :=
  let globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program (configuration.runtime context))
        adapter.program :=
    programInput_eq ▸
      LeanCodegen.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program (configuration.runtime context)
  {
    target :=
      shape.targetInAdapter adapter headerBuilt allocation globalLaws
        (LeanCodegen.CompCert.V318.Concrete.Laws.functionClassification
          program (configuration.runtime context))
        temps memory
    argumentValue := .pointer block Offset.zero
    calleeTraces := [base.emptyTrace, base.emptyTrace]
    evaluateArgument := .lvalue (.local allocation.resultLookup) resultLoad
    castArgument := by
      simp [clightModel, Scalar.cast, classifyCast,
        GeneratedMain.resultExpression, Clight.Expr.typeOf,
        GeneratedMain.objectPointerType, ToClight.pointerType]
    executeCallee := fun _ _ _ =>
      .cons
        (.externalFunction (configuration.decRef_externalCall decRef release))
        (.cons .returnState (.refl _))
  }

/--
One imported initializer group

```c
res = name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
```

followed by the remaining groups `tail`, in a configured runtime whose base has the
`lean_dec_ref` rule: `Config.importedAssignment` runs the call, which returns
the fresh `IO.Result.ok ()` cell; `Config.importedGuardAfterAssignment` takes
the success branch of the guard; and `Config.importedDecrement` runs
`lean_dec_ref` on the cell. The premises are those of the assignment and of
the guard, the effect `release` of `lean_dec_ref` on the cell
(`DecRefRuntimeLayer.exists_release_ofImportedInitializer` gives one), and
the remaining groups from the memory that effect leaves.
-/
noncomputable def Config.importedGroup
    {base : Runtime.Interface}
    {context : ToClight.Context}
    (configuration : Config base)
    (decRef : DecRefRuntimeLayer.Includes base context)
    (program : CheckedProgram)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {names : List String}
    {initialLoweringState middleLoweringState finalLoweringState :
      ToClight.State}
    {head :
      ImportedCallLoweringData context name initialLoweringState
        middleLoweringState}
    {tailLowering :
      ImportedCallsLoweringData context middleLoweringState names
        finalLoweringState}
    (bindings : InitializerLocalBindings data initialLoweringState)
    (assignmentShape : ImportedAssignmentLoweringData data head)
    (guardShape : ImportedGuardLoweringData data head)
    (decrementShape : ImportedDecrementLoweringData data head)
    (adapter : EntryAdapter.Certificate executable)
    (programInput_eq : program.input = adapter.program)
    {imported : List String}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build context imported =
        .ok header)
    (member : name ∈ imported)
    (initializer : name.startsWith "initialize_" = true)
    {allocator :
      ClightSemantics.LocalAllocator
        (clightModel program (configuration.runtime context))}
    {allocationInitialMemory : Memory.State}
    (allocation :
      InitializationAllocationResources data
        (clightModel program (configuration.runtime context)) allocator
        allocationInitialMemory)
    {temps finalTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (configuration.runtime context))}
    {memory allocatedMemory callMemory resultMemory releasedMemory
      finalMemory : Memory.State}
    (builtinLoad :
      memory.load .int8Unsigned allocation.builtinBlock 0 = some (.int 1))
    (resultValid : memory.validBlock allocation.resultBlock)
    (resultAllocation :
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0)
    (payload :
      allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
        some callMemory)
    (resultStore :
      callMemory.store .int64 allocation.resultBlock 0
          (.pointer memory.nextBlock Offset.zero) =
        some resultMemory)
    (release :
      DecRefRuntimeLayer.Release resultMemory memory.nextBlock
        releasedMemory)
    (tail :
      ImportedInitializationResources data
        (clightModel program (configuration.runtime context))
        allocation.locals tailLowering
        (head.preserveInitializerBindings bindings)
        ((temps.set assignmentShape.resultTemporary
            (.pointer memory.nextBlock Offset.zero)).set
          guardShape.conditionTemporary (.int Word32.zero))
        finalTemps releasedMemory finalMemory) :
    ImportedInitializationResources data
      (clightModel program (configuration.runtime context))
      allocation.locals (.cons head tailLowering) bindings temps finalTemps
      memory finalMemory :=
  .cons bindings assignmentShape
    (configuration.importedAssignment program assignmentShape adapter
      programInput_eq headerBuilt member initializer allocation temps
      builtinLoad resultAllocation payload resultStore)
    guardShape
    (configuration.importedGuardAfterAssignment program guardShape adapter
      programInput_eq headerBuilt allocation _ resultValid resultAllocation
      payload resultStore)
    decrementShape
    (configuration.importedDecrement decRef program decrementShape adapter
      programInput_eq headerBuilt allocation _
      (by
        rw [Memory.State.load_store_same resultStore,
          Memory.decode_encode_of_canonical
            (type := ProjectionHeaderClight.objectPointerType configuration.ids)
            (value := .pointer memory.nextBlock Offset.zero) rfl
            (by
              simp [ProjectionHeaderClight.objectPointerType,
                Scalar.CanonicalFor])])
      release)
    tail

/--
The imported initializer groups `lowering` of a module initializer run from
`memory` in a configured runtime whose base has the `lean_dec_ref` rule, when every
imported name is an `initialize_` function the header declares, the
`builtin` parameter holds 1, and the block of the `res` local is valid,
writable as an `int64` cell at offset 0, and different from the block of
`builtin`. Each group is `Config.importedGroup` on the effect
`DecRefRuntimeLayer.exists_importedInitializerStep` gives. In the final
memory the allocation frontier has not moved back, every block valid in
`memory` other than the `res` block is unchanged, the `res` cell is still
writable, and every range-permission query on the `res` block has its answer
in `memory`.
-/
theorem Config.importedInitialization_nonempty
    {base : Runtime.Interface}
    {context : ToClight.Context}
    (configuration : Config base)
    (decRef : DecRefRuntimeLayer.Includes base context)
    (program : CheckedProgram)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    (adapter : EntryAdapter.Certificate executable)
    (programInput_eq : program.input = adapter.program)
    {imported : List String}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build context imported =
        .ok header)
    {allocator :
      ClightSemantics.LocalAllocator
        (clightModel program (configuration.runtime context))}
    {allocationInitialMemory : Memory.State}
    (allocation :
      InitializationAllocationResources data
        (clightModel program (configuration.runtime context)) allocator
        allocationInitialMemory)
    (distinct : allocation.builtinBlock ≠ allocation.resultBlock)
    {initialLoweringState finalLoweringState : ToClight.State}
    {names : List String}
    (lowering :
      ImportedCallsLoweringData context initialLoweringState names
        finalLoweringState) :
    ∀ (bindings : InitializerLocalBindings data initialLoweringState)
      (temps :
        ClightSemantics.TempEnvironment
          (clightModel program (configuration.runtime context)))
      {memory : Memory.State},
      (∀ name ∈ names, name ∈ imported ∧ name.startsWith "initialize_" = true) →
      memory.load .int8Unsigned allocation.builtinBlock 0 = some (.int 1) →
      memory.validBlock allocation.builtinBlock →
      memory.validBlock allocation.resultBlock →
      memory.validAccess .int64 allocation.resultBlock 0 .writable = true →
      ∃ finalTemps finalMemory,
        Nonempty
          (ImportedInitializationResources data
            (clightModel program (configuration.runtime context))
            allocation.locals lowering bindings temps finalTemps memory
            finalMemory) ∧
        memory.nextBlock.toNat ≤ finalMemory.nextBlock.toNat ∧
        (∀ block, memory.validBlock block → block ≠ allocation.resultBlock →
          memory.AgreesAt finalMemory block) ∧
        finalMemory.validAccess .int64 allocation.resultBlock 0 .writable =
          true ∧
        (∀ kind low high requested,
          finalMemory.rangePermission kind allocation.resultBlock low high
              requested =
            memory.rangePermission kind allocation.resultBlock low high
              requested) := by
  induction lowering with
  | nil state =>
      intro bindings temps memory _ _ _ _ writable
      exact
        ⟨temps, memory, ⟨.nil state bindings temps memory⟩, Nat.le_refl _,
          fun block _ _ => Memory.State.AgreesAt.refl memory block, writable,
          fun _ _ _ _ => rfl⟩
  | @cons name names initialState middleState finalState head tail ih =>
      intro bindings temps memory members builtinLoad builtinValid resultValid
        resultWritable
      obtain ⟨assignmentShape⟩ :=
        ImportedAssignmentLoweringData.nonempty data head bindings
      obtain ⟨guardShape⟩ :=
        ImportedGuardLoweringData.nonempty data head bindings
      obtain ⟨decrementShape⟩ :=
        ImportedDecrementLoweringData.nonempty data head bindings
      obtain ⟨allocatedMemory, callMemory, resultMemory, releasedMemory,
          resultAllocation, payload, resultStore, release, frontier, agrees,
          writable, permissions⟩ :=
        DecRefRuntimeLayer.exists_importedInitializerStep
          resultValid resultWritable
      have validAfter :
          ∀ {block}, memory.validBlock block →
            releasedMemory.validBlock block := by
        intro block valid
        unfold Memory.State.validBlock at valid ⊢
        omega
      obtain ⟨finalTemps, finalMemory, ⟨tailResources⟩, tailFrontier,
          tailAgrees, tailWritable, tailPermissions⟩ :=
        ih (head.preserveInitializerBindings bindings)
          ((temps.set assignmentShape.resultTemporary
              (.pointer memory.nextBlock Offset.zero)).set
            guardShape.conditionTemporary (.int Word32.zero))
          (fun other member => members other (by simp [member]))
          (by
            rw [← (agrees _ builtinValid distinct).load .int8Unsigned 0]
            exact builtinLoad)
          (validAfter builtinValid) (validAfter resultValid) writable
      have headMember := members name (by simp)
      refine
        ⟨finalTemps, finalMemory,
          ⟨configuration.importedGroup decRef program bindings assignmentShape
            guardShape decrementShape adapter programInput_eq headerBuilt
            headMember.1 headMember.2 allocation builtinLoad resultValid
            resultAllocation payload resultStore release tailResources⟩,
          ?_, ?_, tailWritable, ?_⟩
      · omega
      · intro block valid different
        exact
          (agrees block valid different).trans
            (tailAgrees block (validAfter valid) different)
      · intro kind low high requested
        exact
          (tailPermissions kind low high requested).trans
            (permissions kind low high requested)

/--
The imported initializer groups of a module initializer called in
`callMemory`, in the concrete model of a configured LP64 runtime whose base has the
`lean_dec_ref` rule, run from the memory `flagMemory` after the flag write,
when every imported name is an `initialize_` function the header declares.
`Config.lp64_initializerEntry` allocates `builtin` and `res` as fresh blocks
and stores 1 into `builtin`; the flag's block `flagBlock` is valid in
`callMemory`. Every block valid in `callMemory` is unchanged from
`flagMemory` to the final memory and still valid there, and the
initializer's locals satisfy the local-allocation invariant in the final
memory.
-/
theorem Config.lp64_importedInitialization_nonempty
    {base : Runtime.Interface}
    (configuration : Config base)
    (decRef : DecRefRuntimeLayer.Includes base LP64ClightContext.context)
    (program : CheckedProgram)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    (programInput_eq : program.input = adapter.program)
    {imported : List String}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context
          imported =
        .ok header)
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (shape : PhaseBodyShape occurrence)
    (members :
      ∀ name ∈ shape.importedFunctions,
        name ∈ imported ∧ name.startsWith "initialize_" = true)
    {callMemory flagMemory : Memory.State}
    {flagBlock : Block}
    (flagValid : callMemory.validBlock flagBlock)
    (flagStore :
      (configuration.lp64_initializerEntry program data
          callMemory).entryMemory.store .bool flagBlock 0 (.int 1) =
        some flagMemory) :
    ∃ finalTemps finalMemory,
      Nonempty
        (ImportedInitializationResources data
          (clightModel program
            (configuration.runtime LP64ClightContext.context))
          (configuration.lp64_initializerEntry program data
            callMemory).allocationResources.locals
          (data.phaseBodyRemainder shape).importedCalls
          (data.initializerBindingsAfterRuntimeInitialization shape)
          (ClightSemantics.createUndefinedTemps
            (clightModel program
              (configuration.runtime LP64ClightContext.context))
            occurrence.loweredFunction.function.temporaries)
          finalTemps flagMemory finalMemory) ∧
        (∀ block, callMemory.validBlock block →
          flagMemory.AgreesAt finalMemory block ∧
            finalMemory.validBlock block) ∧
        Memory.LocalAllocationInvariant program.composites
          (configuration.lp64_initializerEntry program data
            callMemory).allocationResources.locals
          finalMemory := by
  let entry := configuration.lp64_initializerEntry program data callMemory
  let allocation := entry.allocationResources
  have initialInvariant :
      Memory.LocalAllocationInvariant program.composites
        (ClightSemantics.emptyLocalEnvironment
          (clightModel program
            (configuration.runtime LP64ClightContext.context)))
        callMemory := by
    constructor
    · intro identifier block type lookup
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
    · intro identifier block type lookup
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
    · intro identifier block type chunk lookup accessEquation
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
    · intro identifier block elementType length attributes chunk index
        lookup accessEquation inside indexFit
      simp [ClightSemantics.emptyLocalEnvironment] at lookup
  have invariant :=
    Memory.LocalAllocationInvariant.ofAllocateVariables program
      (configuration.runtime LP64ClightContext.context) allocation.allocation
      initialInvariant
  have blocks :=
    Memory.LocalBlockInvariant.ofAllocateVariables program
      (configuration.runtime LP64ClightContext.context) allocation.allocation
      (Memory.LocalBlockInvariant.empty program
        (configuration.runtime LP64ClightContext.context) callMemory)
  have identifiers_ne :
      data.builtinIdentifier ≠ data.body.resultIdentifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      allocation.sourceIdentifiersInjective (by decide)
      data.builtinIdentifier_eq data.body.resultIdentifier_eq
  have distinct : allocation.builtinBlock ≠ allocation.resultBlock :=
    fun same =>
      identifiers_ne
        (blocks.blocksInjective allocation.builtinLookup
          allocation.resultLookup same)
  have flagBuiltin : allocation.builtinBlock ≠ flagBlock :=
    Memory.allocateVariables_preexistingBlockDistinct program
      (configuration.runtime LP64ClightContext.context) allocation.allocation
      flagValid allocation.builtinLookup
  have validFlag :
      ∀ {block}, allocation.allocatedMemory.validBlock block →
        flagMemory.validBlock block := by
    intro block valid
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store flagStore,
      Memory.nextBlock_assignLocation entry.builtinAssignment]
    exact valid
  have builtinEntry :
      entry.entryMemory.load .int8Unsigned allocation.builtinBlock 0 =
        some (.int 1) := by
    have assignment :
        Memory.assignLocation program.composites
            ScalarClight.uint8Type
            allocation.allocatedMemory allocation.builtinBlock Offset.zero .full
            (.int 1) =
          some entry.entryMemory :=
      entry.builtinAssignment
    have access :
        accessMode ScalarClight.uint8Type =
          .byValue .int8Unsigned :=
      rfl
    have readback :=
      Memory.assignLocation_readback_of_canonical access
        (by show Word32.cast .i8 .unsigned 1 = 1; decide) assignment
    simp only [Memory.dereferenceLocation, access] at readback
    exact readback
  have resultWritable :
      flagMemory.validAccess .int64 allocation.resultBlock 0 .writable =
        true :=
    ((Memory.State.validAccess_store flagStore .int64 allocation.resultBlock 0
          .writable).trans
        (Memory.validAccess_assignLocation entry.builtinAssignment .int64
          allocation.resultBlock 0 .writable)).trans
      (invariant.scalarWritable allocation.resultLookup rfl)
  have entryInvariant := invariant.assign entry.builtinAssignment
  have flagInvariant :
      Memory.LocalAllocationInvariant program.composites allocation.locals
        flagMemory :=
    { blockValid := fun lookup => by
        have valid := entryInvariant.blockValid lookup
        unfold Memory.State.validBlock at valid ⊢
        rw [Memory.State.nextBlock_store flagStore]
        exact valid
      rangeFreeable := fun lookup => by
        rw [Memory.State.rangePermission_store flagStore]
        exact entryInvariant.rangeFreeable lookup
      scalarWritable := fun lookup accessEquation => by
        rw [Memory.State.validAccess_store flagStore]
        exact entryInvariant.scalarWritable lookup accessEquation
      arrayElementWritable := fun lookup accessEquation inside indexFit => by
        rw [Memory.State.validAccess_store flagStore]
        exact
          entryInvariant.arrayElementWritable lookup accessEquation inside
            indexFit }
  obtain ⟨finalTemps, finalMemory, resources, frontier, agrees, _,
      permissions⟩ :=
    configuration.importedInitialization_nonempty decRef program adapter
      programInput_eq headerBuilt allocation distinct
      (data.phaseBodyRemainder shape).importedCalls
      (data.initializerBindingsAfterRuntimeInitialization shape)
      (ClightSemantics.createUndefinedTemps
        (clightModel program
          (configuration.runtime LP64ClightContext.context))
        occurrence.loweredFunction.function.temporaries)
      members
      (by
        rw [← (Memory.State.store_agreesAt_of_ne flagBuiltin flagStore).load]
        exact builtinEntry)
      (validFlag (blocks.blockValid allocation.builtinLookup))
      (validFlag (blocks.blockValid allocation.resultLookup))
      resultWritable
  refine
    ⟨finalTemps, finalMemory, resources, fun block valid => ?_,
      flagInvariant.ofAgreesExcept frontier agrees permissions⟩
  have allocated : allocation.allocatedMemory.validBlock block := by
    have frontier := blocks.frontierMonotone
    unfold Memory.State.validBlock at valid ⊢
    omega
  refine
    ⟨agrees block (validFlag allocated)
      (Memory.allocateVariables_preexistingBlockDistinct program
        (configuration.runtime LP64ClightContext.context)
        allocation.allocation valid allocation.resultLookup).symm, ?_⟩
  have flagValidBlock := validFlag allocated
  unfold Memory.State.validBlock at flagValidBlock ⊢
  omega

end LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration
