/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Initializer

/-!
# ExitSeven's generated `main` up to `lean_run_main`

The generated C `main` of `ExitSeven` begins

```c
argv = lean_setup_args(argc, argv);
res = initialize_leanCodegen_LeanCodegen_EndToEnd_ExitSeven_Source(1 /* builtin */);
lean_io_mark_end_initialization();
if (lean_io_result_is_ok(res)) {
  lean_dec_ref(res);
  lean_init_task_manager();
  res = lean_run_main(&run_main, argc, argv);
}
```

This module proves the part before `lean_run_main` over `clightModel adaptedProgram
runtimeInterface`, from `initialMemory`:

* `markEndHeaderLaws`: the declaration of `lean_io_mark_end_initialization` in `header`, by name;
* `initializationPrefix_nonempty`: the three calls of the initialization prefix, the module
  initializer by `initializerBody_nonempty`, with the `argc`, `argv` and `res` cells kept and the
  initializer's `IO.Result` cell readable from `res`;
* `beforeRunMain_nonempty`: with `beforeRunMain_exists`, the success-branch statements before
  `lean_run_main`; these are the first four fields of `InitializedRun bodySetting
  runtimeInterface`.

`Memory.LocalAllocationInvariant.ofAgreesAtValid` carries the local-allocation invariant of
`main`'s frame across the module initializer call, which allocates.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Memory

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

/--
A later memory that agrees with `memory` on every local block of the frame `locals`, where each
such block is still valid, keeps the local-allocation invariant of the frame. Unlike
`LocalAllocationInvariant.ofAgreesAt`, the frontier may grow, as across a call that allocates.
-/
theorem LocalAllocationInvariant.ofAgreesAtValid
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory later : State}
    (invariant : LocalAllocationInvariant composites locals memory)
    (agrees :
      ∀ {identifier block type}, locals identifier = some (block, type) →
        memory.AgreesAt later block ∧ later.validBlock block) :
    LocalAllocationInvariant composites locals later where
  blockValid lookup := (agrees lookup).2
  rangeFreeable := by
    intro identifier block type lookup
    rw [← (agrees lookup).1.rangePermission .current 0 (sizeOf composites type) .freeable]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [← (agrees lookup).1.validAccess chunk 0 .writable]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [← (agrees lookup).1.validAccess
      chunk (sizeOf composites elementType * Int.ofNat index) .writable]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit

end LeanCodegen.CompCert.V318.Concrete.Memory

namespace LeanCodegen.EndToEnd.ExitSeven

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

noncomputable section

/-- The identifier of `lean_io_mark_end_initialization` in `clightContext`. -/
def markEndIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_io_mark_end_initialization"

/-- `clightContext` names `lean_io_mark_end_initialization` by `markEndIdentifier`. -/
theorem markEndIdentifier_eq :
    clightContext.identifier "lean_io_mark_end_initialization" = some markEndIdentifier := by
  kernel_rfl

/-- ExitSeven's exact runtime header defines `lean_io_mark_end_initialization` as the external
function `markEndInitializationFundef`. -/
theorem markEnd_lookup :
    header.definitions.lookup markEndIdentifier =
      some (.function
        (GeneratedMainSimulation.markEndInitializationFundef LP64ClightContext.context)) := by
  kernel_rfl

/-- The header laws of generated `main` for ExitSeven: the identifier of
`lean_io_mark_end_initialization` and its declaration in `header`. -/
theorem markEndHeaderLaws :
    GeneratedMainSimulation.CompCertV318GeneratedMainHeaderLaws LP64ClightContext.context header
      loweringData.markFunctionIdentifier where
  markIdentifier_eq := loweringData.markFunctionIdentifier_eq
  markEndInitializationMember := by
    rw [Option.some.inj (loweringData.markFunctionIdentifier_eq.symm.trans markEndIdentifier_eq)]
    exact mem_of_lookup markEnd_lookup

/--
The initialization prefix of ExitSeven's generated `main`, entered from `initialMemory` in the
concrete model over `runtimeInterface`: `lean_setup_args(0, 0)` returns the null `argv`, the module
initializer runs its imports, the boxed constant's local statements and the terminal
`lean_io_result_mk_ok(lean_box(0))` (`initializerBody_nonempty`), and
`lean_io_mark_end_initialization()` returns. The three calls keep the `argc`, `argv` and `res`
cells; afterwards `res` reads a pointer to offset 0 of a fresh valid block that is not a local of
`main` and holds the `IO.Result` cell (header with reference count 1, tag 0 and one object field,
the field `lean_box(0)`), the locals of `main` keep the local-allocation invariant, and the
global `lp_leanCodegen_main___boxed__const__1`, a block other than that cell, is valid and holds the
boxed `7`.
-/
theorem initializationPrefix_nonempty
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources loweringData
        (clightModel adaptedProgram runtimeInterface)
        (allocator adaptedProgram runtimeInterface) (.long 0) initialMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface)) :
    ∃ (initialization :
        GeneratedMainSimulation.InitializationPrefixExecutionResources loweringData
          (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          adapter.occurrence.loweredFunction.function continuation
          functionEntryResources.allocationResources.locals
          (ClightSemantics.createUndefinedTemps (clightModel adaptedProgram runtimeInterface)
            adapter.occurrence.loweredFunction.function.temporaries)
          functionEntryResources.entryMemory)
      (block : Block),
      GeneratedMainArgumentPreservation.InitializationCallFrames functionEntryResources
          initialization ∧
        GeneratedMainResultPreservation.Readiness loweringData
          (clightModel adaptedProgram runtimeInterface)
          functionEntryResources.allocationResources.locals initialization.finalTemps
          initialization.finalMemory (.pointer block Offset.zero) ∧
        Memory.LocalAllocationInvariant adaptedProgram.composites
          functionEntryResources.allocationResources.locals initialization.finalMemory ∧
        initialization.finalMemory.validBlock block ∧
        Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
          initialization.finalMemory block ∧
        initialization.finalMemory.load .int64 block 8 = some (.long Word64.one) ∧
        ¬ Runtime.LocalBlock functionEntryResources.allocationResources.locals
          block ∧
        ∀ globalBlock,
          (Global.ofProgram adaptedProgram.input).findSymbol boxedConstantIdentifier =
              some globalBlock →
            globalBlock ≠ block ∧ initialization.finalMemory.validBlock globalBlock ∧
              initialization.finalMemory.load .int64 globalBlock 0 =
                some (.long (taggedWord (7 : UInt32).toNat)) := by
  have entryInvariant :=
    Memory.functionEntry_localAllocationInvariant adaptedProgram runtimeInterface
      functionEntryResources.entry
  have mainFresh :
      ∀ {identifier block type},
        functionEntryResources.allocationResources.locals identifier = some (block, type) →
          ¬ initialMemory.validBlock block := fun lookup valid =>
    Memory.allocateVariables_preexistingBlockDistinct adaptedProgram runtimeInterface
      functionEntryResources.allocationResources.allocation valid lookup rfl
  obtain ⟨setupMemory, setupStore⟩ :=
    functionEntryResources.entryMemory.store_exists_of_validAccess .int64
      functionEntryResources.allocationResources.argvBlock 0 (.long 0)
      (entryInvariant.scalarWritable functionEntryResources.allocationResources.argvLookup rfl)
  have assignSetup :
      (clightModel adaptedProgram runtimeInterface).assign
        (GeneratedMain.argumentVectorType LP64ClightContext.context.target.charSignedness)
        functionEntryResources.entryMemory functionEntryResources.allocationResources.argvBlock
        Offset.zero .full (.long 0) setupMemory := by
    show Memory.assign _ _ _ _ _ _ _ _
    unfold Memory.assign
    exact setupStore
  have setupInvariant := entryInvariant.assign assignSetup
  obtain ⟨_, _, _, _, _, _, moduleMemory, body,
      ⟨block, returned_eq, -, callFresh, valid, cell, field⟩, -, frame, globalValid, globalRead⟩ :=
    initializerBody_nonempty (setupAssignmentBaseline functionEntryResources assignSetup)
  have moduleInvariant :
      Memory.LocalAllocationInvariant adaptedProgram.composites
        functionEntryResources.allocationResources.locals moduleMemory :=
    Memory.LocalAllocationInvariant.ofAgreesAtValid setupInvariant fun lookup =>
      frame _ (setupInvariant.blockValid lookup) (mainFresh lookup)
  obtain ⟨resultMemory, resultStore⟩ :=
    moduleMemory.store_exists_of_validAccess .int64
      functionEntryResources.allocationResources.resultBlock 0 (.pointer block Offset.zero)
      (moduleInvariant.scalarWritable functionEntryResources.allocationResources.resultLookup rfl)
  have assignModule :
      (clightModel adaptedProgram runtimeInterface).assign
        (GeneratedMain.objectPointerType LP64ClightContext.context)
        moduleMemory functionEntryResources.allocationResources.resultBlock
        Offset.zero .full body.remainder.terminal.returnedValue resultMemory := by
    rw [returned_eq]
    show Memory.assign _ _ _ _ _ _ _ _
    unfold Memory.assign
    exact resultStore
  have resultInvariant := moduleInvariant.assign assignModule
  have moduleCasted :
      ClightSemantics.CastedValue (clightModel adaptedProgram runtimeInterface)
        (GeneratedMain.objectPointerType LP64ClightContext.context)
        body.remainder.terminal.returnedValue := by
    rw [returned_eq]
    exact fun _ => rfl
  let initialization :=
    runtimeConfiguration.initializationPrefix adaptedProgram rfl functionEntryResources
      initializationBoundary markEndHeaderLaws runtimeDeclarationSeparation continuation
      setupMemory moduleMemory resultMemory body (fun _ => rfl) assignSetup moduleCasted
      assignModule
  have different : block ≠ functionEntryResources.allocationResources.resultBlock :=
    fun same =>
      callFresh (same ▸ setupInvariant.blockValid
        functionEntryResources.allocationResources.resultLookup)
  have resultAgreement : moduleMemory.AgreesAt resultMemory block :=
    Memory.State.store_agreesAt_of_ne different resultStore
  have cellPreservation :
      ∀ {identifier : Clight.Ident} {cellBlock : Block} {type : Clight.CType},
        functionEntryResources.allocationResources.locals identifier =
            some (cellBlock, type) →
          ClightSemantics.DereferencePreservation (clightModel adaptedProgram runtimeInterface)
            type cellBlock Offset.zero .full setupMemory moduleMemory :=
    fun {_ _ type} lookup =>
      (frame _ (setupInvariant.blockValid lookup) (mainFresh lookup)).1.dereferencePreservation
        type Offset.zero .full
  have readiness :
      GeneratedMainResultPreservation.Readiness loweringData
        (clightModel adaptedProgram runtimeInterface)
        functionEntryResources.allocationResources.locals initialization.finalTemps
        initialization.finalMemory (.pointer block Offset.zero) := by
    have converted :=
      GeneratedMainResultPreservation.ofInitializationAssignment functionEntryResources
        (Laws.byValueAssignment adaptedProgram runtimeInterface) initialization
        initialization.finalTemps
    have converted_eq :
        initialization.initializeModule.convertedValue = body.remainder.terminal.returnedValue :=
      rfl
    rw [converted_eq, returned_eq] at converted
    exact converted
  refine ⟨initialization, block,
    { setup := .ofMemoryPreservesDereferences functionEntryResources fun read => read
      initializeModule :=
        { argc := cellPreservation functionEntryResources.allocationResources.argcLookup
          argv := cellPreservation functionEntryResources.allocationResources.argvLookup
          result := cellPreservation functionEntryResources.allocationResources.resultLookup }
      markEndInitialization :=
        .ofMemoryPreservesDereferences functionEntryResources fun read => read },
    readiness, resultInvariant, ?_, cell.ofAgreesAt resultAgreement,
    (resultAgreement.load .int64 8).symm.trans field, ?_, ?_⟩
  · show block.toNat < resultMemory.nextBlock.toNat
    rw [Memory.State.nextBlock_store resultStore]
    exact valid
  · rintro ⟨_, _, lookup⟩
    exact callFresh (setupInvariant.blockValid lookup)
  · intro globalBlock symbol
    have block_eq :
        ∀ {program runtime locals}
          (resolution : LeanObjectTagClight.GlobalVariableResolution (clightModel program runtime)
            locals boxedConstantIdentifier boxedConstantVariable),
          (Global.ofProgram program.input).findSymbol boxedConstantIdentifier =
              some globalBlock →
            resolution.block = globalBlock :=
      fun resolution symbol => Option.some.inj (resolution.symbol.symm.trans symbol)
    have setupValid :=
      (boxedConstant_writable_of_programMemoryBaseline
        (setupAssignmentBaseline functionEntryResources assignSetup)).1
    have initialValid :=
      (boxedConstant_writable_of_programMemoryBaseline
        (Global.ProgramMemoryBaseline.atInitial initialMemory_eq)).1
    rw [block_eq (boxedConstantResolution setupMemory) symbol] at globalValid globalRead setupValid
    rw [block_eq (boxedConstantResolution initialMemory) symbol] at initialValid
    have result_ne : globalBlock ≠ functionEntryResources.allocationResources.resultBlock :=
      fun same => mainFresh functionEntryResources.allocationResources.resultLookup
        (same ▸ initialValid)
    refine ⟨fun same => callFresh (same ▸ setupValid), ?_, ?_⟩
    · show globalBlock.toNat < resultMemory.nextBlock.toNat
      rw [Memory.State.nextBlock_store resultStore]
      exact globalValid
    · show resultMemory.load .int64 globalBlock 0 = _
      rw [← (Memory.State.store_agreesAt_of_ne result_ne resultStore).load .int64 0]
      exact globalRead

/--
ExitSeven's generated `main` from `initialMemory` up to `lean_run_main`: the initialization prefix
(`initializationPrefix_nonempty`) and the success-branch statements before `lean_run_main`
(`beforeRunMain_exists`: `lean_io_result_is_ok(res)` is true, `lean_dec_ref(res)` releases the
initializer's result cell and `lean_init_task_manager()` returns), with their cell frames: the
fields `initialization`, `initializationFrames`, `before` and `successFrames` of
`InitializedRun bodySetting runtimeInterface`, the local-allocation invariant before
`lean_run_main`, and the global `lp_leanCodegen_main___boxed__const__1`, valid and holding the
boxed `7` before `lean_run_main`.
-/
theorem beforeRunMain_nonempty
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources loweringData
        (clightModel adaptedProgram runtimeInterface)
        (allocator adaptedProgram runtimeInterface) (.long 0) initialMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface)) :
    ∃ (initialization :
        GeneratedMainSimulation.InitializationPrefixExecutionResources loweringData
          (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          adapter.occurrence.loweredFunction.function continuation
          functionEntryResources.allocationResources.locals
          (ClightSemantics.createUndefinedTemps (clightModel adaptedProgram runtimeInterface)
            adapter.occurrence.loweredFunction.function.temporaries)
          functionEntryResources.entryMemory)
      (before :
        GeneratedMainSuccessExecution.BeforeRunMainExecutionResources
          loweringData bodySetting.condition bodySetting.success
          (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.sequence
            (.sequence loweringData.finalizeTaskManagerStatement
              loweringData.returnResultStatement)
            continuation)
          functionEntryResources.allocationResources.locals initialization.finalTemps
          initialization.finalMemory),
      GeneratedMainArgumentPreservation.InitializationCallFrames functionEntryResources
          initialization ∧
        GeneratedMainArgumentPreservation.SuccessCallFrames functionEntryResources
          initialization.finalMemory before.conditionMemory before.decrementMemory
          before.taskMemory ∧
        Memory.LocalAllocationInvariant adaptedProgram.composites
          functionEntryResources.allocationResources.locals before.taskMemory ∧
        ∀ globalBlock,
          (Global.ofProgram adaptedProgram.input).findSymbol boxedConstantIdentifier =
              some globalBlock →
            before.taskMemory.validBlock globalBlock ∧
              before.taskMemory.load .int64 globalBlock 0 =
                some (.long (taggedWord (7 : UInt32).toNat)) := by
  obtain ⟨initialization, block, frames, readiness, invariant, valid, cell, field, notLocal,
      global⟩ :=
    initializationPrefix_nonempty functionEntryResources continuation
  obtain ⟨before, successFrames, taskInvariant, outside⟩ :=
    beforeRunMain_exists functionEntryResources
      (.sequence
        (.sequence loweringData.finalizeTaskManagerStatement
          loweringData.returnResultStatement)
        continuation)
      readiness invariant valid cell field notLocal
  refine ⟨initialization, before, frames, successFrames, taskInvariant, ?_⟩
  intro globalBlock symbol
  obtain ⟨global_ne, globalValid, globalRead⟩ := global globalBlock symbol
  obtain ⟨agreement, taskValid⟩ := outside globalBlock globalValid global_ne
  exact ⟨taskValid, (agreement.load .int64 0).symm.trans globalRead⟩

end
end LeanCodegen.EndToEnd.ExitSeven
