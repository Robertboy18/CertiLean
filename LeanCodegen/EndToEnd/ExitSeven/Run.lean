/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Certificate
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.Simulation.Concrete.Main.Body
import LeanCodegen.Simulation.Concrete.Main.RunMainLayer
import LeanCodegen.Simulation.Concrete.Main.Terminal
import LeanCodegen.Simulation.Backend

/-!
# The setting and initial memory of the program generated for `main : IO UInt32 := pure 7`

* `bodySetting` is the `Body.Setting` of the adapted program
  `adaptedProgram`: the exact lowerings of the result tests, the success
  branch and the `lean_finalize_task_manager()` call that `loweringData`
  selects, the `EmittedProgram.Certificate` of `adaptedProgram`, and the
  declarations of `lean_run_main`, `lean_finalize_task_manager`,
  `lean_io_result_show_error` and the decrement entry points in `header`.
* `initialMemory` is the concrete CompCert initial memory of the adapted
  program (`initialMemory_eq`).
* `runMainRuntime` is the dispatcher of `adaptedProgram` with the `lean_run_main` rule
  (`RunMainRuntimeLayer`), whose callback runs over the dispatcher;
  `runtimeConfiguration` is the generated-main runtime layer over
  `runMainRuntime`, whose reference-count layer has the `lean_dec_ref` rule;
  `runtimeInterface` is its runtime interface,
  `runtimeContract` the specifications of the generated-main runtime calls in
  the concrete model, and `showError` the `lean_io_result_show_error` call on
  every represented error result.
* `initializerOccurrence`, `initializerData`, `initializerShape` and
  `initializer` are the lowering data of the module initializer, which
  calls `lean_initialize` and the imported
  initializers `importedInitializers` (`initializerImportedFunctions_mem`),
  and whose local declaration actions store the closed constant
  `main._boxed_const_1`, the result of its generated `_init_` function, into
  its global and pass that global to `lean_mark_persistent`
  (`initializerLocalStatements_eq`); `importedInitialization_nonempty` runs their groups from the memory after
  the flag write, and `importedInitialization_of_programMemoryBaseline` also
  derives the flag read and write from a memory that preserves the blocks of
  the initialized program; `setupAssignmentBaseline` gives such a memory at
  the initializer's call in generated `main`.
* `initializationIds` are the identifiers of the source-stage initialization
  slice that `RuntimeHeaderClight.identifiers` builds for `clightContext`
  (`initializationIdentifiers_eq`), and `initializationBoundary` shows that
  `header` contains that slice under them.
* `dataRuntimeIncludes` and `constructorRuntimeIncludes`: the rules of the
  dispatcher's data layers, among them `lean_alloc_ctor` and `lean_ctor_set`,
  are external calls of `runtimeInterface`; `mkOkAllocationTarget` and
  `mkOkSetterTarget` resolve those two calls of the source-stage
  `lean_io_result_mk_ok` in the concrete model of `adaptedProgram`, and
  `mkOkCalls` bundles them as `InitializationTerminalExecution.MkOkCalls`.
* `initializerTerminal_nonempty` runs the initializer's successful terminal
  `return lean_io_result_mk_ok(lean_box(0));` from every memory in which the
  initializer's locals satisfy the local-allocation invariant
  (`FinalReturnExecutionResources`); after the release of the locals,
  the returned block is the result cell, holding `lean_box(0)`.
* `resultDecrement` is a `lean_dec_ref(res)` of generated `main` on an
  `IO.Result` cell whose one object field is a scalar, in the `lean_dec_ref`
  model of `runtimeInterface`: the cold release of the unshared cell. The
  initializer's result (field `lean_box(0)`) and the result of `pure 7`
  (field `lean_box_uint32(7)`) are such cells.
* `beforeRunMain_exists` runs the success branch of generated `main` before
  `lean_run_main` (`lean_io_result_is_ok(res)`, `lean_dec_ref(res)`,
  `lean_init_task_manager()`) when `res` holds the initializer's result cell.
* `traceAlgebra` is the trace algebra of the concrete model of
  `adaptedProgram` over `runtimeInterface`, whose traces are the dispatcher's
  `Unit` (`traceSubsingleton`).

Kept while `lake exe certify` does not certify `main` (the body validator leaves
the hole `let _x.4 := main._boxed_const_1`, a read of a constant):
`EndToEnd.ExitSeven` is the sole evidence for the generated `main` and the
initializer.
-/

namespace LeanCodegen.EndToEnd.ExitSeven

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain

noncomputable section

/-- The static facts of `adaptedProgram` that the body of generated `main` reads. -/
def bodySetting : Body.Setting adapter loweringData adaptedProgram :=
  Body.Setting.ofHeaderBuild adapter importedInitializers header_eq loweringData

/-- The concrete CompCert initial memory of the adapted program. -/
def initialMemory : Memory.State :=
  Classical.choose (adapter.lp64_initialMemory_exists importedInitializers header_eq)

/-- `initialMemory` is the initial memory of the adapted program. -/
theorem initialMemory_eq :
    Global.initialMemory adapter.program = some initialMemory :=
  Classical.choose_spec (adapter.lp64_initialMemory_exists importedInitializers header_eq)

/--
The dispatcher of `adaptedProgram` with the `lean_run_main` rule: a call of `lean_run_main` runs
its callback in the concrete model of `adaptedProgram` over the dispatcher.
-/
def runMainRuntime : Runtime.Interface :=
  Runtime.RunMainRuntimeLayer.extend adaptedProgram (dispatcher adaptedProgram)
    LP64ClightContext.context

/--
The runtime configuration of generated `main` over `runMainRuntime`: the
projection identifiers of the
inline header, and the empty trace as the diagnostic of
`lean_io_result_show_error`.
-/
def runtimeConfiguration :
    Runtime.GeneratedMain.Configuration.Config runMainRuntime :=
  ⟨Program.GeneratedMainInlineHeader.identifiers.projection,
    fun _ => (dispatcher adaptedProgram).emptyTrace⟩

/--
The runtime interface of generated `main`: the generated-main layer over
`runMainRuntime`.
-/
def runtimeInterface : Runtime.Interface :=
  runtimeConfiguration.runtime LP64ClightContext.context

/--
`runMainRuntime` has the `lean_dec_ref` rule: the reference-count layer of the dispatcher
answers it by `heapDec`.
-/
theorem runMainDecRefIncludes :
    Runtime.DecRefRuntimeLayer.Includes runMainRuntime LP64ClightContext.context :=
  ⟨fun release =>
    ((dataRuntimeIncludes_dispatcher adaptedProgram).lift
      (Runtime.RunMainRuntimeLayer.Call adaptedProgram (dispatcher adaptedProgram)
        LP64ClightContext.context)).refCount.call (.heapDec (.inr rfl) release)⟩

/--
Every rule of the five data layers of the dispatcher, among them
`lean_alloc_ctor` and `lean_ctor_set` of the constructor layer, is an external
call of `runtimeInterface`.
-/
theorem dataRuntimeIncludes :
    Runtime.DataRuntimeIncludes runtimeInterface adaptedProgram
      dispatcherIds :=
  ((dataRuntimeIncludes_dispatcher adaptedProgram).lift
      (Runtime.RunMainRuntimeLayer.Call adaptedProgram (dispatcher adaptedProgram)
        LP64ClightContext.context)).lift
    (Runtime.GeneratedMain.Call runMainRuntime LP64ClightContext.context
      runtimeConfiguration.layer)

/--
The constructor rules `lean_alloc_ctor` and `lean_ctor_set` are external calls
of `runtimeInterface`.
-/
theorem constructorRuntimeIncludes :
    Runtime.ConstructorRuntimeLayer.Includes runtimeInterface
      adaptedProgram dispatcherIds :=
  dataRuntimeIncludes.constructor

/--
The specifications of the generated-main runtime calls in the concrete model
of `adaptedProgram` over `runtimeInterface`.
-/
def runtimeContract :
    GeneratedMainRuntimeContract.Contract
      (clightModel adaptedProgram runtimeInterface) LP64ClightContext.context :=
  runtimeConfiguration.contract adaptedProgram LP64ClightContext.context

/--
`lean_io_result_show_error(result)` on a result that represents an error
returns, leaving the memory unchanged.
-/
def showError {result : Value} {memory : Memory.State} {errorValue}
    (representation :
      Runtime.GeneratedMain.Representation.Result
        Program.GeneratedMainInlineHeader.identifiers.projection result memory
        (.error errorValue)) :
    GeneratedMainRuntimeContract.PreservingExecution
      (clightModel adaptedProgram runtimeInterface) LP64ClightContext.context
      .resultShowError [result] memory :=
  runtimeConfiguration.resultShowError adaptedProgram LP64ClightContext.context
    representation

/--
The traces of the concrete model of `adaptedProgram` over `runtimeInterface`
are those of the dispatcher, `Unit`: there is at most one.
-/
instance traceSubsingleton :
    Subsingleton (clightModel adaptedProgram runtimeInterface).Trace :=
  inferInstanceAs (Subsingleton Unit)

/-- The trace algebra of the concrete model of `adaptedProgram` over `runtimeInterface`. -/
def traceAlgebra :
    BackendBridge.ClightTraceAlgebra (clightModel adaptedProgram runtimeInterface) :=
  .ofSubsingleton _

/-- The module initializer of the executable program. -/
def initializerOccurrence : InitializationSimulation.SelectedOccurrence executable :=
  .ofExecutable executable

/-- The lowering data of the module initializer. -/
def initializerData : InitializationSimulation.LoweringData initializerOccurrence :=
  .ofOccurrence initializerOccurrence

/-- The statement shape of the module initializer's body. -/
def initializerShape : InitializationSimulation.PhaseBodyShape initializerOccurrence :=
  initializerOccurrence.phaseBody

/-- The lowering of the module initializer's final `return lean_io_result_mk_ok(lean_box(0))`. -/
def initializer :
    InitializationSimulation.OkZeroFinalReturnLoweringData initializerData
      initializerShape :=
  initializerData.okZeroFinalReturn initializerShape

/--
The imported initializers the module initializer calls are those `header`
declares, `importedInitializers`, and each is named `initialize_…`.
-/
theorem initializerImportedFunctions_mem :
    ∀ name ∈ initializerShape.importedFunctions,
      name ∈ importedInitializers ∧ name.startsWith "initialize_" = true := by
  have declarations :
      initializerOccurrence.initializer.importedDeclarations =
        importedInitializers := by
    have sections := initializerOccurrence.sections_eq
    have programDeclarations :
        executable.assembled.clight.sections.initialization.importedDeclarations =
          importedInitializers :=
      importedInitializers_eq
    have single :
        executable.assembled.clight.sections.initialization.sections.length =
          1 := by
      decide +kernel
    rw [sections] at single
    have tail : initializerOccurrence.sectionTail = [] := by
      simpa using single
    rw [InitializationClight.Program.importedDeclarations, sections, tail]
      at programDeclarations
    simpa using programDeclarations
  intro name member
  rw [← initializerShape.importedDeclarations_eq, declarations] at member
  exact ⟨member, importedInitializers_startsWith name member⟩

/--
The local declaration actions of the module initializer, as the kernel
computes them from the recorded environment:
`lp_leanCodegen_main___boxed__const__1 = _init_lp_leanCodegen_main___boxed__const__1();`
(the closed constant `main._boxed_const_1`, computed by the generated
function `_init_lp_leanCodegen_main___boxed__const__1`, stored into its
global) and `lean_mark_persistent(lp_leanCodegen_main___boxed__const__1);`.
-/
theorem initializerLocalStatements_eq :
    initializerShape.localStatements =
      [InitializationClight.directInitialize "lp_leanCodegen_main___boxed__const__1"
          InitializationClight.objectPointer
          "_init_lp_leanCodegen_main___boxed__const__1",
        InitializationClight.markPersistent "lp_leanCodegen_main___boxed__const__1"] := by
  have computed :
      InitializationClight.localStatements resolved.environment
          resolved.localDeclarations.toList
          (if resolved.environment.isModule then .runtime else .all) =
        .ok [InitializationClight.directInitialize "lp_leanCodegen_main___boxed__const__1"
            InitializationClight.objectPointer
            "_init_lp_leanCodegen_main___boxed__const__1",
          InitializationClight.markPersistent "lp_leanCodegen_main___boxed__const__1"] := by
    kernel_rfl
  exact Except.ok.inj (initializerShape.localStatements_eq.symm.trans computed)

/--
The imported initializer groups of the module initializer, called in
`callMemory`, run in the concrete model over `runtimeInterface` from the
memory `flagMemory` after the flag write: `initialize_Init` (twice),
`initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Record` and
`initialize_leanCodegen_LeanCodegen_Tactic_Kernel` each return the
`IO.Result.ok ()` cell, the guard takes its success branch, and
`lean_dec_ref` frees the cell. Every block valid in `callMemory` is unchanged
from `flagMemory` to the final memory and still valid there, and the
initializer's locals satisfy the local-allocation invariant in the final
memory.
-/
theorem importedInitialization_nonempty
    {callMemory flagMemory : Memory.State}
    {flagBlock : Block}
    (flagValid : callMemory.validBlock flagBlock)
    (flagStore :
      (runtimeConfiguration.lp64_initializerEntry adaptedProgram
          initializerData callMemory).entryMemory.store .bool flagBlock 0
          (.int 1) =
        some flagMemory) :
    ∃ finalTemps finalMemory,
      Nonempty
        (InitializationRemainderExecution.ImportedInitializationResources
          initializerData (clightModel adaptedProgram runtimeInterface)
          (runtimeConfiguration.lp64_initializerEntry adaptedProgram
            initializerData callMemory).allocationResources.locals
          (initializerData.phaseBodyRemainder initializerShape).importedCalls
          (initializerData.initializerBindingsAfterRuntimeInitialization
            initializerShape)
          (ClightSemantics.createUndefinedTemps
            (clightModel adaptedProgram runtimeInterface)
            initializerOccurrence.loweredFunction.function.temporaries)
          finalTemps flagMemory finalMemory) ∧
        (∀ block, callMemory.validBlock block →
          flagMemory.AgreesAt finalMemory block ∧
            finalMemory.validBlock block) ∧
        Memory.LocalAllocationInvariant adaptedProgram.composites
          (runtimeConfiguration.lp64_initializerEntry adaptedProgram
            initializerData callMemory).allocationResources.locals
          finalMemory :=
  runtimeConfiguration.lp64_importedInitialization_nonempty runMainDecRefIncludes adaptedProgram
    adapter rfl header_eq initializerData initializerShape
    initializerImportedFunctions_mem flagValid flagStore

/--
From a memory `callMemory` that preserves the blocks of the initialized
adapted program (`Global.ProgramMemoryBaseline.atInitial initialMemory_eq`
gives one at `initialMemory`), the module initializer's flag block is valid
in `callMemory` and its `_Bool` cell holds `0` there, storing `1` into it
after the initializer's entry gives a memory `flagMemory`, and the imported
initializer groups run from `flagMemory` as in
`importedInitialization_nonempty`.
-/
theorem importedInitialization_of_programMemoryBaseline
    {callMemory : Memory.State}
    (baseline :
      Global.ProgramMemoryBaseline adaptedProgram.input callMemory) :
    callMemory.validBlock
        (runtimeConfiguration.lp64_flagResolution adaptedProgram adapter rfl
          initializerData callMemory).block ∧
      callMemory.load .bool
          (runtimeConfiguration.lp64_flagResolution adaptedProgram adapter rfl
            initializerData callMemory).block 0 =
        some (.int 0) ∧
      ∃ flagMemory finalTemps finalMemory,
        (runtimeConfiguration.lp64_initializerEntry adaptedProgram
            initializerData callMemory).entryMemory.store .bool
          (runtimeConfiguration.lp64_flagResolution adaptedProgram adapter rfl
            initializerData callMemory).block 0 (.int 1) =
          some flagMemory ∧
        Nonempty
          (InitializationRemainderExecution.ImportedInitializationResources
            initializerData (clightModel adaptedProgram runtimeInterface)
            (runtimeConfiguration.lp64_initializerEntry adaptedProgram
              initializerData callMemory).allocationResources.locals
            (initializerData.phaseBodyRemainder initializerShape).importedCalls
            (initializerData.initializerBindingsAfterRuntimeInitialization
              initializerShape)
            (ClightSemantics.createUndefinedTemps
              (clightModel adaptedProgram runtimeInterface)
              initializerOccurrence.loweredFunction.function.temporaries)
            finalTemps flagMemory finalMemory) ∧
        (∀ block, callMemory.validBlock block →
          flagMemory.AgreesAt finalMemory block ∧
            finalMemory.validBlock block) ∧
        Memory.LocalAllocationInvariant adaptedProgram.composites
          (runtimeConfiguration.lp64_initializerEntry adaptedProgram
            initializerData callMemory).allocationResources.locals
          finalMemory := by
  obtain ⟨valid, load, flagMemory, store⟩ :=
    runtimeConfiguration.lp64_flagResolution_of_programMemoryBaseline
      adaptedProgram adapter rfl initializerData baseline
  obtain ⟨finalTemps, finalMemory, resources, agreement, invariant⟩ :=
    importedInitialization_nonempty valid store
  exact
    ⟨valid, load, flagMemory, finalTemps, finalMemory, store, resources,
      agreement, invariant⟩

/--
The memory after `argv = lean_setup_args(argc, argv);` in ExitSeven's
generated `main`, entered from `initialMemory` in the concrete model over
`runtimeInterface`, preserves the blocks of the initialized adapted program;
`importedInitialization_of_programMemoryBaseline` applies to it.
-/
noncomputable def setupAssignmentBaseline
    {argvValue : Value}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources loweringData
        (clightModel adaptedProgram runtimeInterface)
        (allocator adaptedProgram runtimeInterface) argvValue initialMemory)
    {setupResult : Value}
    {setupAssignmentMemory : Memory.State}
    (assignSetupResult :
      (clightModel adaptedProgram runtimeInterface).assign
        (GeneratedMain.argumentVectorType
          LP64ClightContext.context.target.charSignedness)
        resources.entryMemory resources.allocationResources.argvBlock
        Offset.zero .full setupResult setupAssignmentMemory) :
    Global.ProgramMemoryBaseline adaptedProgram.input setupAssignmentMemory :=
  resources.programMemoryBaseline adaptedProgram runtimeInterface
    initialMemory_eq assignSetupResult

/--
The identifiers of the source-stage initialization slice (`lean_box`,
`lean_io_result_mk_ok`, `lean_alloc_ctor`, `lean_ctor_set`, their parameters,
the local `result` and the generated temporary of the allocation) that
`RuntimeHeaderClight.identifiers` builds for `clightContext`.
-/
def initializationIds : InitializationHeaderClight.Identifiers where
  box := LP64ClightContext.sourceIdentifier "lean_box"
  boxParameter := LP64ClightContext.sourceIdentifier "n"
  mkOk := LP64ClightContext.sourceIdentifier "lean_io_result_mk_ok"
  mkOkParameter := LP64ClightContext.sourceIdentifier "value"
  mkOkResult := LP64ClightContext.sourceIdentifier "result"
  mkOkAllocTemporary := LP64ClightContext.freshIdentifier 0
  allocCtor := LP64ClightContext.sourceIdentifier "lean_alloc_ctor"
  ctorSet := LP64ClightContext.sourceIdentifier "lean_ctor_set"

/-- `RuntimeHeaderClight.identifiers` builds `initializationIds` for `clightContext`. -/
theorem initializationIdentifiers_eq :
    RuntimeHeaderClight.identifiers clightContext = .ok initializationIds :=
  rfl

/--
ExitSeven's exact runtime header contains the source-stage `lean_box`,
`lean_io_result_mk_ok`, `lean_alloc_ctor` and `lean_ctor_set` under
`initializationIds`.
-/
theorem initializationBoundary :
    Clight1.RuntimeHeader.InitializationBoundaryCertificate clightContext header
      initializationIds := by
  obtain ⟨witness⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.buildWitness_nonempty clightContext
      importedInitializers header header_eq
  have ids_eq : witness.initializationIds = initializationIds := by
    have built := witness.initializationIdentifiers_eq.symm.trans
      initializationIdentifiers_eq
    injection built
  rw [← ids_eq]
  exact witness.initializationBoundaryCertificate

/--
The global environment of the concrete model of `adaptedProgram` over
`runtimeInterface` is that of the adapted program at every memory.
-/
def globalEnvironmentLaws :
    LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
      (clightModel adaptedProgram runtimeInterface) adapter.program :=
  Laws.globalEnvironmentAtEveryMemory adaptedProgram runtimeInterface

/--
In the concrete model of `adaptedProgram` over `runtimeInterface`, the call
of `lean_alloc_ctor` in the source-stage `lean_io_result_mk_ok` resolves to
the external declaration of `header`, from any locals that do not bind it.
-/
noncomputable def mkOkAllocationTarget
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate clightContext
        header ids)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel adaptedProgram runtimeInterface))
    (localAbsent : locals ids.allocCtor = none)
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel adaptedProgram runtimeInterface))
    (memory : Memory.State) :
    InitializationTerminalExecution.ResolvedHeaderFundefTarget
      (clightModel adaptedProgram runtimeInterface) locals temps memory
      ids.allocCtor (InitializationHeaderClight.allocCtorFundef clightContext)
      [InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type]
      (InitializationHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention :=
  InitializationTerminalExecution.allocationTargetInAdapter adapter
    certificate globalEnvironmentLaws
    (Laws.functionClassification adaptedProgram runtimeInterface)
    locals localAbsent temps memory

/--
In the concrete model of `adaptedProgram` over `runtimeInterface`, the call
of `lean_ctor_set` in the source-stage `lean_io_result_mk_ok` resolves to the
external declaration of `header`, from any locals that do not bind it.
-/
noncomputable def mkOkSetterTarget
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate clightContext
        header ids)
    (locals :
      ClightSemantics.LocalEnvironment
        (clightModel adaptedProgram runtimeInterface))
    (localAbsent : locals ids.ctorSet = none)
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel adaptedProgram runtimeInterface))
    (memory : Memory.State) :
    InitializationTerminalExecution.ResolvedHeaderFundefTarget
      (clightModel adaptedProgram runtimeInterface) locals temps memory
      ids.ctorSet (InitializationHeaderClight.ctorSetFundef clightContext)
      [InitializationHeaderClight.objectPointerType clightContext,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.objectPointerType clightContext]
      .void Clight.defaultCallingConvention :=
  InitializationTerminalExecution.setterTargetInAdapter adapter
    certificate globalEnvironmentLaws
    (Laws.functionClassification adaptedProgram runtimeInterface)
    locals localAbsent temps memory

/--
The callees of the source-stage `lean_io_result_mk_ok` of ExitSeven's header
in the concrete model of `adaptedProgram` over `runtimeInterface`: the
runtime includes the constructor rules over `dispatcherIds`
(`constructorRuntimeIncludes`), and `mkOkAllocationTarget` and
`mkOkSetterTarget` resolve the calls of `lean_alloc_ctor` and
`lean_ctor_set`.
-/
noncomputable def mkOkCalls :
    InitializationTerminalExecution.MkOkCalls adaptedProgram runtimeInterface
      initializationIds where
  projectionIds := dispatcherIds
  includes := constructorRuntimeIncludes
  allocationTarget := mkOkAllocationTarget initializationBoundary
  setterTarget := mkOkSetterTarget initializationBoundary

/--
In the concrete model of `adaptedProgram` over `runtimeInterface` with
CompCert's `function_entry1`, the successful terminal
`return lean_io_result_mk_ok(lean_box(0));` of ExitSeven's module
initializer runs from every memory `initialMemory` in which the
initializer's locals `allocation.locals` satisfy the local-allocation
invariant: it returns a pointer to offset 0 of a block that is not valid in
`initialMemory`, and the memory `secondMemory` before the release of the
locals preserves every block of `initialMemory`. In the memory `finalMemory`
after the release, the returned block is valid, carries the header of a
single-threaded constructor with reference count 1, tag 0 and one object
field, and an 8-byte load of its object field at byte offset 8 returns
`lean_box(0)`, the word 1.
-/
theorem initializerTerminal_nonempty
    {allocationInitialMemory : Memory.State}
    (allocation :
      InitializationSimulation.InitializationAllocationResources
        initializerData (clightModel adaptedProgram runtimeInterface)
        (allocator adaptedProgram runtimeInterface) allocationInitialMemory)
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel adaptedProgram runtimeInterface))
    {initialMemory : Memory.State}
    (invariant :
      Memory.LocalAllocationInvariant adaptedProgram.composites
        allocation.locals initialMemory) :
    ∃ boxMemory secondMemory finalMemory,
      ∃ resources :
        InitializationTerminalExecution.FinalReturnExecutionResources
          initializer initializationIds
          (clightModel adaptedProgram runtimeInterface)
          (ClightSemantics.functionEntry1
            (clightModel adaptedProgram runtimeInterface)
            (allocator adaptedProgram runtimeInterface))
          (allocator adaptedProgram runtimeInterface) allocation temps
          initialMemory boxMemory secondMemory finalMemory,
        (∃ block, resources.returnedValue = .pointer block Offset.zero ∧
          ¬ initialMemory.validBlock block ∧
          finalMemory.validBlock block ∧
          Runtime.ConstructorHeaderRelation
            ⟨.singleThreaded 1, 0, 1⟩ 1 0 0 finalMemory block ∧
          finalMemory.load .int64 block 8 = some (.long Word64.one)) ∧
        initialMemory.PreservesExistingBlocks secondMemory :=
  InitializationTerminalExecution.lp64_finalReturnExecution_nonempty
    adaptedProgram runtimeInterface initializer
    initializationIdentifiers_eq mkOkCalls allocation temps invariant

/--
A `lean_dec_ref(res)` of generated `main` on an `IO.Result` cell, as an
owned-object decrement in the `lean_dec_ref` model of `runtimeInterface`. The
cell is one that `lean_io_result_mk_ok` allocates: tag 0, reference count 1,
one object field, which holds a scalar (an odd word `word`), and no scalar
data. Two such cells occur in generated `main`: the module initializer's
result `lean_io_result_mk_ok(lean_box(0))` (`word` 1), released before
`lean_init_task_manager()`, and the result of `main : IO UInt32 := pure 7`,
`lean_io_result_mk_ok(lean_box_uint32(7))`, released at the end. The
decrement releases the cell cold (`DecRefRuntimeLayer.Release.cold`): the
field is a scalar, so nothing else is released, and only the cell's block
changes.
-/
def resultDecrement {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory : Memory.State} {block : Block} {word : UInt64}
    (cell : Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
      memory block)
    (field : memory.load .int64 block 8 = some (.long word))
    (scalar : word % 2 = 1)
    (valid : memory.validBlock block)
    (notLocal : ¬ Runtime.LocalBlock locals block) :
    Runtime.DecRefRuntimeLayer.OwnedDecrement runtimeInterface locals
      (.pointer block Offset.zero) memory :=
  .ofLeaf (runtimeConfiguration.decRefIncludes runMainDecRefIncludes) cell (by decide) (by decide) (by decide)
    (fun index below =>
      ⟨word, by
        obtain rfl : index = 0 := by omega
        exact field, scalar⟩)
    valid notLocal

/--
The success branch of generated `main` before `lean_run_main` in the concrete
model of `adaptedProgram` over `runtimeInterface`, on the result cell of
ExitSeven's module initializer. Suppose `res` reads a pointer to offset 0 of
`block` in `memory` (`readiness`), the locals of `main` satisfy the
local-allocation invariant in `memory`, and `block`, which is not a block of
those locals, is valid and is the cell `lean_io_result_mk_ok(lean_box(0))`
returns: the header of a single-threaded constructor with reference count 1,
tag 0 and one object field, whose object field (an 8-byte load at byte
offset 8) holds `lean_box(0)`, the word 1. Then `lean_io_result_is_ok(res)`
is true, `lean_dec_ref(res)` releases the cell and `lean_init_task_manager()`
returns (`BeforeRunMainExecutionResources`); the three calls keep the `argc`,
`argv` and `res` cells (`SuccessCallFrames`), the invariant holds after
them, and they keep every valid block other than `block`.
-/
theorem beforeRunMain_exists
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources loweringData
        (clightModel adaptedProgram runtimeInterface)
        (allocator adaptedProgram runtimeInterface) (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation
        (clightModel adaptedProgram runtimeInterface))
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel adaptedProgram runtimeInterface)}
    {memory : Memory.State}
    {block : Block}
    (readiness :
      GeneratedMainResultPreservation.Readiness loweringData
        (clightModel adaptedProgram runtimeInterface)
        functionEntryResources.allocationResources.locals temps memory
        (.pointer block Offset.zero))
    (invariant :
      Memory.LocalAllocationInvariant adaptedProgram.composites
        functionEntryResources.allocationResources.locals memory)
    (valid : memory.validBlock block)
    (cell :
      Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩
        1 0 0 memory block)
    (field : memory.load .int64 block 8 = some (.long Word64.one))
    (notLocal :
      ¬ Runtime.LocalBlock
        functionEntryResources.allocationResources.locals block) :
    ∃ before :
        GeneratedMainSuccessExecution.BeforeRunMainExecutionResources
          loweringData bodySetting.condition bodySetting.success
          (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          continuation functionEntryResources.allocationResources.locals temps
          memory,
      GeneratedMainArgumentPreservation.SuccessCallFrames
          functionEntryResources memory before.conditionMemory
          before.decrementMemory before.taskMemory ∧
        Memory.LocalAllocationInvariant adaptedProgram.composites
          functionEntryResources.allocationResources.locals
          before.taskMemory ∧
        ∀ other, memory.validBlock other → other ≠ block →
          memory.AgreesAt before.taskMemory other ∧ before.taskMemory.validBlock other :=
  bodySetting.beforeRunMain_exists functionEntryResources continuation
    readiness invariant
    (Runtime.GeneratedMain.Representation.Result.ok_of_constructorCell valid
      cell field
      (by simp [ProjectionHeaderClight.objectPointerType, Scalar.CanonicalFor]))
    (resultDecrement cell field (by decide) valid notLocal) runtimeContract

end

end LeanCodegen.EndToEnd.ExitSeven
