/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Init.Run
import CertiLean.Simulation.Concrete.Main.Program
import CertiLean.Simulation.Concrete.Layers.Includes

/-!
# The runtime calls of the initialization prefix in the concrete layer

The external calls `lean_setup_args`, `lean_initialize` (or
`lean_initialize_runtime_module`), `lean_io_mark_end_initialization` and the
imported module initializers that generated `main` and its module initializer
make, executed by the concrete generated-main runtime layer
`Runtime.GeneratedMain.Configuration.Config.runtime`:

* `AssembledFunctionDeclarationResolution.function_eq_of_linkage`: a resolved
  prototype denotes its external function or the internal definition inherited from the header;
* `RuntimeInitializationLoweringData.targetInAdapter_calledFunction`,
  `GeneratedMainAllocationResources.setupArgumentsTargetInAdapter_calledFunction`
  and `GeneratedMainFunctionEntryResources.markEndInitializationTargetInAdapter_calledFunction`:
  the callee of each of the three calls in the adapted program;
* `Config.runtimeInitialization`: the runtime-initializer call resources of a
  module initializer (the `runtimeInitialization` field of
  `InitializerBodyExecutionResources`), with no premise on the callee;
* `Config.initializationPrefix`: the initialization prefix of generated
  `main` from the module initializer's execution, with the
  `lean_setup_args` and `lean_io_mark_end_initialization` executions derived;
* `InitializationFlagFalseReadResources.ofLoad` and
  `InitializationFlagWriteResources.ofStore`: the flag read and the flag store
  in the concrete model, from a load of `0` and a store of `1` in the flag's
  `_Bool` cell;
* `Config.lp64_initializerEntry`, `Config.lp64_initializerEntry_agreesAt`,
  `Config.lp64_flagResolution` and `Config.lp64_initializerBody`: the
  execution resources of an LP64 module initializer in the concrete model,
  with its entry, flag resolution, flag read and write and runtime-initializer
  call derived; the premises are the flag cell in the calling memory, the
  store into it, and the generated remainder;
* `Config.lp64_flagResolution_of_programMemoryBaseline`: in a calling memory
  that preserves the blocks of the initialized program, the flag block is
  valid, its cell holds `0`, and the store of `1` after the initializer's
  entry succeeds;
* `InlineRuntimeHeaderClight.externalSpecMember_of_build`: every
  external specification of a header build is declared in the header;
  `InlineRuntimeHeaderClight.importedInitializerMember_of_build` and
  `InlineRuntimeHeaderClight.resultIsErrorMember_of_build` instantiate it for
  the imported initializers and for `lean_io_result_is_error`;
* `ne_initializerLocals_of_startsWith` and
  `ImportedAssignmentLoweringData.targetInAdapter`: the callee
  of an imported initializer call in the adapted program;
* `exists_importedInitializerMemory` and `Config.importedAssignment`: the
  assignment `res = name(builtin);` of one imported initializer group in the
  configured runtime, with the target and the callee's execution derived;
* `ImportedGuardLoweringData.targetInAdapter` and
  `Config.importedGuard`: the guard `if (lean_io_result_is_error(res))` of
  one imported initializer group in the configured runtime, taking the
  success branch on a result that represents `IO.Result.ok`;
* `ConstructorAllocationMemory.constructorHeaderRelation`: the fresh block
  of `lean_alloc_ctor` carries the header of a single-threaded constructor
  with reference count 1 (`ConstructorHeaderRelation`);
* `Representation.Result.ofImportedInitializer` and
  `Config.importedGuardAfterAssignment`: the cell an imported initializer
  returns represents `IO.Result.ok (lean_box 0)`, so the guard right after
  the assignment takes its success branch;
* `InitializationTerminalExecution.lp64_finalReturnBoxCall_nonempty`: the
  call `lean_box(0)` of the initializer's successful terminal runs in the
  concrete model with `function_entry1` from every memory and returns the
  word `1`;
* `InitializationTerminalExecution.lp64_mkOkAllocation_steps` and
  `InitializationTerminalExecution.lp64_mkOkSetter_steps`: the calls
  `lean_alloc_ctor(0, 1, 0)` and `lean_ctor_set(object, 0, value)` of the
  source-stage `lean_io_result_mk_ok` run in two steps in the concrete model
  over a runtime that includes the constructor rules;
  `InitializationTerminalExecution.exists_mkOkSetterAssignment`: the setter's
  store into a writable first object field has a result memory;
* `InitializationTerminalExecution.lp64_mkOkIntegerCasts`,
  `InitializationTerminalExecution.lp64_objectPointerCast_pointer` and
  `InitializationTerminalExecution.lp64_objectPointerCast_long`: the casts of
  that body in the concrete model return their argument;
* `InitializationTerminalExecution.lp64_mkOkSave`: the store `r = tmp;`
  of that body after `lean_alloc_ctor(0, 1, 0)` has a result memory, keeps
  the first field of the fresh object writable and keeps the local-allocation
  invariant; `InitializationTerminalExecution.lp64_objectLocalReadOfAssign`
  reads the stored value back, `InitializationTerminalExecution.localReadOfOtherAssign`
  keeps a local read across an assignment into a different block, and
  `InitializationTerminalExecution.lp64_mkOkParameter_ne_result` separates
  `a` from `r` at the LP64 identifiers;
  `InitializationTerminalExecution.lp64_mkOkEntry_locals`: after
  `function_entry1` of that body, `a` and `r` are bound at the
  object pointer type and neither callee is bound;
  `InitializationTerminalExecution.lp64_mkOkArgumentRead_nonempty` reads the
  argument back from `a` after that entry, and
  `InitializationTerminalExecution.localReadOfAllocationAndOtherAssign` keeps
  a body-memory local read across `lean_alloc_ctor(0, 1, 0)` and the store
  into another block.

`CertiLean.Simulation.Concrete.Main.Terminal` assembles these facts into
the execution of that body and of the initializer's successful terminal.
-/

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318

/--
A resolved prototype denotes its header body when it inherits one, and otherwise the
external function at the argument types, result type and calling convention of the declaration.
-/
theorem AssembledFunctionDeclarationResolution.function_eq_of_linkage
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {declaration : Surface.FunctionDeclaration}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {memory : model.Memory}
    (resolution :
      AssembledFunctionDeclarationResolution model context declaration
        definitions memory)
    {arguments : List Clight.CType}
    {result : Clight.CType}
    (arguments_eq :
      declaration.parameters.mapM (fun parameter =>
        ToClight.ofType context parameter.type) = .ok arguments)
    (result_eq :
      ToClight.ofType context declaration.result = .ok result) :
    resolution.function =
      match declaration.linkage with
      | .fromHeader row => .internal (row.definition.function (UIntHeaderClight.identifierOf context))
      | .plain | .external | .exported | .internal =>
        .external (ToClight.externalFunction context declaration.name
          (ToClight.externalSignature arguments result (ToClight.declarationCallingConvention declaration)))
          arguments result (ToClight.declarationCallingConvention declaration) := by
  have lowering_eq := resolution.lowering_eq
  unfold ToClight.lowerFunctionDeclaration at lowering_eq
  cases identifier_eq : context.identifier declaration.name with
  | none =>
      rw [identifier_eq] at lowering_eq
      cases lowering_eq
  | some identifier =>
      rw [identifier_eq, arguments_eq, result_eq] at lowering_eq
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        at lowering_eq
      cases linkage : declaration.linkage <;>
        simp only [ToClight.declaredFundef, linkage, Bind.bind, Except.bind, Pure.pure,
          Except.pure] at lowering_eq
      all_goals try exact (Clight.GlobDef.function.inj (Prod.mk.inj (Except.ok.inj lowering_eq)).2).symm
      case fromHeader row =>
        by_cases named : Surface.HeaderFunction.lookup declaration.name = some row <;>
          simp [named, throw, throwThe, MonadExceptOf.throw] at lowering_eq
        cases names : row.definition.names.mapM (UIntHeaderClight.identifierIn context) <;>
          simp [names] at lowering_eq
        by_cases shape : Source.Claim.typeBeq
            (ClightSemantics.functionType (row.definition.function (UIntHeaderClight.identifierOf context)))
            (.function arguments result (ToClight.declarationCallingConvention declaration)) = true <;>
          simp [shape] at lowering_eq
        exact lowering_eq.2.symm

end CertiLean.EmitC.Program

namespace CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Every external declaration `specification` of a successful header build is in
the header, under the identifier the context gives its name.
-/
theorem externalSpecMember_of_build
    {context : ToClight.Context}
    {imported : List String}
    {header : Program.HeaderBoundary}
    (built : build context imported = .ok header)
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member : specification ∈
      RuntimeHeaderClight.withInitializers (externalSpecs context) context imported)
    {identifier : Clight.Ident}
    (identifier_eq : context.identifier specification.name = some identifier) :
    (identifier,
      .function (RuntimeHeaderClight.externalFundef context specification)) ∈
      header.definitions := by
  obtain ⟨witness⟩ := buildWitness_nonempty context imported header built
  obtain ⟨found, found_eq, definitionMember⟩ :=
    RuntimeHeaderClight.lowerExternal_mem_of_mapM context member
      witness.externalDefinitions_eq
  have identifier_eq' : found = identifier :=
    Option.some.inj (found_eq.symm.trans identifier_eq)
  subst identifier_eq'
  exact witness.externalMember _ definitionMember

/--
Every imported initializer `name` of a successful header build is declared in
the header as the external function `lean_object * name(uint8_t)`, under the
identifier the context gives `name`.
-/
theorem importedInitializerMember_of_build
    {context : ToClight.Context}
    {imported : List String}
    {header : Program.HeaderBoundary}
    (built : build context imported = .ok header)
    {name : String}
    (member : name ∈ imported)
    {identifier : Clight.Ident}
    (identifier_eq : context.identifier name = some identifier) :
    (identifier,
      .function
        (RuntimeHeaderClight.externalFundef context
          (RuntimeHeaderClight.importedInitializationSpec context name))) ∈
      header.definitions :=
  externalSpecMember_of_build built
    (RuntimeHeaderClight.withInitializers_eq _ context imported ▸
      List.mem_append_right _
        (List.mem_map.mpr ⟨name, List.mem_eraseDups.mpr member, rfl⟩))
    identifier_eq

/--
Every successful header build declares `lean_io_result_is_error` as the
external function `bool lean_io_result_is_error(lean_object *)`.
-/
theorem resultIsErrorMember_of_build
    {context : ToClight.Context}
    {imported : List String}
    {header : Program.HeaderBoundary}
    (built : build context imported = .ok header)
    {identifier : Clight.Ident}
    (identifier_eq :
      context.identifier "lean_io_result_is_error" = some identifier) :
    (identifier,
      .function
        (RuntimeHeaderClight.externalFundef context
          ⟨"lean_io_result_is_error",
            [RuntimeHeaderClight.objectPointerType context],
            RuntimeHeaderClight.boolType⟩)) ∈
      header.definitions :=
  externalSpecMember_of_build built
    (List.mem_append_left _
      (mem_externalSpecs (by simp [RuntimeHeaderClight.externalSpecs])
        (by simp [isTransparentName, transparentNames])))
    identifier_eq

end CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight

namespace CertiLean.EmitC.InitializationSimulation

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The runtime initializer a module initializer calls resolves, in the adapted
program, to the unprototyped external function `void name()` of the runtime-initializer
name `executable.runtimeInitialization`.
-/
theorem RuntimeInitializationLoweringData.targetInAdapter_calledFunction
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
    {shape : PhaseBodyShape occurrence}
    (runtimeInitialization :
      RuntimeInitializationLoweringData data shape)
    (adapter : EntryAdapter.Certificate executable)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    (runtimeInitialization.targetInAdapter adapter allocation globalLaws
        declarationSeparation classification temps memory).calledFunction =
      .external
        (ToClight.externalFunction context executable.runtimeInitialization
          (ToClight.externalSignature [] .void
            ToClight.unprototypedCallingConvention))
        [] .void ToClight.unprototypedCallingConvention :=
  Program.AssembledFunctionDeclarationResolution.function_eq_of_linkage
    (adapter.originalFunctionDeclarationResolution
      (globalLaws.atMemory memory)
      (executable.initializationAssembledDeclaration_mem
        declarationSeparation))
    rfl
    (by
      simp [InitializationClight.runtimeInitializationDeclaration,
        ToClight.ofType, Pure.pure, Except.pure])

/--
In the concrete model, the initialization flag reads as false when its `_Bool`
cell holds `0`.
-/
def InitializationFlagFalseReadResources.ofLoad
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
    {flag : SelectedFlagOccurrence occurrence}
    {program : Concrete.CheckedProgram}
    {interface : Concrete.Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (Concrete.clightModel program interface)}
    {memory : Concrete.Memory.State}
    {resolution :
      LeanObjectTagClight.GlobalVariableResolution
        (Concrete.clightModel program interface) locals
        flag.loweringData.identifier flag.loweringData.globalDefinition}
    (load : memory.load .bool resolution.block 0 = some (.int 0)) :
    InitializationFlagFalseReadResources flag
      (Concrete.clightModel program interface) locals memory resolution where
  value := .int 0
  dereference := load
  falseDecision := rfl

/--
In the concrete model, `initialized = 1` converts `1` to the `_Bool` value `1`
and stores it in the flag's cell, giving `finalMemory`.
-/
def InitializationFlagWriteResources.ofStore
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
    {flag : SelectedFlagOccurrence occurrence}
    {program : Concrete.CheckedProgram}
    {interface : Concrete.Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (Concrete.clightModel program interface)}
    {memory : Concrete.Memory.State}
    {resolution :
      LeanObjectTagClight.GlobalVariableResolution
        (Concrete.clightModel program interface) locals
        flag.loweringData.identifier flag.loweringData.globalDefinition}
    {finalMemory : Concrete.Memory.State}
    (store :
      memory.store .bool resolution.block 0 (.int 1) = some finalMemory) :
    InitializationFlagWriteResources flag
      (Concrete.clightModel program interface) locals memory resolution where
  converted := .int 1
  finalMemory := finalMemory
  cast := rfl
  assign := store

/--
A name that starts with `initialize_` is neither of the two locals `builtin`
and `res` of a module initializer.
-/
theorem ne_initializerLocals_of_startsWith
    {name : String}
    (initializer : name.startsWith "initialize_" = true) :
    name ≠ "builtin" ∧ name ≠ "res" := by
  constructor <;> (rintro rfl; exact absurd initializer (by decide))

/--
The imported initializer `name` called at the head of an imported initializer
group resolves, in the adapted program, to the header's declaration of
`name`. The premises: the header is built with `name` among its imported
initializers, and `name` starts with `initialize_`.
-/
def ImportedAssignmentLoweringData.targetInAdapter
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
    (shape : ImportedAssignmentLoweringData data lowering)
    (adapter : EntryAdapter.Certificate executable)
    {imported : List String}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build context imported =
        .ok header)
    (member : name ∈ imported)
    (initializer : name.startsWith "initialize_" = true)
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
    (memory : model.Memory) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model allocation.locals
      temps memory shape.functionIdentifier
      [ScalarClight.uint8Type]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention :=
  have headerMember :=
    GeneratedMain.InlineRuntimeHeaderClight.importedInitializerMember_of_build
      headerBuilt member shape.functionIdentifier_eq
  have adaptedMember :=
    adapter.originalDefinition_mem
      (executable.assembled.headerDefinition_mem headerMember)
  GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
    ((globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
      adapter.definitionNamesNodup adaptedMember)
    (allocation.localAbsentOfSourceName shape.functionIdentifier_eq
      (ne_initializerLocals_of_startsWith initializer).1
      (ne_initializerLocals_of_startsWith initializer).2)
    rfl
    (classification.classifyFunctionType _ _ _)

/--
`lean_io_result_is_error`, called by the guard of an imported initializer
group, resolves in the adapted program to the header's declaration.
-/
def ImportedGuardLoweringData.targetInAdapter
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
    (shape : ImportedGuardLoweringData data lowering)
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
    (memory : model.Memory) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model allocation.locals
      temps memory shape.functionIdentifier
      [GeneratedMain.objectPointerType context] ScalarClight.boolType
      Clight.defaultCallingConvention :=
  have headerMember :=
    GeneratedMain.InlineRuntimeHeaderClight.resultIsErrorMember_of_build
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

end CertiLean.EmitC.InitializationSimulation

namespace CertiLean.EmitC.InitializationTerminalExecution

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
In the concrete model with CompCert's `function_entry1`, the call `lean_box(0)`
of the successful initializer terminal runs from every memory `memory`: the
literal `0` casts to the `size_t` word `0`, the source-stage `lean_box` body
returns the word `1` (`box.resultValue`) in a memory `boxMemory`, and
`boxMemory` preserves every block of `memory`.
-/
theorem lp64_finalReturnBoxCall_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : InitializationHeaderClight.Identifiers)
    (memory : Memory.State) :
    ∃ boxMemory,
      ∃ box :
        FinalReturnBoxCall LP64ClightContext.context
          (clightModel program runtime)
          (ClightSemantics.functionEntry1 (clightModel program runtime)
            (allocator program runtime))
          ids memory boxMemory,
        box.resultValue = .long Word64.one ∧
        memory.PreservesExistingBlocks boxMemory := by
  obtain ⟨boxMemory, ⟨body⟩, preservation⟩ :=
    Runtime.clight1BoxZeroExecution_nonempty program runtime ids
      memory
  exact ⟨boxMemory, {
    argumentValue := .long Word64.zero
    argumentCast := by rfl
    resultValue := .long Word64.one
    body
    resultCast := by rfl }, rfl, preservation⟩

/--
In the concrete model over a runtime that includes the constructor rules, the
call `lean_alloc_ctor(0, 1, 0)` of the source-stage `lean_io_result_mk_ok`
runs the allocation rule from `memory` to `allocatedMemory` and returns the
fresh block `memory.nextBlock` into the call's result temporary.
-/
theorem lp64_mkOkAllocation_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes :
      Runtime.ConstructorRuntimeLayer.Includes runtime program
        projectionIds)
    (functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime))
    {memory allocatedMemory : Memory.State}
    (allocation :
      Runtime.ConstructorAllocationMemory memory allocatedMemory
        0 1 0 0)
    (function : Clight.Function)
    (temporary : Clight.Ident)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps (clightModel program runtime) functionEntry
      (.calling (InitializationHeaderClight.allocCtorFundef
          LP64ClightContext.context)
        [.int 0, .int 1, .int 0]
        (.call (some temporary) function locals temps continuation) memory)
      [runtime.emptyTrace, runtime.emptyTrace]
      (.executing function .skip continuation locals
        (temps.set temporary (.pointer memory.nextBlock Offset.zero))
        allocatedMemory) :=
  .cons
    (.externalFunction
      (includes.call
        (.allocation (by decide) (by decide) (by decide) rfl (by rfl) rfl rfl
          allocation)))
    (.cons .returnState (.refl _))

/--
In the concrete model over a runtime that includes the constructor rules, the
call `lean_ctor_set(object, 0, value)` of the source-stage
`lean_io_result_mk_ok` on the object block `block` runs the setter rule, the
store of `value` into the first object field, from `memory` to
`storedMemory`.
-/
theorem lp64_mkOkSetter_steps
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes :
      Runtime.ConstructorRuntimeLayer.Includes runtime program
        projectionIds)
    (functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime))
    {memory storedMemory : Memory.State}
    {block : Block}
    {value : Value}
    (assignment :
      Memory.assign program.composites
        projectionIds.objectPointerType memory block
        (Runtime.Layout.constructorObjectFieldOffset 0) .full value
        storedMemory)
    (function : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps (clightModel program runtime) functionEntry
      (.calling (InitializationHeaderClight.ctorSetFundef
          LP64ClightContext.context)
        [.pointer block Offset.zero, .int 0, value]
        (.call none function locals temps continuation) memory)
      [runtime.emptyTrace, runtime.emptyTrace]
      (.executing function .skip continuation locals temps storedMemory) :=
  .cons
    (.externalFunction
      (includes.call
        (.setter (index := 0) (by decide) rfl (by rfl) rfl rfl assignment)))
    (.cons .returnState (.refl _))

/--
If the first object field of `block` (byte offset 8) is writable for an
8-byte store in `memory`, then the store of any `value` into that field
through the object pointer type, the assignment the `lean_ctor_set` rule
performs, has a result memory.
-/
theorem exists_mkOkSetterAssignment
    (composites : CompositeEnvironment)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {memory : Memory.State}
    {block : Block}
    (value : Value)
    (writable :
      memory.validAccess .int64 block (Int.ofNat (8 + 8 * 0)) .writable =
        true) :
    ∃ storedMemory,
      Memory.assign composites
        projectionIds.objectPointerType memory block
        (Runtime.Layout.constructorObjectFieldOffset 0) .full value
        storedMemory := by
  obtain ⟨storedMemory, store⟩ :=
    memory.store_exists_of_validAccess .int64 block
      (Int.ofNat (8 + 8 * 0)) value writable
  refine ⟨storedMemory, ?_⟩
  unfold Memory.assign
  simp only [Memory.assignLocation, Memory.State.storePointer_eq,
    ObjectHeaderIdentifiers.objectPointerType, accessMode]
  rw [Runtime.constructorObjectFieldOffset_intOfNat 0 (by decide)]
  exact store

/--
In the concrete model, the casts of the integer constants `0` and `1` from
`int` to `uint32_t` of the source-stage `lean_io_result_mk_ok` return the
same integers, in every memory.
-/
theorem lp64_mkOkIntegerCasts
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State) :
    (clightModel program runtime).cast
        ((clightModel program runtime).intValue 0)
        InitializationHeaderClight.signedIntType
        InitializationHeaderClight.uint32Type memory =
      some ((clightModel program runtime).intValue 0) ∧
    (clightModel program runtime).cast
        ((clightModel program runtime).intValue 1)
        InitializationHeaderClight.signedIntType
        InitializationHeaderClight.uint32Type memory =
      some ((clightModel program runtime).intValue 1) :=
  ⟨by rfl, by rfl⟩

/--
In the concrete model, the cast of a pointer value from the LP64 object
pointer type to itself returns the same pointer, in every memory.
-/
theorem lp64_objectPointerCast_pointer
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (block : Block)
    (offset : Offset)
    (memory : Memory.State) :
    (clightModel program runtime).cast (Value.pointer block offset)
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context)
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) memory =
      some (Value.pointer block offset) := by
  rfl

/--
In the concrete model, the cast of a 64-bit integer value (a boxed scalar
such as the result of `lean_box(0)`) from the LP64 object pointer type to
itself returns the same value, in every memory.
-/
theorem lp64_objectPointerCast_long
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (word : UInt64)
    (memory : Memory.State) :
    (clightModel program runtime).cast (Value.long word)
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context)
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) memory =
      some (Value.long word) := by
  rfl

/--
The store `r = tmp;` of the source-stage `lean_io_result_mk_ok` in the
concrete model. Suppose the local environment satisfies the local-allocation
invariant in the body memory `bodyMemory`, `identifier` is bound to `block`
at the LP64 object pointer type, and `lean_alloc_ctor(0, 1, 0)` moves
`bodyMemory` to `allocatedMemory`. Then the store of any `value` into
`block` from `allocatedMemory` has a result memory `savedMemory`; `block` is
not the fresh object block `bodyMemory.nextBlock`; the first object field of
the fresh object (byte offset 8) is still writable for an 8-byte store in
`savedMemory`; and the invariant holds in `savedMemory`.
-/
theorem lp64_mkOkSave
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {bodyMemory allocatedMemory : Memory.State}
    (invariant :
      Memory.LocalAllocationInvariant program.composites locals bodyMemory)
    (allocation :
      Runtime.ConstructorAllocationMemory bodyMemory
        allocatedMemory 0 1 0 0)
    {identifier : Clight.Ident}
    {block : Block}
    (lookup :
      locals identifier =
        some (block,
          InitializationHeaderClight.objectPointerType
            LP64ClightContext.context))
    (value : Value) :
    ∃ savedMemory,
      Memory.assign program.composites
          (InitializationHeaderClight.objectPointerType
            LP64ClightContext.context)
          allocatedMemory block Offset.zero .full value savedMemory ∧
        block ≠ bodyMemory.nextBlock ∧
        savedMemory.validAccess .int64 bodyMemory.nextBlock
            (Int.ofNat (8 + 8 * 0)) .writable = true ∧
        Memory.LocalAllocationInvariant program.composites locals
          savedMemory := by
  have allocatedInvariant :=
    invariant.ofPreservesExistingBlocks allocation.preservesExistingBlocks
  have writable :=
    allocatedInvariant.scalarWritable (chunk := .int64) lookup rfl
  obtain ⟨savedMemory, store⟩ :=
    allocatedMemory.store_exists_of_validAccess .int64 block 0 value writable
  have assignment :
      Memory.assign program.composites
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context)
        allocatedMemory block Offset.zero .full value savedMemory := by
    unfold Memory.assign
    exact store
  refine ⟨savedMemory, assignment,
    bodyMemory.validBlock_ne_nextBlock block (invariant.blockValid lookup),
    ?_, allocatedInvariant.assign assignment⟩
  rw [Memory.State.validAccess_store store]
  exact allocation.objectFieldWritable 0 (by decide)

/--
After the store of a pointer or 64-bit integer `value` into the block of a
local bound at the LP64 object pointer type, reading that local in the
concrete model returns `value`.
-/
def lp64_objectLocalReadOfAssign
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory savedMemory : Memory.State}
    {identifier : Clight.Ident}
    {block : Block}
    (lookup :
      locals identifier =
        some (block,
          InitializationHeaderClight.objectPointerType
            LP64ClightContext.context))
    {value : Value}
    (canonical :
      Scalar.CanonicalFor
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) value)
    (assignment :
      Memory.assign program.composites
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context)
        memory block Offset.zero .full value savedMemory) :
    Clight1.InternalExecution.LocalRead (clightModel program runtime) locals
      savedMemory identifier
      (InitializationHeaderClight.objectPointerType LP64ClightContext.context)
      value where
  block := block
  lookup := lookup
  dereference := Memory.assign_readback_of_canonical rfl canonical assignment

/--
A local read in the concrete model survives an assignment into a different
block.
-/
def localReadOfOtherAssign
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory assignedMemory : Memory.State}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : Value}
    (read :
      Clight1.InternalExecution.LocalRead (clightModel program runtime)
        locals memory identifier type value)
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (different : assignedBlock ≠ read.block)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    Clight1.InternalExecution.LocalRead (clightModel program runtime) locals
      assignedMemory identifier type value where
  block := read.block
  lookup := read.lookup
  dereference :=
    Memory.assign_preserves_other_dereference different assignment
      read.dereference

/--
At the LP64 identifiers of the initialization header, the parameter `a`
and the local `r` of `lean_io_result_mk_ok` are distinct.
-/
theorem lp64_mkOkParameter_ne_result
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate
        LP64ClightContext.context ids) :
    ids.mkOkParameter ≠ ids.mkOkResult := by
  have parameter :=
    (Option.some.inj certificate.mkOkParameterIdentifier_eq).symm
  have result := (Option.some.inj certificate.mkOkResultIdentifier_eq).symm
  rw [parameter, result]
  intro same
  exact (by decide : "a" ≠ "r")
    (LP64ClightContext.sourceIdentifier_injective same)

/--
The locals of the source-stage `lean_io_result_mk_ok` after `function_entry1`
at the LP64 identifiers of the initialization header: the parameter `a`
and the local `r` are bound at the LP64 object pointer type, and neither
`lean_alloc_ctor` nor `lean_ctor_set` is bound.
-/
theorem lp64_mkOkEntry_locals
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate
        LP64ClightContext.context ids)
    {arguments : List model.Value}
    {initialMemory bodyMemory : model.Memory}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    (entry :
      ClightSemantics.FunctionEntry1 model allocator
        (Clight1.InitializationHeader.mkOkFunction LP64ClightContext.context
          ids)
        arguments initialMemory locals temps bodyMemory) :
    (∃ block,
      locals ids.mkOkParameter =
        some (block,
          InitializationHeaderClight.objectPointerType
            LP64ClightContext.context)) ∧
      (∃ block,
        locals ids.mkOkResult =
          some (block,
            InitializationHeaderClight.objectPointerType
              LP64ClightContext.context)) ∧
      locals ids.allocCtor = none ∧ locals ids.ctorSet = none := by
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
  have resolved :
      ∀ {name : String} {identifier : Clight.Ident},
        LP64ClightContext.context.identifier name = some identifier →
          identifier = LP64ClightContext.sourceIdentifier name :=
    fun found => (Option.some.inj found).symm
  have absent :
      ∀ name : String, name ≠ "a" → name ≠ "r" →
        LP64ClightContext.sourceIdentifier name ∉
          ((Clight1.InitializationHeader.mkOkFunction
                LP64ClightContext.context ids).parameters ++
              (Clight1.InitializationHeader.mkOkFunction
                LP64ClightContext.context ids).variables).map Prod.fst := by
    intro name notParameter notLocal member
    rw [declarations] at member
    simp only [List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rw [resolved certificate.mkOkParameterIdentifier_eq,
      resolved certificate.mkOkResultIdentifier_eq] at member
    rcases member with same | same
    · exact notParameter (LP64ClightContext.sourceIdentifier_injective same)
    · exact notLocal (LP64ClightContext.sourceIdentifier_injective same)
  refine ⟨entry.localLookup ?_, entry.localLookup ?_, ?_, ?_⟩
  · rw [declarations]
    exact List.mem_cons_self
  · rw [declarations]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [resolved certificate.allocCtorIdentifier_eq]
    exact entry.localAbsent (absent _ (by decide) (by decide))
  · rw [resolved certificate.ctorSetIdentifier_eq]
    exact entry.localAbsent (absent _ (by decide) (by decide))

/--
After `function_entry1` of the source-stage `lean_io_result_mk_ok` at the
LP64 context with a pointer or 64-bit integer `argument`, reading the
parameter `a` in the concrete model returns `argument`.
-/
theorem lp64_mkOkArgumentRead_nonempty
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : InitializationHeaderClight.Identifiers}
    {argument : Value}
    (canonical :
      Scalar.CanonicalFor
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context) argument)
    {initialMemory bodyMemory : Memory.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Laws.Clight1FunctionEntry program runtime
        (Clight1.InitializationHeader.mkOkFunction LP64ClightContext.context
          ids)
        [argument] initialMemory locals temps bodyMemory) :
    Nonempty
      (Clight1.InternalExecution.LocalRead (clightModel program runtime)
        locals bodyMemory ids.mkOkParameter
        (InitializationHeaderClight.objectPointerType
          LP64ClightContext.context)
        argument) :=
  Laws.singletonParameterRead_nonempty entry rfl
    (fun assignment =>
      Memory.assign_readback_of_canonical rfl canonical assignment)

/--
A local read in the body memory of the concrete model survives
`lean_alloc_ctor(0, 1, 0)` and a following assignment into a block other than
the read's block, provided the local-allocation invariant holds in the body
memory.
-/
theorem localReadOfAllocationAndOtherAssign
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {bodyMemory allocatedMemory savedMemory : Memory.State}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : Value}
    (read :
      Clight1.InternalExecution.LocalRead (clightModel program runtime)
        locals bodyMemory identifier type value)
    (invariant :
      Memory.LocalAllocationInvariant program.composites locals bodyMemory)
    (allocation :
      Runtime.ConstructorAllocationMemory bodyMemory
        allocatedMemory 0 1 0 0)
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedValue : Value}
    (different : assignedBlock ≠ read.block)
    (assignment :
      Memory.assign composites assignedType allocatedMemory assignedBlock
        Offset.zero .full assignedValue savedMemory) :
    Nonempty
      (Clight1.InternalExecution.LocalRead (clightModel program runtime)
        locals savedMemory identifier type value) :=
  ⟨localReadOfOtherAssign
    (Laws.localReadOfPreservesExistingBlocks read
      allocation.preservesExistingBlocks (invariant.blockValid read.lookup))
    different assignment⟩

end CertiLean.EmitC.InitializationTerminalExecution

namespace CertiLean.EmitC.GeneratedMainSimulation

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
`lean_setup_args` resolves, in the adapted program, to the external function
`char ** lean_setup_args(int, char **)`.
-/
theorem GeneratedMainAllocationResources.setupArgumentsTargetInAdapter_calledFunction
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainAllocationResources data model allocator initialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    (resources.setupArgumentsTargetInAdapter globalLaws declarationSeparation
        classification temps memory).calledFunction =
      .external
        (ToClight.externalFunction context "lean_setup_args"
          (ToClight.externalSignature
            [EntryAdapter.signedIntType,
              GeneratedMain.argumentVectorType
                context.target.charSignedness]
            (GeneratedMain.argumentVectorType
              context.target.charSignedness)
            Clight.defaultCallingConvention))
        [EntryAdapter.signedIntType,
          GeneratedMain.argumentVectorType context.target.charSignedness]
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        Clight.defaultCallingConvention :=
  Program.AssembledFunctionDeclarationResolution.function_eq_of_linkage
    (adapter.originalFunctionDeclarationResolution
      (globalLaws.atMemory memory)
      (executable.setupArgumentsAssembledDeclaration_mem
        declarationSeparation))
    (by
      simp [EntryPointClight.setupArgumentsDeclaration,
        EntryPointClight.signedInt, EntryPointClight.argumentVector,
        EntryPointClight.charPointer, ToClight.ofType,
        ToClight.intType, ToClight.pointerType, ToClight.charType,
        EntryAdapter.signedIntType,
        GeneratedMain.argumentVectorType, Bind.bind, Except.bind,
        Pure.pure, Except.pure])
    (by
      simp [EntryPointClight.setupArgumentsDeclaration,
        EntryPointClight.argumentVector, EntryPointClight.charPointer,
        ToClight.ofType, ToClight.pointerType, ToClight.charType,
        GeneratedMain.argumentVectorType,
        Bind.bind, Except.bind, Pure.pure, Except.pure])

/--
`lean_io_mark_end_initialization` resolves, in the adapted program, to the
header's external function `void lean_io_mark_end_initialization(void)`.
-/
theorem GeneratedMainFunctionEntryResources.markEndInitializationTargetInAdapter_calledFunction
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainFunctionEntryResources data model allocator
        (model.longValue 0) initialMemory)
    (headerLaws :
      CompCertV318GeneratedMainHeaderLaws
        context header data.markFunctionIdentifier)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      CompCertV318FunctionClassificationLaws model)
    (setupResult moduleResult : model.Value)
    (memory : model.Memory) :
    (resources.markEndInitializationTargetInAdapter headerLaws globalLaws
        classification setupResult moduleResult memory).calledFunction =
      markEndInitializationFundef context :=
  rfl

open CertiLean.CompCert.V318.Concrete in
/--
In the concrete model, the memory after `argv = lean_setup_args(argc, argv);`
in generated `main`, entered from the initial memory of the program, preserves
the blocks of the initialized program: the entry allocates fresh automatics,
and the two parameter stores and that assignment write only the `argc` and
`argv` automatics.
-/
noncomputable def GeneratedMainFunctionEntryResources.programMemoryBaseline
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {resolvedRuntime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved resolvedRuntime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    {argvValue : Value}
    {initialMemory : Memory.State}
    (initialized :
      Concrete.Global.initialMemory program.input = some initialMemory)
    (resources :
      GeneratedMainFunctionEntryResources data (clightModel program runtime)
        (allocator program runtime) argvValue initialMemory)
    {setupResult : Value}
    {setupAssignmentMemory : Memory.State}
    (assignSetupResult :
      (clightModel program runtime).assign
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        resources.entryMemory resources.allocationResources.argvBlock
        Offset.zero .full setupResult setupAssignmentMemory) :
    Concrete.Global.ProgramMemoryBaseline program.input
      setupAssignmentMemory :=
  let frame :
      Concrete.Global.ProgramLocalFrameBaseline program runtime
        resources.allocationResources.locals
        resources.allocationResources.allocatedMemory := {
    initialMemory := initialMemory
    initialized := initialized
    preservation :=
      Memory.State.PreservesExistingBlocks.ofAllocateVariables program
        runtime resources.allocationResources.allocation
    localFresh := fun lookup valid =>
      Memory.allocateVariables_preexistingBlockDistinct program runtime
        resources.allocationResources.allocation valid lookup rfl }
  (((frame.assignLocal resources.allocationResources.argcLookup
        resources.argcAssignment).assignLocal
      resources.allocationResources.argvLookup
      resources.argvAssignment).assignLocal
    resources.allocationResources.argvLookup
    assignSetupResult).toProgramMemoryBaseline

end CertiLean.EmitC.GeneratedMainSimulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

/--
The fresh block of `lean_alloc_ctor(tag, objectFields, …)` carries the header
of a single-threaded object with reference count 1, tag `tag` and
`objectFields` object fields, and the block is freeable on its
`constructorBlockBytes objectFields usizeFields scalarBytes` bytes.
-/
theorem ConstructorAllocationMemory.constructorHeaderRelation
    {memory finalMemory : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields
        usizeFields scalarBytes) :
    ConstructorHeaderRelation ⟨.singleThreaded 1, tag, objectFields⟩
      objectFields usizeFields scalarBytes finalMemory memory.nextBlock where
  rcRead := by
    have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
    exact ⟨1, by rw [one_eq]; exact transition.referenceCountRead,
      (⟨by decide, by decide⟩ :
        CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1)⟩
  headerWordRead := transition.headerRead
  storage := .heap transition.rangePermission_nextBlock transition.sizeWordRead

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
The cell an imported module initializer returns under the
`importedInitializer` rule, `lean_alloc_ctor(0, 1, 0)` with object field
zero set to `lean_box(0)`, represents `IO.Result.ok (lean_box 0)`.
-/
theorem Result.ofImportedInitializer
    {ids : ProjectionHeaderClight.Identifiers}
    {memory allocatedMemory finalMemory : Memory.State}
    (allocation :
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0)
    (payload :
      allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
        some finalMemory) :
    Result ids (.pointer memory.nextBlock Offset.zero) finalMemory
      (.ok (.long 1)) := by
  have assignment :
      Memory.assign CompositeEnvironment.empty
        ids.objectPointerType
        allocatedMemory memory.nextBlock
        (Layout.constructorObjectFieldOffset 0) .full (.long 1)
        finalMemory := by
    unfold Memory.assign
    simp only [Memory.assignLocation, Memory.State.storePointer_eq, accessMode,
      ObjectHeaderIdentifiers.objectPointerType]
    rw [constructorObjectFieldOffset_intOfNat 0 (by decide)]
    exact payload
  have canonical :
      Scalar.CanonicalFor ids.objectPointerType
        (.long 1) := by
    simp [ObjectHeaderIdentifiers.objectPointerType, Scalar.CanonicalFor]
  have valid : finalMemory.validBlock memory.nextBlock := by
    have allocated := allocation.validBlock
    unfold Memory.State.validBlock at allocated ⊢
    rw [Memory.State.nextBlock_store payload]
    exact allocated
  refine ⟨memory.nextBlock, Offset.zero, rfl, valid, ?_, ?_, canonical⟩
  · have tagOffset :
        Offset.add Offset.zero Runtime.Layout.packedHeaderOffset =
          Layout.packedHeaderOffset := by
      decide
    rw [tagOffset]
    exact objectFieldAssignment_preserves_tagRead (by decide)
      assignment (allocation.tagRead (by decide))
  · have payloadOffset :
        Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset =
          Layout.constructorObjectFieldOffset 0 := by
      decide
    rw [payloadOffset]
    exact objectFieldAssignment_readback canonical assignment

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.InitializationSimulation
open CertiLean.EmitC.InitializationRemainderExecution

/--
The runtime initializer Lean 4.35 selects for a module, `lean_initialize` or
`lean_initialize_runtime_module`, is a rule of the generated-main layer.
-/
theorem call_runtimeInitialization
    {base : Runtime.Interface}
    (context : ToClight.Context)
    (layer : GeneratedMain.Layer base)
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (memory : Memory.State) :
    GeneratedMain.Call base context layer
      (runtimeInitializationExternal context
        (Initialization.runtimeInitializationFunction moduleName environment))
      [] memory base.emptyTrace .undefined memory := by
  unfold Initialization.runtimeInitializationFunction
  split
  · exact .initialize memory
  · exact .initializeRuntimeModule memory

/--
The runtime-initializer call of a module initializer in the configured
runtime: from any memory, the call returns with the memory unchanged. Target
resolution and the callee's execution are derived.
-/
noncomputable def Config.runtimeInitialization
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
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
    {shape : PhaseBodyShape occurrence}
    (adapter : EntryAdapter.Certificate executable)
    (programInput_eq : program.input = adapter.program)
    {allocator :
      ClightSemantics.LocalAllocator
        (clightModel program (configuration.runtime context))}
    {allocationInitialMemory : Memory.State}
    (allocation :
      InitializationAllocationResources data
        (clightModel program (configuration.runtime context)) allocator
        allocationInitialMemory)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (configuration.runtime context)))
    (memory : Memory.State) :
    RuntimeInitializationExecutionResources data shape
      (clightModel program (configuration.runtime context))
      allocation.locals temps memory :=
  let globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program (configuration.runtime context))
        adapter.program :=
    programInput_eq ▸
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program (configuration.runtime context)
  RuntimeInitializationExecutionResources.inAdapter adapter allocation
    globalLaws declarationSeparation
    (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
      program (configuration.runtime context))
    temps memory memory [base.emptyTrace, base.emptyTrace] (by
      intro functionEntry caller continuation
      rw [(data.runtimeInitialization shape).targetInAdapter_calledFunction
        adapter allocation globalLaws declarationSeparation
        (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
          program (configuration.runtime context))
        temps memory]
      exact
        .cons
          (.externalFunction
            (GeneratedMain.call_external
              (call_runtimeInitialization context configuration.layer
                moduleName resolved.environment memory)))
          (.cons .returnState (.refl _)))

/--
The initialization prefix of generated `main` in the configured runtime, from
the execution `initializer` of the module initializer: `lean_setup_args(0, 0)`
returns the null vector `argv` with the memory unchanged, and
`lean_io_mark_end_initialization()` returns with the memory unchanged. The
remaining premises are the stores of the two results into `argv` and `res`.
-/
noncomputable def Config.initializationPrefix
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {mainData :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {ids : InitializationHeaderClight.Identifiers}
    (programInput_eq : program.input = adapter.program)
    {initialMemory : Memory.State}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources mainData
        (clightModel program (configuration.runtime context))
        (allocator program (configuration.runtime context)) (.long 0)
        initialMemory)
    (initializerHeader :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    (headerLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainHeaderLaws
        context header mainData.markFunctionIdentifier)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (configuration.runtime context)))
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (configuration.runtime context))}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory : Memory.State}
    (setupAssignmentMemory moduleCallMemory moduleAssignmentMemory :
      Memory.State)
    (initializer :
      InitializerBodyExecutionResources okZero ids
        (clightModel program (configuration.runtime context))
        (ClightSemantics.functionEntry1
          (clightModel program (configuration.runtime context))
          (allocator program (configuration.runtime context)))
        (allocator program (configuration.runtime context))
        setupAssignmentMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        moduleCallMemory)
    (setupResultCasted :
      ClightSemantics.CastedValue
        (clightModel program (configuration.runtime context))
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        (.long 0))
    (assignSetupResult :
      (clightModel program (configuration.runtime context)).assign
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        resources.entryMemory resources.allocationResources.argvBlock
        Offset.zero .full (.long 0) setupAssignmentMemory)
    (moduleResultCasted :
      ClightSemantics.CastedValue
        (clightModel program (configuration.runtime context))
        (GeneratedMain.objectPointerType context)
        initializer.remainder.terminal.returnedValue)
    (assignModuleResult :
      (clightModel program (configuration.runtime context)).assign
        (GeneratedMain.objectPointerType context)
        moduleCallMemory resources.allocationResources.resultBlock
        Offset.zero .full initializer.remainder.terminal.returnedValue
        moduleAssignmentMemory) :
    GeneratedMainSimulation.InitializationPrefixExecutionResources
      mainData (clightModel program (configuration.runtime context))
      (ClightSemantics.functionEntry1
        (clightModel program (configuration.runtime context))
        (allocator program (configuration.runtime context)))
      adapter.occurrence.loweredFunction.function continuation
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps
        (clightModel program (configuration.runtime context))
        adapter.occurrence.loweredFunction.function.temporaries)
      resources.entryMemory :=
  let globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program (configuration.runtime context))
        adapter.program :=
    programInput_eq ▸
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program (configuration.runtime context)
  let classification :=
    CertiLean.CompCert.V318.Concrete.Laws.functionClassification
      program (configuration.runtime context)
  initializationPrefixWithSelectedModuleInAdapter resources
    initializerHeader headerLaws globalLaws declarationSeparation
    classification
    (CertiLean.CompCert.V318.Concrete.Laws.generatedMainParameters
      program (configuration.runtime context))
    continuation resources.entryMemory setupAssignmentMemory
    moduleCallMemory moduleAssignmentMemory moduleAssignmentMemory
    initializer (.long 0) [base.emptyTrace, base.emptyTrace]
    [base.emptyTrace, base.emptyTrace]
    (by
      rw [show
          (resources.setupArgumentsTargetInAdapter globalLaws
            declarationSeparation classification).calledFunction = _ from
          resources.allocationResources.setupArgumentsTargetInAdapter_calledFunction
            globalLaws declarationSeparation classification
            (ClightSemantics.createUndefinedTemps
              (clightModel program (configuration.runtime context))
              adapter.occurrence.loweredFunction.function.temporaries)
            resources.entryMemory]
      exact
        .cons
          (.externalFunction
            (GeneratedMain.call_external
              (.setupArguments resources.entryMemory)))
          (.cons .returnState (.refl _)))
    setupResultCasted assignSetupResult moduleResultCasted
    assignModuleResult
    (by
      erw [resources.markEndInitializationTargetInAdapter_calledFunction]
      exact
        .cons
          (.externalFunction
            (GeneratedMain.call_external
              (.markEndInitialization moduleAssignmentMemory)))
          (.cons .returnState (.refl _)))

/--
The entry of a module initializer in the concrete model of the configured
LP64 runtime: the concrete allocator allocates the initializer's two locals
from `callMemory`.
-/
noncomputable def Config.lp64_initializerEntry
    {base : Runtime.Interface}
    (configuration : Config base)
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (callMemory : Memory.State) :
    InitializationFunctionEntryResources data
      (clightModel program (configuration.runtime LP64ClightContext.context))
      (allocator program (configuration.runtime LP64ClightContext.context)) callMemory :=
  InitializationFunctionEntryResources.ofMemoryLaws data _ _ callMemory
    LP64ClightContext.sourceIdentifiersInjective
    (CertiLean.CompCert.V318.Concrete.Laws.functionEntry program
      (configuration.runtime LP64ClightContext.context))

/--
The entry of a module initializer leaves every block valid in `callMemory`
unchanged: the two locals are fresh blocks, and `builtin = 1` stores into one
of them.
-/
theorem Config.lp64_initializerEntry_agreesAt
    {base : Runtime.Interface}
    (configuration : Config base)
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {callMemory : Memory.State}
    {block : Block}
    (valid : callMemory.validBlock block) :
    callMemory.AgreesAt
      (configuration.lp64_initializerEntry program data callMemory).entryMemory
      block := by
  let entry := configuration.lp64_initializerEntry program data callMemory
  have preserved :=
    (Memory.State.PreservesExistingBlocks.ofAllocateVariables program
      (configuration.runtime LP64ClightContext.context)
      entry.allocationResources.allocation).agrees block valid
  have distinct : block ≠ entry.allocationResources.builtinBlock :=
    (Memory.allocateVariables_preexistingBlockDistinct program
      (configuration.runtime LP64ClightContext.context)
      entry.allocationResources.allocation valid
      entry.allocationResources.builtinLookup).symm
  exact preserved.trans
    (Memory.assignLocation_agreesAt_of_ne distinct entry.builtinAssignment)

/--
The module's initialization flag resolves, from the locals of
`Config.lp64_initializerEntry`, to its global block in the adapted program.
-/
noncomputable def Config.lp64_flagResolution
    {base : Runtime.Interface}
    (configuration : Config base)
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (callMemory : Memory.State) :
    LeanObjectTagClight.GlobalVariableResolution
      (clightModel program (configuration.runtime LP64ClightContext.context))
      (configuration.lp64_initializerEntry program data
        callMemory).allocationResources.locals
      occurrence.flag.loweringData.identifier
      occurrence.flag.loweringData.globalDefinition :=
  let variableLaws :
      LeanObjectTagClight.ProgramGlobalVariableEnvironmentLaws
        (clightModel program (configuration.runtime LP64ClightContext.context))
        adapter.program :=
    programInput_eq ▸
      CertiLean.CompCert.V318.Concrete.Laws.globalVariableEnvironment
        program (configuration.runtime LP64ClightContext.context)
  occurrence.flag.resolveInAdapter adapter
    (configuration.lp64_initializerEntry program data
      callMemory).allocationResources
    variableLaws

/--
In a memory `callMemory` that preserves the blocks of the initialized program,
the module initializer's flag block is valid, its `_Bool` cell holds `0`, and
storing `1` into that cell succeeds in the memory after the initializer's
entry: the flag global is neither volatile nor read-only, and
`LP64ClightContext.context` lowers its initializer `0` to the single byte `0`.
-/
theorem Config.lp64_flagResolution_of_programMemoryBaseline
    {base : Runtime.Interface}
    (configuration : Config base)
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
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {callMemory : Memory.State}
    (baseline : Global.ProgramMemoryBaseline program.input callMemory) :
    callMemory.validBlock
        (configuration.lp64_flagResolution program adapter programInput_eq
          data callMemory).block ∧
      callMemory.load .bool
          (configuration.lp64_flagResolution program adapter programInput_eq
            data callMemory).block 0 =
        some (.int 0) ∧
      ∃ flagMemory,
        (configuration.lp64_initializerEntry program data
            callMemory).entryMemory.store .bool
          (configuration.lp64_flagResolution program adapter programInput_eq
            data callMemory).block 0 (.int 1) =
          some flagMemory := by
  have initializers_eq :
      occurrence.flag.loweringData.initializers = [.int8 0] :=
    Option.some.inj
      (occurrence.flag.loweringData.initializer_eq.symm.trans rfl)
  have member :
      (occurrence.flag.loweringData.identifier,
          .variable occurrence.flag.loweringData.globalDefinition) ∈
        program.input.definitions := by
    rw [programInput_eq,
      ← occurrence.flag.loweringData.loweredDefinition_eq_globalDefinition]
    exact adapter.originalDefinition_mem occurrence.flag.definitionMember
  have namesNodup :
      (program.input.definitions.map Prod.fst).Nodup := by
    rw [programInput_eq]
    exact adapter.definitionNamesNodup
  obtain ⟨block, symbol, valid, load, writable⟩ :=
    baseline.load_bool_zero occurrence.flag.loweringData.identifier
      occurrence.flag.loweringData.globalDefinition initializers_eq rfl rfl
      namesNodup member
  have block_eq :
      (configuration.lp64_flagResolution program adapter programInput_eq
        data callMemory).block = block :=
    Option.some.inj
      ((configuration.lp64_flagResolution program adapter programInput_eq
        data callMemory).symbol.symm.trans symbol)
  rw [block_eq]
  have entryWritable :=
    ((configuration.lp64_initializerEntry_agreesAt program data
      valid).validAccess .bool 0 .writable).symm.trans writable
  exact
    ⟨valid, load,
      Memory.State.store_exists_of_validAccess _ .bool block 0 (.int 1)
        entryWritable⟩

/--
The execution resources of a module initializer called in `callMemory`, in
the concrete model of the configured LP64 runtime. The entry, the flag and
its resolution, the flag read and write, and the runtime-initializer call are
derived. The premises: the flag's block is valid in `callMemory` and its
`_Bool` cell holds `0` there; storing `1` into that cell in the entry memory
gives `flagMemory` (`Memory.State.store_exists_of_validAccess` gives it from
a writable cell, and `Config.lp64_initializerEntry_agreesAt` carries
writability from `callMemory`); and the generated remainder executes from
`flagMemory`.
-/
noncomputable def Config.lp64_initializerBody
    {base : Runtime.Interface}
    (configuration : Config base)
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {ids : InitializationHeaderClight.Identifiers}
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (callMemory : Memory.State)
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (configuration.runtime LP64ClightContext.context))}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : Memory.State}
    {flagMemory : Memory.State}
    (flagValid :
      callMemory.validBlock
        (configuration.lp64_flagResolution program adapter programInput_eq
          data callMemory).block)
    (flagLoad :
      callMemory.load .bool
        (configuration.lp64_flagResolution program adapter programInput_eq
          data callMemory).block 0 =
        some (.int 0))
    (flagStore :
      (configuration.lp64_initializerEntry program data
          callMemory).entryMemory.store .bool
        (configuration.lp64_flagResolution program adapter programInput_eq
          data callMemory).block 0 (.int 1) =
        some flagMemory)
    (remainder :
      PhaseBodyRemainderExecutionResources okZero ids
        (clightModel program (configuration.runtime LP64ClightContext.context))
        (ClightSemantics.functionEntry1
          (clightModel program (configuration.runtime LP64ClightContext.context))
          (allocator program (configuration.runtime LP64ClightContext.context)))
        (allocator program (configuration.runtime LP64ClightContext.context))
        (configuration.lp64_initializerEntry program data
          callMemory).allocationResources
        (ClightSemantics.createUndefinedTemps
          (clightModel program (configuration.runtime LP64ClightContext.context))
          occurrence.loweredFunction.function.temporaries)
        afterImportedTemps afterLocalTemps flagMemory
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        finalMemory) :
    InitializerBodyExecutionResources okZero ids
      (clightModel program (configuration.runtime LP64ClightContext.context))
      (ClightSemantics.functionEntry1
        (clightModel program (configuration.runtime LP64ClightContext.context))
        (allocator program (configuration.runtime LP64ClightContext.context)))
      (allocator program (configuration.runtime LP64ClightContext.context))
      callMemory afterImportedTemps afterLocalTemps afterImportedMemory
      afterLocalMemory terminalBoxMemory terminalSecondMemory finalMemory where
  entry := configuration.lp64_initializerEntry program data callMemory
  flag := occurrence.flag
  flagResolution :=
    configuration.lp64_flagResolution program adapter programInput_eq data
      callMemory
  flagRead :=
    .ofLoad <|
      ((configuration.lp64_initializerEntry_agreesAt program data
        flagValid).load .bool 0).symm.trans flagLoad
  flagWrite := .ofStore flagStore
  runtimeInitialization :=
    configuration.runtimeInitialization program adapter programInput_eq
      (configuration.lp64_initializerEntry program data
        callMemory).allocationResources
      declarationSeparation
      (ClightSemantics.createUndefinedTemps
        (clightModel program (configuration.runtime LP64ClightContext.context))
        occurrence.loweredFunction.function.temporaries)
      flagMemory
  remainder := remainder

/--
The result memory of an imported module initializer exists from every
memory: `lean_alloc_ctor(0, 1, 0)` allocates the `IO.Result.ok` cell, whose
field at byte offset 8 is writable for the store of `lean_box(0)`.
-/
theorem exists_importedInitializerMemory (memory : Memory.State) :
    ∃ allocatedMemory finalMemory,
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0 ∧
        allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
          some finalMemory := by
  obtain ⟨allocatedMemory, allocation⟩ :=
    ConstructorAllocationMemory.exists_transition memory 0 1 0 0
  obtain ⟨finalMemory, payload⟩ :=
    allocatedMemory.store_exists_of_validAccess .int64 memory.nextBlock 8
      (.long 1) (allocation.objectFieldWritable 0 (by decide))
  exact ⟨allocatedMemory, finalMemory, allocation, payload⟩

/--
The assignment `res = name(builtin);` at the head of one imported initializer
group, in the configured runtime: the callee resolves to the header's
declaration of `name` and runs the `importedInitializer` rule, which returns
the fresh `IO.Result.ok ()` cell. The premises: the header is built with
`name` among its imported initializers; `name` starts with `initialize_`;
the `builtin` cell holds `1` in `memory`; the callee's result memory
(`exists_importedInitializerMemory` gives it); and the store of the result
pointer into `res`.
-/
noncomputable def Config.importedAssignment
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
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
    (shape : ImportedAssignmentLoweringData data lowering)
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
    (temps :
      ClightSemantics.TempEnvironment
        (clightModel program (configuration.runtime context)))
    {memory allocatedMemory callMemory finalMemory : Memory.State}
    (builtinLoad :
      memory.load .int8Unsigned allocation.builtinBlock 0 = some (.int 1))
    (resultAllocation :
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0)
    (payload :
      allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
        some callMemory)
    (resultStore :
      callMemory.store .int64 allocation.resultBlock 0
          (.pointer memory.nextBlock Offset.zero) =
        some finalMemory) :
    ImportedAssignmentExecutionResources data lowering shape
      (clightModel program (configuration.runtime context))
      allocation.locals temps memory callMemory finalMemory :=
  let globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program (configuration.runtime context))
        adapter.program :=
    programInput_eq ▸
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program (configuration.runtime context)
  {
    target :=
      shape.targetInAdapter adapter headerBuilt member initializer allocation
        globalLaws
        (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
          program (configuration.runtime context))
        temps memory
    builtinValue := .int 1
    builtinArgument := .int 1
    resultValue := .pointer memory.nextBlock Offset.zero
    convertedResult := .pointer memory.nextBlock Offset.zero
    calleeTraces := [base.emptyTrace, base.emptyTrace]
    resultBlock := allocation.resultBlock
    resultOffset := Offset.zero
    resultBitfield := .full
    evaluateBuiltin := .lvalue (.local allocation.builtinLookup) builtinLoad
    castBuiltin := by
      simp [clightModel, Scalar.cast, classifyCast,
        ScalarClight.uint8Type]
      decide
    executeCallee := fun _ _ _ =>
      .cons
        (.externalFunction
          (GeneratedMain.call_external
            (.importedInitializer initializer resultAllocation payload)))
        (.cons .returnState (.refl _))
    evaluateResult := .local allocation.resultLookup
    castResult := by
      simp [clightModel, Scalar.cast, classifyCast,
        GeneratedMain.resultExpression, Clight.Expr.typeOf,
        GeneratedMain.objectPointerType, ToClight.pointerType]
    assignResult := resultStore
  }

/--
The guard `if (lean_io_result_is_error(res)) return res;` of one imported
initializer group, in the configured runtime, on an `IO.Result.ok` result:
the callee resolves to the header's `lean_io_result_is_error` and runs the
`resultIsError_ok` rule, so the condition is false and memory is unchanged.
The premises: `res` holds `result` in `memory`, and `result` represents an
`IO.Result.ok` there.
-/
noncomputable def Config.importedGuard
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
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
    (shape : ImportedGuardLoweringData data lowering)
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
    {memory : Memory.State}
    {result payload : Value}
    (resultLoad :
      memory.load .int64 allocation.resultBlock 0 = some result)
    (representation :
      Representation.Result configuration.ids result memory (.ok payload)) :
    ImportedGuardExecutionResources data lowering shape
      (clightModel program (configuration.runtime context))
      allocation.locals temps memory memory :=
  let globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program (configuration.runtime context))
        adapter.program :=
    programInput_eq ▸
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program (configuration.runtime context)
  {
    target :=
      shape.targetInAdapter adapter headerBuilt allocation globalLaws
        (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
          program (configuration.runtime context))
        temps memory
    argumentValue := result
    conditionValue := .int Word32.zero
    calleeTraces := [base.emptyTrace, base.emptyTrace]
    evaluateArgument := .lvalue (.local allocation.resultLookup) resultLoad
    castArgument := by
      obtain ⟨block, offset, rfl, -⟩ := representation
      simp [clightModel, Scalar.cast, classifyCast,
        GeneratedMain.resultExpression, Clight.Expr.typeOf,
        GeneratedMain.objectPointerType, ToClight.pointerType]
    executeCallee := fun _ _ _ =>
      .cons
        (.externalFunction
          (GeneratedMain.call_external (.resultIsError_ok representation)))
        (.cons .returnState (.refl _))
    conditionFalse := by
      simp [clightModel, Scalar.boolValue, EmitC.ScalarClight.boolType, classifyBool,
        typeConversion]
  }

/--
The guard of an imported initializer group right after its assignment
`res = name(builtin);` in the configured runtime, from the memory that
`Config.importedAssignment` leaves under the same premises: the returned cell
represents `IO.Result.ok (lean_box 0)`
(`Representation.Result.ofImportedInitializer`) and the store into `res`
keeps it, so `Config.importedGuard` takes the success branch. The further
premise: the `res` cell is valid in the memory before the call, so it is not
the fresh result cell.
-/
noncomputable def Config.importedGuardAfterAssignment
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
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
    (shape : ImportedGuardLoweringData data lowering)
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
    {memory allocatedMemory callMemory finalMemory : Memory.State}
    (resultValid : memory.validBlock allocation.resultBlock)
    (resultAllocation :
      ConstructorAllocationMemory memory allocatedMemory 0 1 0 0)
    (payload :
      allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
        some callMemory)
    (resultStore :
      callMemory.store .int64 allocation.resultBlock 0
          (.pointer memory.nextBlock Offset.zero) =
        some finalMemory) :
    ImportedGuardExecutionResources data lowering shape
      (clightModel program (configuration.runtime context))
      allocation.locals temps finalMemory finalMemory :=
  configuration.importedGuard program shape adapter programInput_eq
    headerBuilt allocation temps
    (result := .pointer memory.nextBlock Offset.zero)
    (payload := .long 1)
    (by
      rw [Memory.State.load_store_same resultStore,
        Memory.decode_encode_of_canonical
          (type := configuration.ids.objectPointerType)
          (value := .pointer memory.nextBlock Offset.zero) rfl
          (by
            simp [ObjectHeaderIdentifiers.objectPointerType,
              Scalar.CanonicalFor])])
    (by
      have fresh :=
        Representation.Result.ofImportedInitializer (ids := configuration.ids)
          resultAllocation payload
      refine fresh.ofAgreesAt
        (Memory.State.store_agreesAt_of_ne
          (Memory.State.validBlock_ne_nextBlock memory _ resultValid).symm
          resultStore) ?_
      obtain ⟨_, _, result_eq, valid, -⟩ := fresh
      cases result_eq
      unfold Memory.State.validBlock at valid ⊢
      rw [Memory.State.nextBlock_store resultStore]
      exact valid)

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration
