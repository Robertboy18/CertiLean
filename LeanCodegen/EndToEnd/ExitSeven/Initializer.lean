/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Constant

/-!
# The local statements of `ExitSeven`'s module initializer

The module initializer `initialize_leanCodegen_LeanCodegen_EndToEnd_ExitSeven_Source` of
`ExitSeven` runs, after its imports,
the two local statements of the boxed constant `main._boxed_const_1`:

```c
lp_leanCodegen_main___boxed__const__1 = _init_lp_leanCodegen_main___boxed__const__1();
lean_mark_persistent(lp_leanCodegen_main___boxed__const__1);
```

This module proves their Clight steps over `clightModel adaptedProgram runtimeInterface`:

* `boxedInit_lookup`, `boxUInt32_lookup`, `markPersistent_lookup`: the assembled program's
  definitions by name;
* `boxedInit_run`: the call of `_init_lp_leanCodegen_main___boxed__const__1` runs its body
  `lean_box_uint32(7)` and returns the tagged word of `7`;
* `initializerLocalStatements_steps`: the call, the store into the global (permission from
  `boxedConstant_writable_of_programMemoryBaseline`) and `lean_mark_persistent` on the scalar
  (`markPersistent_external`);
* `initializerBody_nonempty`: imports, these local statements and the terminal compose into a
  concrete `InitializerBodyExecutionResources` for `ExitSeven` from any memory satisfying the
  program memory baseline; the `localStatements` field is built here from
  `initializerLocalStatements_steps`.
-/

open LeanCodegen LeanCodegen.EndToEnd LeanCodegen.EndToEnd.ExitSeven LeanCodegen.CompCert.V318
  LeanCodegen.EmitC

namespace LeanCodegen.EndToEnd.ExitSeven

noncomputable section

/-- The Clight type of a Lean object pointer in `ExitSeven`'s program. -/
def boxedObjectType : Clight.CType := GeneratedMain.objectPointerType clightContext
/-- The Clight type `uint32_t` of the unboxed constant. -/
def boxedUInt32Type : Clight.CType := InitializationHeaderClight.uint32Type
/-- The Clight name of the constant's initializer
`_init_lp_leanCodegen_main___boxed__const__1`. -/
def boxedInitIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "_init_lp_leanCodegen_main___boxed__const__1"
/-- The initializer's local `x_1`, holding the unboxed `7`. -/
def boxedInitValueLocal : Clight.Ident := LP64ClightContext.sourceIdentifier "v___x_1_"
/-- The initializer's local `x_2`, holding the boxed result. -/
def boxedInitResultLocal : Clight.Ident := LP64ClightContext.sourceIdentifier "v___x_2_"
/-- The Clight name of `lean_box_uint32`. -/
def boxUInt32Identifier : Clight.Ident := LP64ClightContext.sourceIdentifier "lean_box_uint32"
/-- The Clight name of `lean_mark_persistent`. -/
def markPersistentIdentifier : Clight.Ident := LP64ClightContext.sourceIdentifier "lean_mark_persistent"
/-- The initializer's only temporary, the result of `lean_box_uint32`. -/
def boxedInitTemporary : Clight.Ident := LP64ClightContext.freshIdentifier 0

/-- The Clight function `_init_lp_leanCodegen_main___boxed__const__1` of the assembled
program: `x_1 = 7; x_2 = lean_box_uint32(x_1); return x_2;`. -/
def boxedInitFunction : Clight.Function where
  returnType := boxedObjectType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := [(boxedInitValueLocal, boxedUInt32Type), (boxedInitResultLocal, boxedObjectType)]
  temporaries := [(boxedInitTemporary, boxedObjectType)]
  body :=
    .label (LP64ClightContext.sourceIdentifier "_start")
      (.sequence
        (.sequence .skip
          (.assign (.variable boxedInitValueLocal boxedUInt32Type) (.constInt 7 (.int .i32 .signed Clight.noAttr))))
        (.sequence
          (.sequence
            (.sequence .skip
              (.call (some boxedInitTemporary)
                (.variable boxUInt32Identifier
                  (.function [boxedUInt32Type] boxedObjectType Clight.defaultCallingConvention))
                [.variable boxedInitValueLocal boxedUInt32Type]))
            (.assign (.variable boxedInitResultLocal boxedObjectType) (.tempVariable boxedInitTemporary boxedObjectType)))
          (.sequence .skip (.return (some (.variable boxedInitResultLocal boxedObjectType))))))

/-- The assembled program defines the constant's initializer as `boxedInitFunction`; the
kernel evaluates the lookup by name. -/
theorem boxedInit_lookup :
    executable.assembled.program.definitions.lookup boxedInitIdentifier =
      some (.function (.internal boxedInitFunction)) := by
  kernel_rfl

/-- The assembled program declares `lean_box_uint32` as the scalar-boxing external for
`uint32_t`. -/
theorem boxUInt32_lookup :
    executable.assembled.program.definitions.lookup boxUInt32Identifier =
      some (.function (.external (ScalarBoxing.boxExternal LP64ClightContext.context .uint32)
        [boxedUInt32Type] boxedObjectType Clight.defaultCallingConvention)) := by
  kernel_rfl

/-- The assembled program declares `lean_mark_persistent` as the generated-main external. -/
theorem markPersistent_lookup :
    executable.assembled.program.definitions.lookup markPersistentIdentifier =
      some (.function (.external (Concrete.Runtime.GeneratedMain.markPersistentExternal LP64ClightContext.context)
        [boxedObjectType] .void Clight.defaultCallingConvention)) := by
  kernel_rfl

/-- The Clight statement `lp_leanCodegen_main___boxed__const__1 = _init_...();` with the
call result in the temporary `tmp`. -/
def boxedConstantAssignment (tmp : Clight.Ident) : Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some tmp) (.variable boxedInitIdentifier (.function [] boxedObjectType Clight.defaultCallingConvention)) []))
    (.assign (.variable boxedConstantIdentifier boxedObjectType) (.tempVariable tmp boxedObjectType))
/-- The Clight statement `lean_mark_persistent(lp_leanCodegen_main___boxed__const__1);`. -/
def boxedConstantPersist : Clight.Statement :=
  .sequence .skip
    (.call none (.variable markPersistentIdentifier (.function [boxedObjectType] .void Clight.defaultCallingConvention))
      [.variable boxedConstantIdentifier boxedObjectType])

/-- The lowering state after `boxedConstantAssignment`: one fresh temporary allocated. -/
def afterBoxedConstantAssignment (st : ToClight.State) : ToClight.State :=
  { st with
    nextFresh := st.nextFresh + 1
    temporaries := (LP64ClightContext.freshIdentifier st.nextFresh, boxedObjectType) :: st.temporaries }

/-- `ToClight` lowers the initializer's direct-initialize statement of the boxed constant to
`boxedConstantAssignment`, allocating one temporary. -/
theorem boxedConstantAssignment_lowering (st : ToClight.State) :
    (ToClight.lowerStatement clightContext
        (InitializationClight.directInitialize "lp_leanCodegen_main___boxed__const__1"
          InitializationClight.objectPointer
          "_init_lp_leanCodegen_main___boxed__const__1").toSurface).run st =
      .ok (boxedConstantAssignment (LP64ClightContext.freshIdentifier st.nextFresh),
        afterBoxedConstantAssignment st) := by
  have pointerType :
      ToClight.ofType clightContext InitializationClight.objectPointer = .ok boxedObjectType := by
    simp [boxedObjectType, InitializationClight.objectPointer, Surface.CType.leanObjectPointer,
      ToClight.ofType, ToClight.pointerType, GeneratedMain.objectPointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  exact ToClight.lower_assignment_call_no_setup clightContext st st st st (afterBoxedConstantAssignment st)
    _ _ [] _ (.variable (.variable boxedConstantIdentifier boxedObjectType))
    (.variable boxedInitIdentifier (.function [] boxedObjectType Clight.defaultCallingConvention)) [] boxedObjectType
    (LP64ClightContext.freshIdentifier st.nextFresh) (by intro equality; cases equality)
    (ToClight.lower_global_lvalue clightContext st _ _ _ _ rfl pointerType)
    (ToClight.lower_global_expression clightContext st _ _ boxedInitIdentifier
      (.function [] boxedObjectType Clight.defaultCallingConvention) rfl (by
      simp [boxedObjectType, InitializationClight.objectPointer, Surface.CType.leanObjectPointer,
        Surface.CType.decayArgument,
        ToClight.ofType, ToClight.ofTypes, ToClight.pointerType, GeneratedMain.objectPointerType,
        Pure.pure, Except.pure, Bind.bind, Except.bind]))
    (by rw [ToClight.lowerExprList]; rfl) pointerType rfl

/-- `ToClight` lowers the initializer's mark-persistent statement of the boxed constant to
`boxedConstantPersist`. -/
theorem boxedConstantPersist_lowering (st : ToClight.State) :
    (ToClight.lowerStatement clightContext
        (InitializationClight.markPersistent
          "lp_leanCodegen_main___boxed__const__1").toSurface).run st =
      .ok (boxedConstantPersist, st) :=
  SemanticBridge.lower_void_call clightContext st st st _ _ _ _
    (ToClight.lower_global_expression clightContext st _ _ markPersistentIdentifier
      (.function [boxedObjectType] .void Clight.defaultCallingConvention) rfl (by
      simp [boxedObjectType, InitializationClight.objectPointer, Surface.CType.leanObjectPointer,
        Surface.Expr.typeOf, Surface.CType.decayArgument, InitializationClight.global,
        ToClight.ofType, ToClight.ofTypes, ToClight.pointerType, GeneratedMain.objectPointerType,
        Pure.pure, Except.pure, Bind.bind, Except.bind]))
    (by
      have head :=
        ToClight.lower_global_expression clightContext st
          "lp_leanCodegen_main___boxed__const__1" InitializationClight.objectPointer
          boxedConstantIdentifier boxedObjectType rfl
          (by
            simp [boxedObjectType, InitializationClight.objectPointer, Surface.CType.leanObjectPointer,
              ToClight.ofType, ToClight.pointerType, GeneratedMain.objectPointerType,
              Pure.pure, Except.pure, Bind.bind, Except.bind])
      rw [ToClight.lowerExprList, StateT.run_bind]
      erw [head]
      simp [ToClight.lowerExprList, Bind.bind, Pure.pure, Except.bind, Except.pure,
        StateT.bind, StateT.pure, StateT.run]
      rfl)

open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/-- The (empty) traces of a run of `boxedInitFunction`. -/
def boxedInitTraces : List (clightModel adaptedProgram runtimeInterface).Trace :=
  List.replicate 21 (clightModel adaptedProgram runtimeInterface).emptyTrace

/-- From any memory, a call of `boxedInitFunction` runs to its return with the tagged word of
`7` in the caller's result temporary, emitting no event, and the final memory preserves every
existing block. -/
theorem boxedInit_run (memory : Memory.State) :
    ∃ finalMemory,
      (∀ (caller : Clight.Function) (result : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel adaptedProgram runtimeInterface))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel adaptedProgram runtimeInterface))
          (continuation : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface)),
        ClightSemantics.Steps (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.calling (.internal boxedInitFunction) []
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          boxedInitTraces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result (.long (taggedWord (7 : UInt32).toNat))) finalMemory)) ∧
        memory.PreservesExistingBlocks finalMemory := by
  have declarations :
      boxedInitFunction.parameters ++ boxedInitFunction.variables =
        [(boxedInitValueLocal, boxedUInt32Type), (boxedInitResultLocal, boxedObjectType)] := rfl
  have locals_ne : boxedInitValueLocal ≠ boxedInitResultLocal := by
    intro same
    exact (by decide : "v___x_1_" ≠ "v___x_2_")
      (LP64ClightContext.sourceIdentifier_injective same)
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty adaptedProgram runtimeInterface boxedInitFunction [] memory
      (by
        rw [declarations]
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        exact ⟨locals_ne, not_false⟩)
      (by intro parameter member; cases member) rfl
  obtain ⟨block1, lookup1⟩ : ∃ block, locals boxedInitValueLocal = some (block, boxedUInt32Type) :=
    entry.localLookup (by rw [declarations]; exact List.mem_cons_self)
  obtain ⟨block2, lookup2⟩ : ∃ block, locals boxedInitResultLocal = some (block, boxedObjectType) :=
    entry.localLookup (by rw [declarations]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have boxAbsent : locals boxUInt32Identifier = none := by
    apply entry.localAbsent
    rw [declarations]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (same | same)
    · exact (by decide : "lean_box_uint32" ≠ "v___x_1_")
        (LP64ClightContext.sourceIdentifier_injective same)
    · exact (by decide : "lean_box_uint32" ≠ "v___x_2_")
        (LP64ClightContext.sourceIdentifier_injective same)
  have block_ne : block1 ≠ block2 := by
    intro same
    exact locals_ne
      (Memory.functionEntry_localBlocksInjective adaptedProgram runtimeInterface entry
        lookup1 lookup2 same)
  have invariant :=
    Memory.functionEntry_localAllocationInvariant adaptedProgram runtimeInterface entry
  have entryPreservation :=
    Memory.functionEntry_preservesExistingBlocks adaptedProgram runtimeInterface entry
  obtain ⟨memory1, store1⟩ :=
    bodyMemory.store_exists_of_validAccess .int32 block1 0 (.int 7)
      (invariant.scalarWritable (chunk := .int32) lookup1 rfl)
  have assign1 :
      Memory.assign adaptedProgram.composites boxedUInt32Type bodyMemory block1 Offset.zero .full
        (.int 7) memory1 := by
    unfold Memory.assign
    exact store1
  have invariant1 := invariant.assign assign1
  let read1 : Clight1.InternalExecution.LocalRead (clightModel adaptedProgram runtimeInterface)
      locals memory1 boxedInitValueLocal boxedUInt32Type (.int 7) :=
    { block := block1
      lookup := lookup1
      dereference := Memory.assign_readback_of_canonical rfl rfl assign1 }
  obtain ⟨memory2, store2⟩ :=
    memory1.store_exists_of_validAccess .int64 block2 0
      (.long (taggedWord (7 : UInt32).toNat))
      (invariant1.scalarWritable (chunk := .int64) lookup2 rfl)
  have assign2 :
      Memory.assign adaptedProgram.composites boxedObjectType memory1 block2 Offset.zero .full
        (.long (taggedWord (7 : UInt32).toNat)) memory2 := by
    unfold Memory.assign
    exact store2
  have invariant2 := invariant1.assign assign2
  have read2 :=
    InitializationTerminalExecution.lp64_objectLocalReadOfAssign adaptedProgram runtimeInterface lookup2
      (value := .long (taggedWord (7 : UInt32).toNat)) trivial assign2
  obtain ⟨finalMemory, freed⟩ :=
    invariant2.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective adaptedProgram runtimeInterface entry)
  have fresh1 : ¬ memory.validBlock block1 := fun valid =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals adaptedProgram runtimeInterface entry
      valid lookup1 rfl
  have fresh2 : ¬ memory.validBlock block2 := fun valid =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals adaptedProgram runtimeInterface entry
      valid lookup2 rfl
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    ((entryPreservation.assignLocation fresh1 assign1).assignLocation fresh2 assign2).freeList
      (Memory.functionEntry_blocksOfLocalsFresh adaptedProgram runtimeInterface entry) freed
  let boxTarget :
      GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel adaptedProgram runtimeInterface)
        locals temps memory1 boxUInt32Identifier [boxedUInt32Type] boxedObjectType Clight.defaultCallingConvention :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      ((globalEnvironmentLaws.atMemory memory1).resolveFunctionMemberWithoutLocals
        adapter.definitionNamesNodup
        (adapter.originalDefinition_mem (mem_of_lookup boxUInt32_lookup)))
      boxAbsent rfl
      ((Laws.functionClassification adaptedProgram runtimeInterface).classifyFunctionType _ _ _)
  have arguments :
      ClightSemantics.EvalExprList (clightModel adaptedProgram runtimeInterface) locals temps
        memory1 [.variable boxedInitValueLocal boxedUInt32Type] [boxedUInt32Type] [.int 7] :=
    .cons read1.evaluation rfl .nil
  have cast1 :
      (clightModel adaptedProgram runtimeInterface).cast
          ((clightModel adaptedProgram runtimeInterface).intValue 7)
          (.int .i32 .signed Clight.noAttr) boxedUInt32Type bodyMemory =
        some (.int 7) := rfl
  have lvalue1 :
      ClightSemantics.EvalLValue (clightModel adaptedProgram runtimeInterface) locals temps
        bodyMemory (.variable boxedInitValueLocal boxedUInt32Type) block1 Offset.zero .full := .local lookup1
  have lvalue2 :
      ClightSemantics.EvalLValue (clightModel adaptedProgram runtimeInterface) locals
        (temps.set boxedInitTemporary (.long (taggedWord (7 : UInt32).toNat)))
        memory1 (.variable boxedInitResultLocal boxedObjectType) block2 Offset.zero .full := .local lookup2
  have cast2 :=
    InitializationTerminalExecution.lp64_objectPointerCast_long adaptedProgram runtimeInterface
      (taggedWord (7 : UInt32).toNat) memory1
  have cast3 :=
    InitializationTerminalExecution.lp64_objectPointerCast_long adaptedProgram runtimeInterface
      (taggedWord (7 : UInt32).toNat) memory2
  have returnEvaluation :=
    read2.evaluation (temps := temps.set boxedInitTemporary (.long (taggedWord (7 : UInt32).toNat)))
  have calledFunction_eq :
      boxTarget.calledFunction =
        .external (ScalarBoxing.boxExternal LP64ClightContext.context .uint32)
          [boxedUInt32Type] boxedObjectType Clight.defaultCallingConvention := rfl
  have executeBox :
      ∀ k : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
        ClightSemantics.Steps (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.calling boxTarget.calledFunction [.int 7]
            (.call (some boxedInitTemporary) boxedInitFunction locals temps k) memory1)
          [runtimeInterface.emptyTrace, runtimeInterface.emptyTrace]
          (.executing boxedInitFunction .skip k locals
            (temps.set boxedInitTemporary (.long (taggedWord (7 : UInt32).toNat))) memory1) := by
    intro k
    rw [calledFunction_eq]
    exact .cons (.externalFunction (boxUInt32_external memory1)) (.cons .returnState (.refl _))
  have body :
      boxedInitFunction.body =
        .label (LP64ClightContext.sourceIdentifier "_start")
          (.sequence
            (.sequence .skip
              (.assign (.variable boxedInitValueLocal boxedUInt32Type) (.constInt 7 (.int .i32 .signed Clight.noAttr))))
            (.sequence
              (.sequence
                (.sequence .skip
                  (.call (some boxedInitTemporary)
                    (.variable boxUInt32Identifier
                      (.function [boxedUInt32Type] boxedObjectType Clight.defaultCallingConvention))
                    [.variable boxedInitValueLocal boxedUInt32Type]))
                (.assign (.variable boxedInitResultLocal boxedObjectType) (.tempVariable boxedInitTemporary boxedObjectType)))
              (.sequence .skip (.return (some (.variable boxedInitResultLocal boxedObjectType)))))) := rfl
  refine ⟨finalMemory, fun caller result callerLocals callerTemps continuation => ?_,
    preservation⟩
  have callStep :
      ∀ k : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
      ClightSemantics.Step (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.executing boxedInitFunction
            (.call (some boxedInitTemporary)
              (.variable boxUInt32Identifier
                (.function [boxedUInt32Type] boxedObjectType Clight.defaultCallingConvention))
              [.variable boxedInitValueLocal boxedUInt32Type]) k locals temps memory1)
          (clightModel adaptedProgram runtimeInterface).emptyTrace
          (.calling boxTarget.calledFunction [.int 7]
            (.call (some boxedInitTemporary) boxedInitFunction locals temps k) memory1) := fun k =>
    .call boxTarget.classify boxTarget.evaluateFunction arguments boxTarget.findFunction
      boxTarget.functionType
  clight_steps [entry, body, lvalue1, cast1, assign1, callStep, executeBox]

/-- The Clight context maps the initializer's source name to `boxedInitIdentifier`. -/
theorem boxedInitIdentifier_eq :
    clightContext.identifier "_init_lp_leanCodegen_main___boxed__const__1" =
      some boxedInitIdentifier := by
  kernel_rfl

/-- The Clight context maps `lean_mark_persistent` to `markPersistentIdentifier`. -/
theorem markPersistentIdentifier_eq :
    clightContext.identifier "lean_mark_persistent" = some markPersistentIdentifier := by
  kernel_rfl

/-- The module initializer's local statements, `boxedConstantAssignment tmp` followed by
`boxedConstantPersist`, run from any memory in which the global is valid and writable: the call
of the constant's initializer returns in `calledMemory`, the global is stored with the tagged
word of `7`, and `lean_mark_persistent` returns, for every continuation. -/
theorem initializerLocalStatements_steps (callMemory : Memory.State)
    (caller : Clight.Function)
    (temps : ClightSemantics.TempEnvironment (clightModel adaptedProgram runtimeInterface))
    (memory : Memory.State) (tmp : Clight.Ident) (ret : Clight.Statement)
    (valid : memory.validBlock (boxedConstantResolution callMemory).block)
    (writable :
      memory.validAccess .int64 (boxedConstantResolution callMemory).block 0 .writable = true) :
    ∃ calledMemory storedMemory,
      memory.PreservesExistingBlocks calledMemory ∧
      calledMemory.store .int64 (boxedConstantResolution callMemory).block 0
          (.long (taggedWord (7 : UInt32).toNat)) = some storedMemory ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
        ∃ traces,
          ClightSemantics.Steps (clightModel adaptedProgram runtimeInterface)
            (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
            (.executing caller (.sequence (boxedConstantAssignment tmp) (.sequence boxedConstantPersist ret))
              continuation
              (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
                callMemory).allocationResources.locals temps memory)
            traces
            (.executing caller ret continuation
              (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
                callMemory).allocationResources.locals
              (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) storedMemory) := by
  obtain ⟨calledMemory, run, preservation⟩ := boxedInit_run memory
  have writable1 :
      calledMemory.validAccess .int64 (boxedConstantResolution callMemory).block 0 .writable =
        true :=
    ((preservation.agrees _ valid).validAccess .int64 0 .writable).symm.trans writable
  obtain ⟨storedMemory, store⟩ :=
    calledMemory.store_exists_of_validAccess .int64 (boxedConstantResolution callMemory).block 0
      (.long (taggedWord (7 : UInt32).toNat)) writable1
  refine ⟨calledMemory, storedMemory, preservation, store, fun continuation => ?_⟩
  let locals :=
    (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
      callMemory).allocationResources.locals
  have assign :
      Memory.assign adaptedProgram.composites boxedObjectType calledMemory
        (boxedConstantResolution callMemory).block Offset.zero .full
        (.long (taggedWord (7 : UInt32).toNat)) storedMemory := by
    unfold Memory.assign
    exact store
  let initTarget :
      GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel adaptedProgram runtimeInterface)
        locals temps memory boxedInitIdentifier [] boxedObjectType Clight.defaultCallingConvention :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      ((globalEnvironmentLaws.atMemory memory).resolveFunctionMemberWithoutLocals
        adapter.definitionNamesNodup
        (adapter.originalDefinition_mem (mem_of_lookup boxedInit_lookup)))
      ((runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
        callMemory).allocationResources.localAbsentOfSourceName boxedInitIdentifier_eq
        (by decide) (by decide))
      rfl ((Laws.functionClassification adaptedProgram runtimeInterface).classifyFunctionType _ _ _)
  have initCalled : initTarget.calledFunction = .internal boxedInitFunction := rfl
  have initCall :
      ∀ continuation : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
      ClightSemantics.Step (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.executing caller
            (.call (some tmp)
              (.variable boxedInitIdentifier (.function [] boxedObjectType Clight.defaultCallingConvention))
              []) continuation locals temps memory)
          (clightModel adaptedProgram runtimeInterface).emptyTrace
          (.calling initTarget.calledFunction []
            (.call (some tmp) caller locals temps continuation) memory) := fun continuation =>
    .call initTarget.classify initTarget.evaluateFunction .nil initTarget.findFunction
      initTarget.functionType
  have executeInit :
      ∀ continuation : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
      ClightSemantics.Steps (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.calling initTarget.calledFunction []
            (.call (some tmp) caller locals temps continuation) memory)
          boxedInitTraces
          (.executing caller .skip continuation locals
            (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) calledMemory) := by
    intro continuation
    rw [initCalled]
    exact run caller tmp locals temps continuation
  have globalLValue :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel adaptedProgram runtimeInterface))
        (memory : Memory.State),
        ClightSemantics.EvalLValue (clightModel adaptedProgram runtimeInterface) locals temps
          memory (.variable boxedConstantIdentifier boxedObjectType) (boxedConstantResolution callMemory).block
          Offset.zero .full :=
    fun temps memory => (boxedConstantResolution callMemory).lvalue temps memory
  have castCalled :=
    InitializationTerminalExecution.lp64_objectPointerCast_long adaptedProgram runtimeInterface
      (taggedWord (7 : UInt32).toNat) calledMemory
  have castStored :=
    InitializationTerminalExecution.lp64_objectPointerCast_long adaptedProgram runtimeInterface
      (taggedWord (7 : UInt32).toNat) storedMemory
  let markTarget :
      GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel adaptedProgram runtimeInterface)
        locals (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) storedMemory markPersistentIdentifier [boxedObjectType] .void
        Clight.defaultCallingConvention :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      ((globalEnvironmentLaws.atMemory storedMemory).resolveFunctionMemberWithoutLocals
        adapter.definitionNamesNodup
        (adapter.originalDefinition_mem (mem_of_lookup markPersistent_lookup)))
      ((runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
        callMemory).allocationResources.localAbsentOfSourceName markPersistentIdentifier_eq
        (by decide) (by decide))
      rfl ((Laws.functionClassification adaptedProgram runtimeInterface).classifyFunctionType _ _ _)
  have markCalled :
      markTarget.calledFunction =
        .external (Concrete.Runtime.GeneratedMain.markPersistentExternal LP64ClightContext.context)
          [boxedObjectType] .void Clight.defaultCallingConvention := rfl
  have read :
      Memory.dereference boxedObjectType storedMemory (boxedConstantResolution callMemory).block
        Offset.zero .full (.long (taggedWord (7 : UInt32).toNat)) :=
    Memory.assign_readback_of_canonical rfl trivial assign
  have arguments :
      ClightSemantics.EvalExprList (clightModel adaptedProgram runtimeInterface) locals (temps.set tmp (.long (taggedWord (7 : UInt32).toNat)))
        storedMemory [.variable boxedConstantIdentifier boxedObjectType] [boxedObjectType]
        [.long (taggedWord (7 : UInt32).toNat)] :=
    .cons (.lvalue ((boxedConstantResolution callMemory).lvalue (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) storedMemory) read)
      castStored .nil
  have markCall :
      ∀ continuation : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
      ClightSemantics.Step (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.executing caller
            (.call none
              (.variable markPersistentIdentifier
                (.function [boxedObjectType] .void Clight.defaultCallingConvention))
              [.variable boxedConstantIdentifier boxedObjectType]) continuation locals (temps.set tmp (.long (taggedWord (7 : UInt32).toNat)))
              storedMemory)
          (clightModel adaptedProgram runtimeInterface).emptyTrace
          (.calling markTarget.calledFunction [.long (taggedWord (7 : UInt32).toNat)]
            (.call none caller locals (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) continuation) storedMemory) := fun continuation =>
    .call markTarget.classify markTarget.evaluateFunction arguments markTarget.findFunction
      markTarget.functionType
  have executeMark :
      ∀ continuation : ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface),
      ClightSemantics.Steps (clightModel adaptedProgram runtimeInterface)
          (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
          (.calling markTarget.calledFunction [.long (taggedWord (7 : UInt32).toNat)]
            (.call none caller locals (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) continuation) storedMemory)
          [runtimeInterface.emptyTrace, runtimeInterface.emptyTrace]
          (.executing caller .skip continuation locals (temps.set tmp (.long (taggedWord (7 : UInt32).toNat))) storedMemory) := by
    intro continuation
    rw [markCalled]
    exact .cons (.externalFunction (markPersistent_external storedMemory)) (.cons .returnState (.refl _))
  apply Exists.intro
  unfold boxedConstantAssignment boxedConstantPersist
  clight_steps [initCall, executeInit, globalLValue, castCalled, assign]
  exact .cons (markCall _) ((executeMark _).trans (.cons .skipSequence (.refl _)))

/-- Every lowering chain of the initializer's local statements yields
`[boxedConstantAssignment tmp, boxedConstantPersist]` with `tmp` the next fresh temporary. -/
theorem initializerLocalChain_eq {initial final : ToClight.State} {targets : List Clight.Statement}
    (chain : GeneratedMain.StatementChain clightContext initial
      (InitializationClight.statementsToSurface initializerShape.localStatements) targets final) :
    targets = [boxedConstantAssignment (LP64ClightContext.freshIdentifier initial.nextFresh), boxedConstantPersist] ∧
      final = afterBoxedConstantAssignment initial := by
  rw [initializerLocalStatements_eq] at chain
  simp only [InitializationClight.statementsToSurface, List.map_cons, List.map_nil] at chain
  cases chain with
  | cons head tail =>
    rw [boxedConstantAssignment_lowering] at head
    cases head
    cases tail with
    | cons head tail =>
      rw [boxedConstantPersist_lowering] at head
      cases head
      cases tail
      exact ⟨rfl, rfl⟩

/-- The source sequence of the local statements followed by the initializer's return. -/
theorem initializerLocalSequence_eq (tmp : Clight.Ident) :
    Clight.Statement.sourceSeq
        ([boxedConstantAssignment tmp, boxedConstantPersist] ++
          [(initializerData.phaseBodyRemainder initializerShape).returnStatement]) =
      .sequence (boxedConstantAssignment tmp)
        (.sequence boxedConstantPersist (initializerData.phaseBodyRemainder initializerShape).returnStatement) := by
  have inner :
      Clight.Statement.sourceSeq
          [boxedConstantPersist, (initializerData.phaseBodyRemainder initializerShape).returnStatement] =
        .sequence boxedConstantPersist (initializerData.phaseBodyRemainder initializerShape).returnStatement := by
    have cons := Tactic.ClightSteps.sourceSeq_cons_of_ne_skip (head := boxedConstantPersist)
      (tail := [(initializerData.phaseBodyRemainder initializerShape).returnStatement])
      (by unfold boxedConstantPersist; intro h; cases h)
      (by
        rw [Clight.Statement.sourceSeq_singleton]
        exact InitializationTerminalExecution.OkZeroFinalReturnLoweringData.statement_ne_skip
          initializer)
    rw [Clight.Statement.sourceSeq_singleton] at cons
    exact cons
  show Clight.Statement.sourceSeq
      [boxedConstantAssignment tmp, boxedConstantPersist,
        (initializerData.phaseBodyRemainder initializerShape).returnStatement] = _
  rw [Tactic.ClightSteps.sourceSeq_cons_of_ne_skip (head := boxedConstantAssignment tmp)
    (tail := [boxedConstantPersist, (initializerData.phaseBodyRemainder initializerShape).returnStatement])
    (by unfold boxedConstantAssignment; intro h; cases h)
    (by rw [inner]; intro h; cases h), inner]

/-- The body of `ExitSeven`'s module initializer runs from any memory satisfying the program
memory baseline: imports, the boxed constant's local statements and the terminal box
construction compose into `InitializerBodyExecutionResources`. The returned value is a fresh
heap block, valid neither in `callMemory` nor after the local statements, holding a
constructor header and the field `1`; the terminal preserves every block existing after the local
statements; and every block valid in `callMemory` but not in the program's initial memory
`initialMemory` (a block the caller allocated, such as a local of generated `main`) is unchanged
and still valid after the call. After the call the global `lp_leanCodegen_main___boxed__const__1`
is valid and holds the boxed `7`. -/
theorem initializerBody_nonempty {callMemory : Memory.State}
    (baseline : Global.ProgramMemoryBaseline adaptedProgram.input callMemory) :
    ∃ (afterImportedTemps afterLocalTemps :
        ClightSemantics.TempEnvironment (clightModel adaptedProgram runtimeInterface))
      (afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        finalMemory : Memory.State),
      ∃ body :
        InitializationRemainderExecution.InitializerBodyExecutionResources initializer
          initializationIds (clightModel adaptedProgram runtimeInterface)
          (ClightSemantics.functionEntry1 (clightModel adaptedProgram runtimeInterface)
            (allocator adaptedProgram runtimeInterface))
          (allocator adaptedProgram runtimeInterface) callMemory afterImportedTemps
          afterLocalTemps afterImportedMemory afterLocalMemory terminalBoxMemory
          terminalSecondMemory finalMemory,
        (∃ block, body.remainder.terminal.returnedValue = .pointer block Offset.zero ∧
          ¬ afterLocalMemory.validBlock block ∧ ¬ callMemory.validBlock block ∧
          finalMemory.validBlock block ∧
          Runtime.ConstructorHeaderRelation
            ⟨.singleThreaded 1, 0, 1⟩ 1 0 0 finalMemory block ∧
          finalMemory.load .int64 block 8 = some (.long Word64.one)) ∧
        afterLocalMemory.PreservesExistingBlocks terminalSecondMemory ∧
        (∀ block, callMemory.validBlock block → ¬ initialMemory.validBlock block →
          callMemory.AgreesAt finalMemory block ∧ finalMemory.validBlock block) ∧
        finalMemory.validBlock (boxedConstantResolution callMemory).block ∧
        finalMemory.load .int64 (boxedConstantResolution callMemory).block 0 =
          some (.long (taggedWord (7 : UInt32).toNat)) := by
  obtain ⟨flagValid, flagLoad, flagMemory, importedTemps, importedMemory, flagStore,
      ⟨imported⟩, agreement, importedInvariant⟩ :=
    importedInitialization_of_programMemoryBaseline baseline
  obtain ⟨globalValid, globalWritable⟩ := boxedConstant_writable_of_programMemoryBaseline baseline
  have globalFlagWritable :
      flagMemory.validAccess .int64 (boxedConstantResolution callMemory).block 0 .writable =
        true :=
    (Memory.State.validAccess_store flagStore _ _ _ _).trans globalWritable
  have globalImportedWritable :
      importedMemory.validAccess .int64 (boxedConstantResolution callMemory).block 0
          .writable = true :=
    ((agreement _ globalValid).1.validAccess .int64 0 .writable).symm.trans globalFlagWritable
  obtain ⟨targets_eq, -⟩ :=
    initializerLocalChain_eq (initializerData.phaseBodyRemainder initializerShape).localChain
  obtain ⟨calledMemory, storedMemory, calledPreservation, store, steps⟩ :=
    initializerLocalStatements_steps callMemory initializerOccurrence.loweredFunction.function importedTemps
      importedMemory
      (LP64ClightContext.freshIdentifier
        (initializerData.phaseBodyRemainder initializerShape).afterImports.nextFresh)
      (initializerData.phaseBodyRemainder initializerShape).returnStatement
      (agreement _ globalValid).2 globalImportedWritable
  have storeAssign :
      Memory.assign adaptedProgram.composites boxedObjectType calledMemory
        (boxedConstantResolution callMemory).block Offset.zero .full
        (.long (taggedWord (7 : UInt32).toNat)) storedMemory := by
    unfold Memory.assign
    exact store
  have localInvariant :=
    (importedInvariant.ofPreservesExistingBlocks calledPreservation).assign storeAssign
  obtain ⟨boxMemory, secondMemory, finalMemory, terminal, returned, terminalPreservation⟩ :=
    initializerTerminal_nonempty
      (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
        callMemory).allocationResources
      (importedTemps.set
        (LP64ClightContext.freshIdentifier
          (initializerData.phaseBodyRemainder initializerShape).afterImports.nextFresh)
        (.long (taggedWord (7 : UInt32).toNat)))
      localInvariant
  let remainder :
      InitializationRemainderExecution.PhaseBodyRemainderExecutionResources initializer
        initializationIds (clightModel adaptedProgram runtimeInterface)
        (ClightSemantics.functionEntry1 (clightModel adaptedProgram runtimeInterface)
          (allocator adaptedProgram runtimeInterface))
        (allocator adaptedProgram runtimeInterface)
        (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
          callMemory).allocationResources
        (ClightSemantics.createUndefinedTemps (clightModel adaptedProgram runtimeInterface)
          initializerOccurrence.loweredFunction.function.temporaries)
        importedTemps
        (importedTemps.set
          (LP64ClightContext.freshIdentifier
            (initializerData.phaseBodyRemainder initializerShape).afterImports.nextFresh)
          (.long (taggedWord (7 : UInt32).toNat)))
        flagMemory importedMemory storedMemory boxMemory secondMemory finalMemory :=
    { imported := imported
      localStatements := fun continuation =>
        { clightStatements :=
            (initializerData.phaseBodyRemainder initializerShape).localClightStatements
          traces := Classical.choose (steps continuation)
          lowering := (initializerData.phaseBodyRemainder initializerShape).localChain.lowering
          execution := by
            rw [targets_eq, initializerLocalSequence_eq, Clight.Statement.sourceSeq_singleton]
            exact Classical.choose_spec (steps continuation) }
      terminal := terminal }
  have flagInitial :
      initialMemory.validBlock
        (runtimeConfiguration.lp64_flagResolution adaptedProgram adapter rfl initializerData
          callMemory).block :=
    (runtimeConfiguration.lp64_flagResolution_of_programMemoryBaseline adaptedProgram adapter rfl
      initializerData (Global.ProgramMemoryBaseline.atInitial initialMemory_eq)).1
  have constantInitial : initialMemory.validBlock (boxedConstantResolution callMemory).block :=
    (boxedConstant_writable_of_programMemoryBaseline
      (Global.ProgramMemoryBaseline.atInitial initialMemory_eq)).1
  have entryFresh :
      ∀ range ∈ (clightModel adaptedProgram runtimeInterface).blocksOfLocals
          (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
            callMemory).allocationResources.locals,
        ¬ callMemory.validBlock range.1 := by
    intro range member valid
    simp only [clightModel, blocksOfLocals] at member
    obtain ⟨binding, bindingMember, rangeEquation⟩ := List.mem_map.mp member
    subst range
    have lookup :=
      ((runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
        callMemory).allocationResources.locals.elementsLookup binding.1 binding.2).mp
        bindingMember
    exact (Memory.allocateVariables_preexistingBlockDistinct adaptedProgram runtimeInterface
      (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
        callMemory).allocationResources.allocation valid lookup) rfl
  have frame :
      ∀ block, callMemory.validBlock block → ¬ initialMemory.validBlock block →
        callMemory.AgreesAt finalMemory block ∧ finalMemory.validBlock block := by
    intro block valid fresh
    have flag_ne :
        block ≠ (runtimeConfiguration.lp64_flagResolution adaptedProgram adapter rfl
          initializerData callMemory).block := fun same => fresh (same ▸ flagInitial)
    have constant_ne : block ≠ (boxedConstantResolution callMemory).block :=
      fun same => fresh (same ▸ constantInitial)
    obtain ⟨importedAgrees, importedValid⟩ := agreement block valid
    have calledValid := calledPreservation.validBlock importedValid
    have storedValid : storedMemory.validBlock block := by
      unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store store]
      exact calledValid
    have secondValid := terminalPreservation.validBlock storedValid
    have freed := terminal.freeLocals
    have freeAgrees :=
      Memory.State.freeList_agreesAt_of_blocks_ne
        (fun range member same => entryFresh range member (same ▸ valid)) freed
    refine ⟨?_, ?_⟩
    · exact
        (((((runtimeConfiguration.lp64_initializerEntry_agreesAt adaptedProgram initializerData
          valid).trans (Memory.State.store_agreesAt_of_ne flag_ne flagStore)).trans
          importedAgrees).trans (calledPreservation.agrees block importedValid)).trans
          ((Memory.State.store_agreesAt_of_ne constant_ne store).trans
            ((terminalPreservation.agrees block storedValid).trans freeAgrees)))
    · unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_freeList freed]
      exact secondValid
  have storedOfCall : ∀ block, callMemory.validBlock block → storedMemory.validBlock block := by
    intro block valid
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store store]
    exact calledPreservation.validBlock (agreement block valid).2
  have globalStoredValid := storedOfCall _ globalValid
  have globalAgreement :
      storedMemory.AgreesAt finalMemory (boxedConstantResolution callMemory).block :=
    (terminalPreservation.agrees _ globalStoredValid).trans
      (Memory.State.freeList_agreesAt_of_blocks_ne
        (fun range member same => entryFresh range member (same ▸ globalValid))
        terminal.freeLocals)
  have globalFinalValid : finalMemory.validBlock (boxedConstantResolution callMemory).block := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_freeList terminal.freeLocals]
    exact terminalPreservation.validBlock globalStoredValid
  have globalRead :
      finalMemory.load .int64 (boxedConstantResolution callMemory).block 0 =
        some (.long (taggedWord (7 : UInt32).toNat)) := by
    rw [← globalAgreement.load .int64 0, Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical
        (type := InitializationHeaderClight.objectPointerType LP64ClightContext.context)
        (chunk := .int64) (by rfl)
        (show Scalar.CanonicalFor
            (InitializationHeaderClight.objectPointerType LP64ClightContext.context)
            (Value.long (taggedWord (7 : UInt32).toNat)) from trivial)]
  obtain ⟨block, returned_eq, freshStored, finalValid, cell, field⟩ := returned
  exact ⟨_, _, _, _, _, _, _,
    runtimeConfiguration.lp64_initializerBody adaptedProgram adapter rfl
      runtimeDeclarationSeparation callMemory flagValid flagLoad flagStore remainder,
    ⟨block, returned_eq, freshStored, fun valid => freshStored (storedOfCall block valid),
      finalValid, cell, field⟩, terminalPreservation, frame, globalFinalValid, globalRead⟩

end

end LeanCodegen.EndToEnd.ExitSeven
