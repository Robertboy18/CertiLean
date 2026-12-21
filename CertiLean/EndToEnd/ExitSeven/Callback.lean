/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.ExitSeven.Prefix
import CertiLean.EndToEnd.ExitSeven.Certificate

/-!
# ExitSeven's `run_main` callback

The generated C of `ExitSeven` defines

```c
LEAN_EXPORT lean_object* _lean_main(){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_;
v___x_4_ = lp_certiLean_main___boxed__const__1;
v___x_5_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5_, 0, v___x_4_);
return v___x_5_;
}
}
lean_object* run_main(int argc, char ** argv) {
    return _lean_main();
}
```

and `main` calls `lean_run_main(&run_main, argc, argv)`. This file gives the Clight functions
of `_lean_main` and `run_main` in the assembled program, their runs in the concrete Clight model
of `adaptedProgram` over the dispatcher from every memory in which the global
`lp_certiLean_main___boxed__const__1` holds the boxed `7`, and the callback execution and
`lean_run_main` call of the selected `run_main` occurrence over `runtimeInterface`
(`runMain_callback`); with the prefix of `main` before `lean_run_main`, the first seven fields of
`InitializedRun bodySetting runtimeInterface` (`runMainPrefix_nonempty`), and then the whole
`InitializedRun` (`initializedRun_exists`): the store of the callback result into `res`, the
source state `resultState` with `IO.Result.ok 7` at address 0, its block map `resultBlocks`, the
exit-code shape and the release of the result cell by `lean_dec_ref`.
-/

open CertiLean CertiLean.EndToEnd CertiLean.EndToEnd.ExitSeven CertiLean.CompCert.V318
  CertiLean.EmitC

namespace CertiLean.EndToEnd.ExitSeven

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)

/-- The Clight function `_lean_main` of the assembled program, as `leanMain_lookup` finds it. -/
def leanMainFunction : Clight.Function where
  returnType := boxedObjectType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables :=
    [(LP64ClightContext.sourceIdentifier "v___x_4_", boxedObjectType),
      (LP64ClightContext.sourceIdentifier "v___x_5_", boxedObjectType)]
  temporaries := [(boxedInitTemporary, boxedObjectType)]
  body :=
    .label (LP64ClightContext.sourceIdentifier "_start")
      (.sequence
        (.sequence .skip
          (.assign (.variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType)
            (.variable boxedConstantIdentifier boxedObjectType)))
        (.sequence
          (.sequence
            (.sequence .skip
              (.call (some boxedInitTemporary)
                (.variable initializationIds.allocCtor
                  (.function [boxedUInt32Type, boxedUInt32Type, boxedUInt32Type] boxedObjectType
                    Clight.defaultCallingConvention))
                [.constInt 0 InitializationHeaderClight.signedIntType,
                  .constInt 1 InitializationHeaderClight.signedIntType,
                  .constInt 0 InitializationHeaderClight.signedIntType]))
            (.assign (.variable (LP64ClightContext.sourceIdentifier "v___x_5_") boxedObjectType)
              (.tempVariable boxedInitTemporary boxedObjectType)))
          (.sequence
            (.sequence .skip
              (.call none
                (.variable initializationIds.ctorSet
                  (.function [boxedObjectType, boxedUInt32Type, boxedObjectType] .void
                    Clight.defaultCallingConvention))
                [.variable (LP64ClightContext.sourceIdentifier "v___x_5_") boxedObjectType,
                  .constInt 0 InitializationHeaderClight.signedIntType,
                  .variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType]))
            (.sequence .skip
              (.return (some (.variable (LP64ClightContext.sourceIdentifier "v___x_5_")
                boxedObjectType)))))))

/-- The assembled program defines `_lean_main` as `leanMainFunction`. -/
theorem leanMain_lookup :
    executable.assembled.program.definitions.lookup
        (LP64ClightContext.sourceIdentifier "_lean_main") =
      some (.function (.internal leanMainFunction)) := by
  kernel_rfl

/-- The Clight function `run_main` of the assembled program, as `runMain_lookup` finds it. -/
def runMainFunction : Clight.Function where
  returnType := boxedObjectType
  callingConvention := Clight.defaultCallingConvention
  parameters :=
    [(LP64ClightContext.sourceIdentifier "argc", .int .i32 .signed Clight.noAttr),
      (LP64ClightContext.sourceIdentifier "argv",
        .pointer (.pointer (.int .i8 .signed Clight.noAttr) Clight.noAttr) Clight.noAttr)]
  variables := []
  temporaries := [(boxedInitTemporary, boxedObjectType)]
  body :=
    .sequence
      (.sequence .skip
        (.call (some boxedInitTemporary)
          (.variable (LP64ClightContext.sourceIdentifier "_lean_main")
            (.function [] boxedObjectType Clight.defaultCallingConvention)) []))
      (.return (some (.tempVariable boxedInitTemporary boxedObjectType)))

/-- The assembled program defines `run_main` as `runMainFunction`. -/
theorem runMain_lookup :
    executable.assembled.program.definitions.lookup
        (LP64ClightContext.sourceIdentifier "run_main") =
      some (.function (.internal runMainFunction)) := by
  kernel_rfl

/-- The concrete Clight model of `adaptedProgram` over the dispatcher. -/
local notation "callbackModel" => clightModel adaptedProgram (dispatcher adaptedProgram)

/--
A call of `_lean_main` over the dispatcher, from a memory in which the global
`lp_certiLean_main___boxed__const__1` holds the boxed `7`, returns a pointer to a fresh block:
a constructor object with tag `0`, one object field and reference count `1`, whose field holds
the boxed `7`. The call keeps every existing block and records 28 empty traces.
-/
theorem leanMain_run {memory : Memory.State} {globalBlock : Block}
    (symbol :
      (Global.ofProgram adaptedProgram.input).findSymbol boxedConstantIdentifier =
        some globalBlock)
    (valid : memory.validBlock globalBlock)
    (stored : memory.load .int64 globalBlock 0 = some (.long (taggedWord (7 : UInt32).toNat))) :
    ∃ block finalMemory,
      (∀ (caller : Clight.Function) (result : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment callbackModel)
          (callerTemps : ClightSemantics.TempEnvironment callbackModel)
          (continuation : ClightSemantics.Continuation callbackModel),
        ClightSemantics.Steps callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.calling (.internal leanMainFunction) []
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          (List.replicate 28 (dispatcher adaptedProgram).emptyTrace)
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result (.pointer block Offset.zero)) finalMemory)) ∧
        ¬ memory.validBlock block ∧
        memory.PreservesExistingBlocks finalMemory ∧
        finalMemory.validBlock block ∧
        Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
          finalMemory block ∧
        finalMemory.load .int64 block 8 = some (.long (taggedWord (7 : UInt32).toNat)) := by
  have declarations :
      leanMainFunction.parameters ++ leanMainFunction.variables =
        [(LP64ClightContext.sourceIdentifier "v___x_4_", boxedObjectType),
          (LP64ClightContext.sourceIdentifier "v___x_5_", boxedObjectType)] := rfl
  have absentOf :
      ∀ {locals : ClightSemantics.LocalEnvironment callbackModel} (name : String),
        (∀ identifier, identifier ∉
            (leanMainFunction.parameters ++ leanMainFunction.variables).map Prod.fst →
          locals identifier = none) →
        name ≠ "v___x_4_" → name ≠ "v___x_5_" →
          locals (LP64ClightContext.sourceIdentifier name) = none := by
    intro locals name absent ne4 ne5
    apply absent
    rw [declarations]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (same | same)
    · exact ne4 (LP64ClightContext.sourceIdentifier_injective same)
    · exact ne5 (LP64ClightContext.sourceIdentifier_injective same)
  have x4_ne_x5 :
      LP64ClightContext.sourceIdentifier "v___x_4_" ≠
        LP64ClightContext.sourceIdentifier "v___x_5_" := by
    intro same
    exact (by decide : "v___x_4_" ≠ "v___x_5_")
      (LP64ClightContext.sourceIdentifier_injective same)
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty adaptedProgram (dispatcher adaptedProgram) leanMainFunction []
      memory
      (by
        rw [declarations]
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        exact ⟨x4_ne_x5, not_false⟩)
      (by intro parameter member; cases member) rfl
  obtain ⟨block4, lookup4⟩ :
      ∃ block, locals (LP64ClightContext.sourceIdentifier "v___x_4_") =
        some (block, boxedObjectType) :=
    entry.localLookup (by rw [declarations]; exact List.mem_cons_self)
  obtain ⟨block5, lookup5⟩ :
      ∃ block, locals (LP64ClightContext.sourceIdentifier "v___x_5_") =
        some (block, boxedObjectType) :=
    entry.localLookup (by rw [declarations]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have globalAbsent : locals boxedConstantIdentifier = none :=
    absentOf _ (fun _ notMember => entry.localAbsent notMember) (by decide) (by decide)
  have allocAbsent : locals initializationIds.allocCtor = none :=
    absentOf _ (fun _ notMember => entry.localAbsent notMember) (by decide) (by decide)
  have setAbsent : locals initializationIds.ctorSet = none :=
    absentOf _ (fun _ notMember => entry.localAbsent notMember) (by decide) (by decide)
  have block_ne : block4 ≠ block5 := by
    intro same
    exact x4_ne_x5
      (Memory.functionEntry_localBlocksInjective adaptedProgram (dispatcher adaptedProgram) entry
        lookup4 lookup5 same)
  have invariant :=
    Memory.functionEntry_localAllocationInvariant adaptedProgram (dispatcher adaptedProgram) entry
  have entryPreservation :=
    Memory.functionEntry_preservesExistingBlocks adaptedProgram (dispatcher adaptedProgram) entry
  have globalLoad :
      bodyMemory.load .int64 globalBlock 0 = some (.long (taggedWord (7 : UInt32).toNat)) :=
    ((entryPreservation.agrees globalBlock valid).load .int64 0).symm.trans stored
  have globalEvaluation :
      ClightSemantics.EvalExpr callbackModel locals temps bodyMemory
        (.variable boxedConstantIdentifier boxedObjectType)
        (.long (taggedWord (7 : UInt32).toNat)) :=
    have symbolOf :
        ∀ {program : CheckedProgram} {runtime : Runtime.Interface} {identifier : Clight.Ident}
          {block : Block},
          (Global.ofProgram program.input).findSymbol identifier = some block →
            (clightModel program runtime).findSymbol identifier = some block :=
      fun found => found
    have symbolM := symbolOf (runtime := dispatcher adaptedProgram) symbol
    have deref : (clightModel adaptedProgram (dispatcher adaptedProgram)).dereference
        boxedObjectType bodyMemory globalBlock Offset.zero .full
        (.long (taggedWord (7 : UInt32).toNat)) := by
      show Memory.dereferenceLocation boxedObjectType bodyMemory globalBlock Offset.zero .full = _
      exact globalLoad
    .lvalue (.global globalAbsent symbolM) deref
  have cast4 :=
    InitializationTerminalExecution.lp64_objectPointerCast_long adaptedProgram
      (dispatcher adaptedProgram) (taggedWord (7 : UInt32).toNat) bodyMemory
  obtain ⟨memory1, store1⟩ :=
    bodyMemory.store_exists_of_validAccess .int64 block4 0
      (.long (taggedWord (7 : UInt32).toNat))
      (invariant.scalarWritable (chunk := .int64) lookup4 rfl)
  have assign4 :
      Memory.assign adaptedProgram.composites boxedObjectType bodyMemory block4 Offset.zero .full
        (.long (taggedWord (7 : UInt32).toNat)) memory1 := by
    unfold Memory.assign
    exact store1
  have invariant1 := invariant.assign assign4
  have lvalue4 :
      ClightSemantics.EvalLValue callbackModel locals temps bodyMemory
        (.variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType)
        block4 Offset.zero .full := .local lookup4
  obtain ⟨allocatedMemory, allocation⟩ :=
    Runtime.ConstructorAllocationMemory.exists_transition memory1 0 1 0 0
  obtain ⟨savedMemory, save, block5_ne, writable, savedInvariant⟩ :=
    InitializationTerminalExecution.lp64_mkOkSave adaptedProgram (dispatcher adaptedProgram)
      invariant1 allocation lookup5 (.pointer memory1.nextBlock Offset.zero)
  obtain ⟨storedMemory, setterAssignment⟩ :=
    InitializationTerminalExecution.exists_mkOkSetterAssignment adaptedProgram.composites
      dispatcherIds (.long (taggedWord (7 : UInt32).toNat)) writable
  let read4 :=
    InitializationTerminalExecution.lp64_objectLocalReadOfAssign adaptedProgram
      (dispatcher adaptedProgram) lookup4 (value := .long (taggedWord (7 : UInt32).toNat))
      trivial assign4
  obtain ⟨savedRead4⟩ :=
    InitializationTerminalExecution.localReadOfAllocationAndOtherAssign read4 invariant1
      allocation (assignedBlock := block5) (Ne.symm block_ne) save
  let objectRead :=
    InitializationTerminalExecution.lp64_objectLocalReadOfAssign adaptedProgram
      (dispatcher adaptedProgram) lookup5 (value := .pointer memory1.nextBlock Offset.zero)
      trivial save
  let returnRead :=
    InitializationTerminalExecution.localReadOfOtherAssign objectRead block5_ne.symm
      setterAssignment
  have storedInvariant := savedInvariant.assign setterAssignment
  obtain ⟨finalMemory, freed⟩ :=
    storedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective adaptedProgram (dispatcher adaptedProgram) entry)
  have nextEq : memory1.nextBlock = bodyMemory.nextBlock := Memory.State.nextBlock_store store1
  have freshCell : ¬ memory.validBlock memory1.nextBlock := fun validCell => by
    rw [nextEq] at validCell
    exact bodyMemory.validBlock_ne_nextBlock _ (entryPreservation.validBlock validCell) rfl
  have fresh4 : ¬ memory.validBlock block4 := fun valid4 =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals adaptedProgram
      (dispatcher adaptedProgram) entry valid4 lookup4 rfl
  have fresh5 : ¬ memory.validBlock block5 := fun valid5 =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals adaptedProgram
      (dispatcher adaptedProgram) entry valid5 lookup5 rfl
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    ((((entryPreservation.assignLocation fresh4 assign4).trans
        allocation.preservesExistingBlocks).assignLocation fresh5 save).assignLocation
        freshCell setterAssignment).freeList
      (Memory.functionEntry_blocksOfLocalsFresh adaptedProgram (dispatcher adaptedProgram) entry)
      freed
  have cellStored :
      Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
        storedMemory memory1.nextBlock :=
    (allocation.constructorHeaderRelation.assignOther block5_ne save).objectFieldAssignment
      (by decide) setterAssignment
  have fieldStore :
      savedMemory.store .int64 memory1.nextBlock 8 (.long (taggedWord (7 : UInt32).toNat)) =
        some storedMemory :=
    Runtime.objectFieldAssignment_store (index := 0) (by decide) setterAssignment
  have cellAgreement : storedMemory.AgreesAt finalMemory memory1.nextBlock :=
    Memory.State.freeList_agreesAt_of_blocks_ne
      (invariant1.ne_of_mem_blocksOfLocals fun validCell =>
        memory1.validBlock_ne_nextBlock _ validCell rfl)
      freed
  have cellValid : finalMemory.validBlock memory1.nextBlock := by
    have allocated := allocation.validBlock
    unfold Memory.State.validBlock at allocated ⊢
    rw [Memory.State.nextBlock_freeList freed, Memory.State.nextBlock_store fieldStore,
      Memory.nextBlock_assignLocation save]
    exact allocated
  have fieldRead :
      finalMemory.load .int64 memory1.nextBlock 8 =
        some (.long (taggedWord (7 : UInt32).toNat)) := by
    rw [← cellAgreement.load .int64 8, Memory.State.load_store_same fieldStore,
      Memory.decode_encode_of_canonical
        (type := InitializationHeaderClight.objectPointerType LP64ClightContext.context)
        (chunk := .int64) (by rfl)
        (show Scalar.CanonicalFor
            (InitializationHeaderClight.objectPointerType LP64ClightContext.context)
            (Value.long (taggedWord (7 : UInt32).toNat)) from trivial)]
  refine ⟨memory1.nextBlock, finalMemory,
    fun caller result callerLocals callerTemps continuation => ?_,
    freshCell, preservation, cellValid, cellStored.ofAgreesAt cellAgreement, fieldRead⟩
  let pointer : Value := .pointer memory1.nextBlock Offset.zero
  let afterTemps := temps.set boxedInitTemporary pointer
  let allocationTarget :=
    InitializationTerminalExecution.allocationTargetInAdapter adapter initializationBoundary
      (Laws.globalEnvironmentAtEveryMemory adaptedProgram (dispatcher adaptedProgram))
      (Laws.functionClassification adaptedProgram (dispatcher adaptedProgram))
      locals allocAbsent temps memory1
  let setterTarget :=
    InitializationTerminalExecution.setterTargetInAdapter adapter initializationBoundary
      (Laws.globalEnvironmentAtEveryMemory adaptedProgram (dispatcher adaptedProgram))
      (Laws.functionClassification adaptedProgram (dispatcher adaptedProgram))
      locals setAbsent afterTemps savedMemory
  obtain ⟨zeroCast, oneCast⟩ :=
    InitializationTerminalExecution.lp64_mkOkIntegerCasts adaptedProgram
      (dispatcher adaptedProgram) memory1
  have allocationArguments :
      ClightSemantics.EvalExprList callbackModel locals temps memory1
        [.constInt 0 InitializationHeaderClight.signedIntType,
          .constInt 1 InitializationHeaderClight.signedIntType,
          .constInt 0 InitializationHeaderClight.signedIntType]
        [boxedUInt32Type, boxedUInt32Type, boxedUInt32Type] [.int 0, .int 1, .int 0] :=
    .cons .constInt zeroCast (.cons .constInt oneCast (.cons .constInt zeroCast .nil))
  have allocationCall :
      ∀ k : ClightSemantics.Continuation callbackModel,
        ClightSemantics.Step callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.executing leanMainFunction
            (.call (some boxedInitTemporary)
              (.variable initializationIds.allocCtor
                (.function [boxedUInt32Type, boxedUInt32Type, boxedUInt32Type] boxedObjectType
                  Clight.defaultCallingConvention))
              [.constInt 0 InitializationHeaderClight.signedIntType,
                .constInt 1 InitializationHeaderClight.signedIntType,
                .constInt 0 InitializationHeaderClight.signedIntType]) k locals temps memory1)
          (dispatcher adaptedProgram).emptyTrace
          (.calling (InitializationHeaderClight.allocCtorFundef LP64ClightContext.context)
            [.int 0, .int 1, .int 0]
            (.call (some boxedInitTemporary) leanMainFunction locals temps k) memory1) := by
    intro _
    rw [← allocationTarget.calledFunction_eq]
    exact .call allocationTarget.target.classify allocationTarget.target.evaluateFunction
      allocationArguments allocationTarget.target.findFunction
      allocationTarget.target.functionType
  have executeAllocation :
      ∀ k : ClightSemantics.Continuation callbackModel,
        ClightSemantics.Steps callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.calling (InitializationHeaderClight.allocCtorFundef LP64ClightContext.context)
            [.int 0, .int 1, .int 0]
            (.call (some boxedInitTemporary) leanMainFunction locals temps k) memory1)
          [(dispatcher adaptedProgram).emptyTrace, (dispatcher adaptedProgram).emptyTrace]
          (.executing leanMainFunction .skip k locals afterTemps allocatedMemory) := by
    intro k
    exact InitializationTerminalExecution.lp64_mkOkAllocation_steps adaptedProgram
      (dispatcher adaptedProgram) (dataRuntimeIncludes_dispatcher adaptedProgram).constructor
      (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram)) allocation _ _
      locals temps k
  have castPointer :=
    InitializationTerminalExecution.lp64_objectPointerCast_pointer adaptedProgram
      (dispatcher adaptedProgram) memory1.nextBlock Offset.zero allocatedMemory
  have lvalue5 :
      ClightSemantics.EvalLValue callbackModel locals afterTemps allocatedMemory
        (.variable (LP64ClightContext.sourceIdentifier "v___x_5_") boxedObjectType)
        block5 Offset.zero .full := .local lookup5
  have setterArguments :
      ClightSemantics.EvalExprList callbackModel locals afterTemps savedMemory
        [.variable (LP64ClightContext.sourceIdentifier "v___x_5_") boxedObjectType,
          .constInt 0 InitializationHeaderClight.signedIntType,
          .variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType]
        [boxedObjectType, boxedUInt32Type, boxedObjectType]
        [pointer, .int 0, .long (taggedWord (7 : UInt32).toNat)] :=
    .cons objectRead.evaluation
      (InitializationTerminalExecution.lp64_objectPointerCast_pointer adaptedProgram
        (dispatcher adaptedProgram) memory1.nextBlock Offset.zero savedMemory)
      (.cons .constInt
        (InitializationTerminalExecution.lp64_mkOkIntegerCasts adaptedProgram
          (dispatcher adaptedProgram) savedMemory).1
        (.cons savedRead4.evaluation
          (InitializationTerminalExecution.lp64_objectPointerCast_long adaptedProgram
            (dispatcher adaptedProgram) (taggedWord (7 : UInt32).toNat) savedMemory) .nil))
  have setterCall :
      ∀ k : ClightSemantics.Continuation callbackModel,
        ClightSemantics.Step callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.executing leanMainFunction
            (.call none
              (.variable initializationIds.ctorSet
                (.function [boxedObjectType, boxedUInt32Type, boxedObjectType] .void
                  Clight.defaultCallingConvention))
              [.variable (LP64ClightContext.sourceIdentifier "v___x_5_") boxedObjectType,
                .constInt 0 InitializationHeaderClight.signedIntType,
                .variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType])
            k locals afterTemps savedMemory)
          (dispatcher adaptedProgram).emptyTrace
          (.calling (InitializationHeaderClight.ctorSetFundef LP64ClightContext.context)
            [pointer, .int 0, .long (taggedWord (7 : UInt32).toNat)]
            (.call none leanMainFunction locals afterTemps k) savedMemory) := by
    intro _
    rw [← setterTarget.calledFunction_eq]
    exact .call setterTarget.target.classify setterTarget.target.evaluateFunction
      setterArguments setterTarget.target.findFunction setterTarget.target.functionType
  have executeSetter :
      ∀ k : ClightSemantics.Continuation callbackModel,
        ClightSemantics.Steps callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.calling (InitializationHeaderClight.ctorSetFundef LP64ClightContext.context)
            [pointer, .int 0, .long (taggedWord (7 : UInt32).toNat)]
            (.call none leanMainFunction locals afterTemps k) savedMemory)
          [(dispatcher adaptedProgram).emptyTrace, (dispatcher adaptedProgram).emptyTrace]
          (.executing leanMainFunction .skip k locals afterTemps storedMemory) := by
    intro k
    exact InitializationTerminalExecution.lp64_mkOkSetter_steps adaptedProgram
      (dispatcher adaptedProgram) (dataRuntimeIncludes_dispatcher adaptedProgram).constructor
      (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram)) setterAssignment _
      locals afterTemps k
  have returnEvaluation := returnRead.evaluation (temps := afterTemps)
  have returnCast :=
    InitializationTerminalExecution.lp64_objectPointerCast_pointer adaptedProgram
      (dispatcher adaptedProgram) memory1.nextBlock Offset.zero storedMemory
  have body :
      leanMainFunction.body =
        .label (LP64ClightContext.sourceIdentifier "_start")
          (.sequence
            (.sequence .skip
              (.assign (.variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType)
                (.variable boxedConstantIdentifier boxedObjectType)))
            (.sequence
              (.sequence
                (.sequence .skip
                  (.call (some boxedInitTemporary)
                    (.variable initializationIds.allocCtor
                      (.function [boxedUInt32Type, boxedUInt32Type, boxedUInt32Type]
                        boxedObjectType Clight.defaultCallingConvention))
                    [.constInt 0 InitializationHeaderClight.signedIntType,
                      .constInt 1 InitializationHeaderClight.signedIntType,
                      .constInt 0 InitializationHeaderClight.signedIntType]))
                (.assign (.variable (LP64ClightContext.sourceIdentifier "v___x_5_")
                  boxedObjectType) (.tempVariable boxedInitTemporary boxedObjectType)))
              (.sequence
                (.sequence .skip
                  (.call none
                    (.variable initializationIds.ctorSet
                      (.function [boxedObjectType, boxedUInt32Type, boxedObjectType] .void
                        Clight.defaultCallingConvention))
                    [.variable (LP64ClightContext.sourceIdentifier "v___x_5_") boxedObjectType,
                      .constInt 0 InitializationHeaderClight.signedIntType,
                      .variable (LP64ClightContext.sourceIdentifier "v___x_4_") boxedObjectType]))
                (.sequence .skip
                  (.return (some (.variable (LP64ClightContext.sourceIdentifier "v___x_5_")
                    boxedObjectType))))))) := rfl
  clear symbol stored globalLoad absentOf fieldRead fieldStore nextEq cellAgreement cellValid
    cellStored preservation fresh4 fresh5 freshCell storedInvariant x4_ne_x5 declarations valid
    zeroCast oneCast store1 writable entryPreservation invariant invariant1 savedInvariant
  clight_steps [entry, body, lvalue4, globalEvaluation, cast4, assign4, allocationCall,
    executeAllocation, lvalue5, castPointer, save, setterCall, executeSetter]

/--
The callback `run_main(argc, argv)` over the dispatcher, from a memory in which the global
`lp_certiLean_main___boxed__const__1` holds the boxed `7`, returns the object of
`leanMain_run` and records 35 empty traces.
-/
theorem runMain_run (argc argv : Value) {memory : Memory.State} {globalBlock : Block}
    (symbol :
      (Global.ofProgram adaptedProgram.input).findSymbol boxedConstantIdentifier =
        some globalBlock)
    (valid : memory.validBlock globalBlock)
    (stored : memory.load .int64 globalBlock 0 = some (.long (taggedWord (7 : UInt32).toNat))) :
    ∃ block finalMemory,
      ClightSemantics.Steps callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.calling (.internal runMainFunction) [argc, argv] .stop memory)
          (List.replicate 35 (dispatcher adaptedProgram).emptyTrace)
          (.returning (.pointer block Offset.zero) .stop finalMemory) ∧
        ¬ memory.validBlock block ∧
        memory.PreservesExistingBlocks finalMemory ∧
        finalMemory.validBlock block ∧
        Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
          finalMemory block ∧
        finalMemory.load .int64 block 8 = some (.long (taggedWord (7 : UInt32).toNat)) := by
  have declarations :
      runMainFunction.parameters ++ runMainFunction.variables =
        [(LP64ClightContext.sourceIdentifier "argc", .int .i32 .signed Clight.noAttr),
          (LP64ClightContext.sourceIdentifier "argv",
            .pointer (.pointer (.int .i8 .signed Clight.noAttr) Clight.noAttr) Clight.noAttr)] :=
    rfl
  have argc_ne_argv :
      LP64ClightContext.sourceIdentifier "argc" ≠ LP64ClightContext.sourceIdentifier "argv" := by
    intro same
    exact (by decide : "argc" ≠ "argv") (LP64ClightContext.sourceIdentifier_injective same)
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty adaptedProgram (dispatcher adaptedProgram) runMainFunction
      [argc, argv] memory
      (by
        rw [declarations]
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        exact ⟨argc_ne_argv, not_false⟩)
      (by
        intro parameter member
        simp only [runMainFunction, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact .int _ _ _
        · exact .pointer _ _)
      rfl
  have leanAbsent : locals (LP64ClightContext.sourceIdentifier "_lean_main") = none := by
    apply entry.localAbsent
    rw [declarations]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (same | same)
    · exact (by decide : "_lean_main" ≠ "argc")
        (LP64ClightContext.sourceIdentifier_injective same)
    · exact (by decide : "_lean_main" ≠ "argv")
        (LP64ClightContext.sourceIdentifier_injective same)
  have invariant :=
    Memory.functionEntry_localAllocationInvariant adaptedProgram (dispatcher adaptedProgram) entry
  have entryPreservation :=
    Memory.functionEntry_preservesExistingBlocks adaptedProgram (dispatcher adaptedProgram) entry
  have globalAgrees := entryPreservation.agrees globalBlock valid
  obtain ⟨cell, leanMemory, leanSteps, cellFresh, leanPreservation, cellValid, cellHeader,
      cellField⟩ :=
    leanMain_run symbol (entryPreservation.validBlock valid)
      ((globalAgrees.load .int64 0).symm.trans stored)
  have leanInvariant := invariant.ofPreservesExistingBlocks leanPreservation
  obtain ⟨finalMemory, freed⟩ :=
    leanInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective adaptedProgram (dispatcher adaptedProgram) entry)
  have cellAgreement : leanMemory.AgreesAt finalMemory cell :=
    Memory.State.freeList_agreesAt_of_blocks_ne (invariant.ne_of_mem_blocksOfLocals cellFresh)
      freed
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    (entryPreservation.trans leanPreservation).freeList
      (Memory.functionEntry_blocksOfLocalsFresh adaptedProgram (dispatcher adaptedProgram) entry)
      freed
  have finalValid : finalMemory.validBlock cell := by
    unfold Memory.State.validBlock at cellValid ⊢
    rw [Memory.State.nextBlock_freeList freed]
    exact cellValid
  let leanTarget :
      GeneratedMainSimulation.ResolvedGlobalCallTarget callbackModel locals temps bodyMemory
        (LP64ClightContext.sourceIdentifier "_lean_main") [] boxedObjectType
        Clight.defaultCallingConvention :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (((Laws.globalEnvironmentAtEveryMemory adaptedProgram (dispatcher adaptedProgram)).atMemory
          bodyMemory).resolveFunctionMemberWithoutLocals
        adapter.definitionNamesNodup
        (adapter.originalDefinition_mem (mem_of_lookup leanMain_lookup)))
      leanAbsent rfl
      ((Laws.functionClassification adaptedProgram
        (dispatcher adaptedProgram)).classifyFunctionType _ _ _)
  have calledEq : leanTarget.calledFunction = .internal leanMainFunction := rfl
  have leanCall :
      ∀ k : ClightSemantics.Continuation callbackModel,
        ClightSemantics.Step callbackModel
          (Laws.Clight1FunctionEntry adaptedProgram (dispatcher adaptedProgram))
          (.executing runMainFunction
            (.call (some boxedInitTemporary)
              (.variable (LP64ClightContext.sourceIdentifier "_lean_main")
                (.function [] boxedObjectType Clight.defaultCallingConvention)) [])
            k locals temps bodyMemory)
          (dispatcher adaptedProgram).emptyTrace
          (.calling (.internal leanMainFunction) []
            (.call (some boxedInitTemporary) runMainFunction locals temps k) bodyMemory) := by
    intro _
    rw [← calledEq]
    exact .call leanTarget.classify leanTarget.evaluateFunction .nil leanTarget.findFunction
      leanTarget.functionType
  have leanExecution := leanSteps runMainFunction boxedInitTemporary locals temps
    (.sequence (.return (some (.tempVariable boxedInitTemporary boxedObjectType))) .stop)
  have returnCast :=
    InitializationTerminalExecution.lp64_objectPointerCast_pointer adaptedProgram
      (dispatcher adaptedProgram) cell Offset.zero leanMemory
  have body :
      runMainFunction.body =
        .sequence
          (.sequence .skip
            (.call (some boxedInitTemporary)
              (.variable (LP64ClightContext.sourceIdentifier "_lean_main")
                (.function [] boxedObjectType Clight.defaultCallingConvention)) []))
          (.return (some (.tempVariable boxedInitTemporary boxedObjectType))) := rfl
  refine ⟨cell, finalMemory, ?_, fun valid' => cellFresh (entryPreservation.validBlock valid'),
    preservation, finalValid, cellHeader.ofAgreesAt cellAgreement,
    (cellAgreement.load .int64 8).symm.trans cellField⟩
  clear symbol stored valid globalAgrees cellField cellHeader cellValid finalValid cellAgreement
    preservation leanPreservation leanInvariant invariant entryPreservation declarations
    argc_ne_argv
  clight_steps [entry, body, leanCall, leanExecution, returnCast, freed]

/-- A member of a list with distinct keys is what `List.lookup` finds under its key. -/
theorem lookup_eq_of_mem {definitions : List (Clight.Ident × Clight.GlobDef)}
    {name : Clight.Ident} {definition : Clight.GlobDef}
    (nodup : (definitions.map Prod.fst).Nodup) (member : (name, definition) ∈ definitions) :
    definitions.lookup name = some definition := by
  induction definitions with
  | nil => cases member
  | cons head tail ih =>
      obtain ⟨key, value⟩ := head
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp member with head_eq | tail_mem
      · cases head_eq
        exact List.lookup_cons_self
      · have name_ne : name ≠ key := by
          rintro rfl
          exact nodup.1 (List.mem_map.mpr ⟨_, tail_mem, rfl⟩)
        rw [List.lookup_cons, show (name == key) = false by simpa using name_ne]
        exact ih nodup.2 tail_mem

/-- The selected `run_main` occurrence of `adapter` is named `run_main`. -/
theorem runMainOccurrence_identifier :
    adapter.runMainOccurrence.identifier = LP64ClightContext.sourceIdentifier "run_main" :=
  Option.some.inj (adapter.runMainOccurrence.identifier_eq.symm.trans (by kernel_rfl))

/-- The selected `run_main` occurrence of `adapter` is `runMainFunction`. -/
theorem runMainOccurrence_function :
    adapter.runMainOccurrence.loweredFunction.function = runMainFunction := by
  have member := adapter.runMainOccurrence.definitionMember
  rw [runMainOccurrence_identifier] at member
  have found := lookup_eq_of_mem executable.assembled.definitionNamesNodup member
  rw [runMain_lookup] at found
  injection found with found
  injection found with found
  injection found with found
  exact found.symm

open CertiLean.EmitC.RunMainCallbackExecution in
/--
The callback execution of the selected `run_main` over `runtimeInterface` and its
`lean_run_main` call, under the post-callback relation `postCallbackEq` (equal memories), from
every memory in which the global `lp_certiLean_main___boxed__const__1` holds the boxed `7`:
the result points to a fresh constructor object whose field holds the boxed `7`.
-/
theorem runMain_callback (argc argv : Value) {memory : Memory.State} {globalBlock : Block}
    (symbol : (Global.ofProgram adaptedProgram.input).findSymbol boxedConstantIdentifier =
      some globalBlock)
    (valid : memory.validBlock globalBlock)
    (stored : memory.load .int64 globalBlock 0 = some (.long (taggedWord (7 : UInt32).toNat))) :
    ∃ (callback : CallbackExecution adapter
        (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface) argc argv memory)
      (_ : ExternalExecution
        (Runtime.RunMainRuntimeLayer.postCallbackEq adaptedProgram runtimeInterface) callback)
      (block : Block),
      callback.resultValue = .pointer block Offset.zero ∧
        ¬ memory.validBlock block ∧
        memory.PreservesExistingBlocks callback.callbackMemory ∧
        callback.callbackMemory.validBlock block ∧
        Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
          callback.callbackMemory block ∧
        callback.callbackMemory.load .int64 block 8 =
          some (.long (taggedWord (7 : UInt32).toNat)) := by
  obtain ⟨block, finalMemory, steps, fresh, preservation, validFinal, header, field⟩ :=
    runMain_run argc argv symbol valid stored
  rw [← runMainOccurrence_function] at steps
  exact ⟨Runtime.RunMainRuntimeLayer.callbackExecution (base := dispatcher adaptedProgram)
      (externalCall := runtimeInterface.externalCall) adapter
      (fun call => Or.inl (Or.inl call)) (globalEnvironmentLaws.atMemory memory) steps,
    Runtime.RunMainRuntimeLayer.externalExecution (base := dispatcher adaptedProgram)
      (externalCall := runtimeInterface.externalCall) adapter
      (fun call => Or.inl (Or.inl call)) (fun call => Or.inl (Or.inr call))
      (globalEnvironmentLaws.atMemory memory) steps (fun _ _ => rfl),
    block, rfl, fresh, preservation, validFinal, header, field⟩

open CertiLean.EmitC.RunMainCallbackExecution in
/--
ExitSeven's generated `main` from `initialMemory` up to the return of `lean_run_main`, over
`runtimeInterface`: the initialization prefix and the success-branch statements before
`lean_run_main` with their cell frames (`beforeRunMain_nonempty`), then the callback execution of
the selected `run_main` on `argc = 0` and the `argv` returned by `lean_setup_args`, from the
memory before `lean_run_main`, and the `lean_run_main` call under `postCallbackEq`
(`runMain_callback`). The callback returns a pointer to a fresh constructor object whose field
holds the boxed `7`. These are the fields `initialization`, `initializationFrames`, `before`,
`successFrames`, `callback`, `postCallback` and `externalExecution` of
`InitializedRun bodySetting runtimeInterface`.
-/
theorem runMainPrefix_nonempty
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
          initialization.finalMemory)
      (callback : CallbackExecution adapter
        (Laws.Clight1FunctionEntry adaptedProgram runtimeInterface)
        ((clightModel adaptedProgram runtimeInterface).intValue 0)
        initialization.setup.convertedValue before.taskMemory)
      (_ : ExternalExecution
        (Runtime.RunMainRuntimeLayer.postCallbackEq adaptedProgram runtimeInterface) callback)
      (block : Block),
      GeneratedMainArgumentPreservation.InitializationCallFrames functionEntryResources
          initialization ∧
        GeneratedMainArgumentPreservation.SuccessCallFrames functionEntryResources
          initialization.finalMemory before.conditionMemory before.decrementMemory
          before.taskMemory ∧
        Memory.LocalAllocationInvariant adaptedProgram.composites
          functionEntryResources.allocationResources.locals before.taskMemory ∧
        callback.resultValue = .pointer block Offset.zero ∧
        ¬ before.taskMemory.validBlock block ∧
        before.taskMemory.PreservesExistingBlocks callback.callbackMemory ∧
        callback.callbackMemory.validBlock block ∧
        Runtime.ConstructorHeaderRelation ⟨.singleThreaded 1, 0, 1⟩ 1 0 0
          callback.callbackMemory block ∧
        callback.callbackMemory.load .int64 block 8 =
          some (.long (taggedWord (7 : UInt32).toNat)) := by
  obtain ⟨initialization, before, frames, successFrames, taskInvariant, global⟩ :=
    beforeRunMain_nonempty functionEntryResources continuation
  have symbolOf :
      ∀ {program runtime locals}
        (resolution : LeanObjectTagClight.GlobalVariableResolution (clightModel program runtime)
          locals boxedConstantIdentifier boxedConstantVariable),
        (Global.ofProgram program.input).findSymbol boxedConstantIdentifier =
          some resolution.block :=
    fun resolution => resolution.symbol
  have symbol := symbolOf (boxedConstantResolution initialMemory)
  obtain ⟨valid, stored⟩ := global _ symbol
  obtain ⟨callback, external, block, result_eq, fresh, preservation, validFinal, header, field⟩ :=
    runMain_callback ((clightModel adaptedProgram runtimeInterface).intValue 0)
      initialization.setup.convertedValue symbol valid stored
  exact ⟨initialization, before, callback, external, block, frames, successFrames, taskInvariant,
    result_eq, fresh, preservation, validFinal, header, field⟩

/-- The source object `IO.Result.ok 7`: a single-threaded constructor with tag 0 and one
object field, the boxed `7`. -/
def resultObject : CertiLean.Runtime.HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 1 }
  payload := .constructor [.tagged 7] [] []

/-- The source state after `run_main`: the empty state with `resultObject` at address 0. -/
def resultState : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate resultObject).1

/-- `resultState` is well formed under `RuntimeLimits.lean64`: its one object `resultObject`, at
address 0, lies below `next` and is valid under those limits. -/
theorem resultState_wellFormed : resultState.WellFormed RuntimeLimits.lean64 :=
  CertiLean.Runtime.State.allocate_wellFormed _ _
    ⟨(fun _ _ lookup => by
        simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup),
      (fun _ _ lookup => by
        simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup)⟩
    (by
      simp [CertiLean.Runtime.HeapObject.Valid, resultObject, CertiLean.Runtime.RefCount.Live,
        CertiLean.Runtime.allObjectValues, RuntimeLimits.lean64,
        CertiLean.Runtime.Value.IsObject])

/-- Address 0 to `block`, address `n + 1` to the block `n + 1` past `frontier`. -/
def resultBlocks (block frontier : Block) (below : block.toNat < frontier.toNat) : Runtime.BlockMap where
  block address := if address = 0 then block else FrontendHelpers.positiveAdvance frontier address
  injective := by
    intro left right equal
    by_cases leftZero : left = 0 <;> by_cases rightZero : right = 0 <;>
      simp only [leftZero, rightZero, ↓reduceIte] at equal
    · exact leftZero.trans rightZero.symm
    · have := congrArg Clight.Positive.toNat equal
      rw [FrontendHelpers.positiveAdvance_toNat] at this
      omega
    · have := congrArg Clight.Positive.toNat equal
      rw [FrontendHelpers.positiveAdvance_toNat] at this
      omega
    · exact FrontendHelpers.positiveAdvance_injective _ equal


open CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain in
open CertiLean.CompCert.V318.Concrete.Runtime (BlockMap ValueRelation LocalBlock
  CallerFrameStateRelation) in
/--
The run of ExitSeven's generated `main` from `initialMemory` over `runtimeInterface`, from the
entry `functionEntryResources`, with the undefined temporaries of `main`: an
`InitializedRun bodySetting runtimeInterface`. Its first seven fields come from
`runMainPrefix_nonempty`. The callback result, a pointer to offset 0 of a fresh block, is stored
into `res`. The source state is `resultState`, with `IO.Result.ok 7` (`resultObject`) at
address 0, which `resultBlocks` maps to the callback's block. Its shape is the exit code `7`
(`entryPoint_hasExitCode`), so every value it allows `main` to return is the `int` 7. The final
`lean_dec_ref(res)` releases the cell (`resultDecrement`). The runtime contract and
`lean_io_result_show_error` come from `runtimeConfiguration`.
-/
theorem initializedRun_exists
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources loweringData
        (clightModel adaptedProgram runtimeInterface)
        (allocator adaptedProgram runtimeInterface) (.long 0) initialMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel adaptedProgram runtimeInterface)) :
    ∃ run : Body.InitializedRun bodySetting runtimeInterface functionEntryResources
        continuation
        (ClightSemantics.createUndefinedTemps (clightModel adaptedProgram runtimeInterface)
          adapter.occurrence.loweredFunction.function.temporaries),
      ∀ returned, run.shape.Returns returned → returned = Value.int 7 := by
  obtain ⟨initialization, before, callback, external, block, frames, successFrames, taskInvariant,
      result_eq, fresh, preservation, validFinal, header, field⟩ :=
    runMainPrefix_nonempty functionEntryResources continuation
  let locals := functionEntryResources.allocationResources.locals
  have callbackInvariant :
      Memory.LocalAllocationInvariant adaptedProgram.composites locals callback.callbackMemory :=
    taskInvariant.ofPreservesExistingBlocks preservation
  have finalMemory_eq : callback.callbackMemory = external.finalMemory :=
    external.postCallbackMemory
  have finalInvariant :
      Memory.LocalAllocationInvariant adaptedProgram.composites locals external.finalMemory :=
    finalMemory_eq ▸ callbackInvariant
  have resultLookup := functionEntryResources.allocationResources.resultLookup
  obtain ⟨assignedMemory, store⟩ :=
    external.finalMemory.store_exists_of_validAccess .int64
      functionEntryResources.allocationResources.resultBlock 0 callback.resultValue
      (finalInvariant.scalarWritable (chunk := .int64) resultLookup rfl)
  have notLocal : ¬ LocalBlock locals block := by
    rintro ⟨identifier, type, lookup⟩
    exact fresh (taskInvariant.blockValid lookup)
  have resultBlock_ne : functionEntryResources.allocationResources.resultBlock ≠ block := by
    intro same
    exact notLocal ⟨_, _, same ▸ resultLookup⟩
  have agreement : external.finalMemory.AgreesAt assignedMemory block :=
    Memory.State.store_agreesAt_of_ne resultBlock_ne.symm store
  have validAssigned : assignedMemory.validBlock block := by
    change block.toNat < assignedMemory.nextBlock.toNat
    rw [Memory.State.nextBlock_store store, ← finalMemory_eq]
    exact validFinal
  have below : block.toNat < callback.callbackMemory.nextBlock.toNat := validFinal
  let blocks := resultBlocks block callback.callbackMemory.nextBlock below
  have avoids : blocks.Avoids (LocalBlock locals) := by
    intro address
    by_cases zero : address = 0
    · subst zero
      exact notLocal
    · rintro ⟨identifier, type, lookup⟩
      have valid := callbackInvariant.blockValid lookup
      change (if address = 0 then block else
        FrontendHelpers.positiveAdvance callback.callbackMemory.nextBlock address).toNat <
          callback.callbackMemory.nextBlock.toNat at valid
      simp only [zero, ↓reduceIte, FrontendHelpers.positiveAdvance_toNat] at valid
      omega
  have fieldRead :
      Memory.dereference
        Laws.GeneratedMain.Clight1Execution.ids.projection.objectPointerType
        callback.callbackMemory block (Runtime.Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord 7)) := field
  have heapRelation :
      Runtime.ConstructorHeapRelation
        Laws.GeneratedMain.Clight1Execution.ids.projection blocks
        resultState.heap callback.callbackMemory := by
    intro address object objectFields usizeFields scalarBytes lookup payload
    by_cases zero : address = 0
    · subst zero
      obtain rfl : resultObject = object :=
        Option.some.inj ((CertiLean.Runtime.State.allocate_lookup _ _).symm.trans lookup)
      obtain ⟨rfl, rfl, rfl⟩ :
          [CertiLean.Runtime.Value.tagged 7] = objectFields ∧ [] = usizeFields ∧
            [] = scalarBytes := by
        simp only [resultObject, CertiLean.Runtime.Payload.constructor.injEq] at payload
        exact ⟨payload.1, payload.2.1, payload.2.2⟩
      exact
        { validBlock := validFinal
          tagFits := by decide
          tagRead := Runtime.DecRefRuntimeLayer.tagRead_of_headerLoad header.headerWordRead (by decide)
          objectFieldRead := by
            intro index sourceValue member
            cases index with
            | zero =>
                obtain rfl : CertiLean.Runtime.Value.tagged 7 = sourceValue :=
                  Option.some.inj member
                exact ⟨_, .tagged 7 (by decide), fieldRead⟩
            | succ index => simp at member }
    · have none : resultState.heap address = none :=
        (CertiLean.Runtime.State.allocate_preserves_lookup _ _ address zero).trans rfl
      rw [none] at lookup
      cases lookup
  have stateRelation :
      CallerFrameStateRelation Laws.GeneratedMain.Clight1Execution.ids.projection blocks
        adaptedProgram.composites locals resultState callback.callbackMemory :=
    { constructors :=
        { sourceWellFormed := resultState_wellFormed
          avoidsReserved := avoids
          constructors := heapRelation }
      callerLocals := callbackInvariant }
  have resultRelation : ValueRelation blocks (.heap 0) callback.resultValue := by
    rw [result_eq]
    exact .heap 0
  exact ⟨
    { initialization := initialization
      initializationFrames := frames
      before := before
      successFrames := successFrames
      callback := callback
      postCallback := Runtime.RunMainRuntimeLayer.postCallbackEq adaptedProgram runtimeInterface
      externalExecution := external
      resultCasted := by
        rw [result_eq]
        intro _
        rfl
      assignedMemory := assignedMemory
      assignResult := store
      postCallbackPreserves :=
        Runtime.RunMainRuntimeLayer.postCallbackEq_preservesExistingBlocks adaptedProgram
          runtimeInterface
      blocks := blocks
      sourceState := resultState
      stateRelation := stateRelation
      sourceResult := .heap 0
      sourceView := .ok (.tagged 7)
      sourceRepresentation :=
        { address := 0
          object := resultObject
          result_eq := rfl
          lookup := CertiLean.Runtime.State.allocate_lookup _ _
          payload := rfl
          tag_eq := rfl }
      resultRelation := resultRelation
      shape := .exitCode entryPoint_hasExitCode 7
      runtimeContract := runtimeContract
      showError := fun representation => showError representation
      decrement := by
        rw [result_eq]
        exact resultDecrement (header.ofAgreesAt (finalMemory_eq ▸ agreement))
          ((agreement.load .int64 8).symm.trans (finalMemory_eq ▸ field)) (by decide)
          validAssigned notLocal }, fun _ returns => by exact returns⟩
end CertiLean.EndToEnd.ExitSeven
