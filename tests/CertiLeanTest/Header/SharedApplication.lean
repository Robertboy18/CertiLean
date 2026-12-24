/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Header.Inline.CallSiteFixed
import CertiLeanTest.Header.OwnedApplication

/-!
# NON-VACUITY of the shared application leaves

* `sharedFunction_computes`: the body
  `t = lean_alloc_closure(c, 2, 1); lean_closure_set(t, 0, a); lean_inc(t);`
  `s = lean_apply_1(t, b); r = lean_apply_1(t, b); return r` `Computes` `a` from every memory at
  `ClosureApplicationRuntimeLayer.extend sharedProgram (dispatcher sharedProgram)`, when `c`
  points to `first(x, y) { return x; }` and `a` is a scalar (an odd word):
  `computes_of_callsReturnOwned` with `allocation_externalCall`, `CallsReturnOwned.setter`,
  `CallsReturnOwned.incRef` (the count of the closure becomes 2),
  `CallsReturnOwned.applyOneShared` (the shared rule: `first` runs, the count becomes 1) and
  `CallsReturnOwned.applyOneExclusive` (the exclusive rule: `first` runs, the block is freed).
  `ClosureAt` is the closure object the steps pass on.
* `exists_firstBlock`, `sharedFunction_computes_some`: the block of `first` exists, so the
  premise of `sharedFunction_computes` holds.

This covers one program: it shows that the premises of the leaves are satisfiable together.

Here `Computes` is: for every initial memory there exists a final memory preserving its existing
blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. Nothing is said about the other executions.
-/

namespace CertiLeanTest.Header.SharedApplication

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline
open CertiLeanTest.Header.OwnedApplication (closureId fixedId appliedId closureTemp resultTemp
  allocId setId applyId firstId firstFunction)

/-- The global definition of `lean_inc`, the function `shared` and its temporary `s`. -/
abbrev incId : Clight.Ident := .bit1 (.bit0 (.bit1 .one))
@[inherit_doc incId] abbrev sharedId : Clight.Ident := .bit0 (.bit1 (.bit1 .one))
@[inherit_doc incId] abbrev sharedTemp : Clight.Ident := .bit1 (.bit1 (.bit1 .one))

/-- The type of the arguments and results. -/
abbrev objectType : Clight.CType := ExternalCallTotal.objectType

/-- `lean_object *shared(lean_object *c, lean_object *a, lean_object *b) { t =
lean_alloc_closure(c, 2, 1); lean_closure_set(t, 0, a); lean_inc(t); s = lean_apply_1(t, b);
r = lean_apply_1(t, b); return r; }`: the closure of `c` of arity 2 with the fixed argument `a`,
applied to `b` twice, first shared (count 2) and then exclusive (count 1). -/
def sharedFunction : Clight.Function where
  returnType := objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(closureId, objectType), (fixedId, objectType), (appliedId, objectType)]
  variables := []
  temporaries := [(closureTemp, objectType), (sharedTemp, objectType), (resultTemp, objectType)]
  body := .sequence
    (.call (some closureTemp)
      (.variable allocId (.function PartialApplicationHeaderClight.allocationParameters
        objectType Clight.defaultCallingConvention))
      [.variable closureId objectType,
        .constInt 2 RuntimeHeaderClight.uint32Type, .constInt 1 RuntimeHeaderClight.uint32Type])
    (.sequence
      (.call none
        (.variable setId (.function (RuntimeHeaderClight.objectSetParameters
          LP64ClightContext.context) .void Clight.defaultCallingConvention))
        [.tempVariable closureTemp objectType, .constInt 0 RuntimeHeaderClight.uint32Type,
          .variable fixedId objectType])
      (.sequence
        (.call none (.variable incId (.function [objectType] .void Clight.defaultCallingConvention))
          [.tempVariable closureTemp objectType])
        (.sequence
          (.call (some sharedTemp)
            (.variable applyId (.function (List.replicate 2 objectType) objectType
              Clight.defaultCallingConvention))
            [.tempVariable closureTemp objectType, .variable appliedId objectType])
          (.sequence
            (.call (some resultTemp)
              (.variable applyId (.function (List.replicate 2 objectType) objectType
                Clight.defaultCallingConvention))
              [.tempVariable closureTemp objectType, .variable appliedId objectType])
            (.return (some (.tempVariable resultTemp objectType)))))))

/-- The program of `shared`, `first` and the header declarations of `lean_alloc_closure`,
`lean_closure_set`, `lean_apply_1` and `lean_inc`. -/
def sharedInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(allocId, .function (.external
        (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
        PartialApplicationHeaderClight.allocationParameters objectType
        Clight.defaultCallingConvention)),
      (setId, .function (.external
        (ClosureRuntimeLayer.setterExternal LP64ClightContext.context)
        (RuntimeHeaderClight.objectSetParameters LP64ClightContext.context) .void
        Clight.defaultCallingConvention)),
      (applyId, .function (.external
        (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
        (List.replicate 2 objectType) objectType Clight.defaultCallingConvention)),
      (incId, .function (.external
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
        [objectType] .void Clight.defaultCallingConvention)),
      (firstId, .function (.internal firstFunction)),
      (sharedId, .function (.internal sharedFunction))]
  publicNames := []
  main := sharedId

/-- The checked program of `sharedInput`. -/
def sharedProgram : CheckedProgram where
  input := sharedInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of the test: the dispatcher with the rules of `lean_apply_1`. -/
abbrev sharedRuntime : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend sharedProgram (dispatcher sharedProgram)

set_option maxRecDepth 8000 in
/-- `first` has an execution returning its first argument at the silent dispatcher. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem firstFunction_computes (fixed applied : UInt64) :
    Computes sharedProgram (dispatcher sharedProgram).silent firstFunction
      [.long fixed, .long applied] (.long fixed) := by
  refine computes_of_callsReturnFrom
    (var := declaredParameterValue? firstFunction.parameters [.long fixed, .long applied])
    (by decide)
    (fun _ member => by
      simp only [firstFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
    fun _ => ⟨fun _ var _ =>
      var = declaredParameterValue? firstFunction.parameters [.long fixed, .long applied], rfl, ?_⟩
  exact .tail fun _ _ _ hS => by subst hS; rfl

/-- The closure object at `closure` in `memory`: the count word `count`, the closure tag, arity 2,
one fixed argument `.long fixed`, the function pointer `function`, the size word and the freeable
range of `lean_alloc_closure`, and a writable count word. -/
structure ClosureAt (memory : Memory.State) (closure : Block) (count : UInt32) (function : Value)
    (fixed : UInt64) : Prop where
  countRead : memory.load .int32 closure 0 = some (.int count)
  tagRead : ClosureTagRead memory closure
  arityRead : memory.load .int16Unsigned closure 16 = some (halfwordValue 2)
  fixedCountRead : memory.load .int16Unsigned closure 18 = some (halfwordValue 1)
  functionRead : memory.load .int64 closure 8 = some function
  argumentRead : memory.load .int64 closure (closureArgumentOffset 0) = some (.long fixed)
  sizeWordRead :
    memory.load .int64 closure (-8) = some (.long (Offset.ofInt (closureAllocationBytes 1)))
  freeable :
    memory.rangePermission .current closure (-8) (closureAllocationBytes 1) .freeable = true
  countWritable : memory.validAccess .int32 closure 0 .writable = true
  valid : memory.validBlock closure

/-- After `lean_alloc_closure(c, 2, 1)` and the store of `.long fixed` into its slot 0, the new
block is the closure object with count 1. -/
theorem ClosureAt.of_allocation {memory allocated stored : Memory.State} {function : Value}
    {fixed : UInt64}
    (allocation : closureAllocationMemory memory function 2 1 = some allocated)
    (store : allocated.store .int64 memory.nextBlock (closureArgumentOffset 0) (.long fixed) =
      some stored)
    (functionRead : allocated.load .int64 memory.nextBlock 8 = some function) :
    ClosureAt stored memory.nextBlock 1 function fixed where
  countRead := by
    rw [Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset])]
    exact closureAllocationMemory_referenceCountRead allocation
  tagRead := ClosureTagRead.of_load_eq
    ⟨_, closureAllocationMemory_headerRead allocation, extractBitfield_closureHeaderWord⟩
    (Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset]))
  arityRead := by
    rw [Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset])]
    exact closureAllocationMemory_arityRead allocation
  fixedCountRead := by
    rw [Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset])]
    exact closureAllocationMemory_fixedCountRead allocation
  functionRead := by
    rw [Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset])]
    exact functionRead
  argumentRead := by
    rw [Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical (type := .pointer .void Clight.noAttr)
        (chunk := .int64) (value := .long fixed) (by rfl) trivial]
  sizeWordRead := by
    rw [Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset])]
    exact closureAllocationMemory_sizeWordRead allocation
  freeable := by
    rw [Memory.State.rangePermission_store store]
    exact closureAllocationMemory_freeable allocation
  countWritable := by
    rw [Memory.State.validAccess_store store, closureAllocationMemory_validAccess allocation]
    exact memory.allocate_validAccess (-8) (closureAllocationBytes 1) .int32 0 .writable
      (by decide) (by simp [closureAllocationBytes, Memory.chunkSize, closureArgumentOffset])
      (by simp [Memory.aligned, Memory.chunkAlignment])
  valid := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store store]
    exact closureAllocationMemory_validBlock allocation

/-- A store of a count word keeps the closure object, with the new count. -/
theorem ClosureAt.storeCount {memory stored : Memory.State} {closure : Block} {count : UInt32}
    {function : Value} {fixed : UInt64} (object : ClosureAt memory closure count function fixed)
    {count' : UInt32} (store : memory.store .int32 closure 0 (.int count') = some stored) :
    ClosureAt stored closure count' function fixed where
  countRead := by
    rw [Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical (type := CtorReleaseHeaderClight.signedIntType)
        (chunk := .int32) (value := .int count') rfl rfl]
  tagRead := object.tagRead.of_load_eq
    (Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize]))
  arityRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.arityRead
  fixedCountRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.fixedCountRead
  functionRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.functionRead
  argumentRead := by
    rw [Memory.State.load_store_other_same_block store
      (by simp [Memory.chunkSize, closureArgumentOffset])]
    exact object.argumentRead
  sizeWordRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.sizeWordRead
  freeable := by
    rw [Memory.State.rangePermission_store store]
    exact object.freeable
  countWritable := by
    rw [Memory.State.validAccess_store store]
    exact object.countWritable
  valid := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store store]
    exact object.valid

/-- A later memory that preserves the existing blocks keeps the closure object. -/
theorem ClosureAt.preserved {memory later : Memory.State} {closure : Block} {count : UInt32}
    {function : Value} {fixed : UInt64} (object : ClosureAt memory closure count function fixed)
    (preservation : memory.PreservesExistingBlocks later) :
    ClosureAt later closure count function fixed := by
  have agrees := preservation.agrees closure object.valid
  exact
    { countRead := by rw [← agrees.load]; exact object.countRead
      tagRead := object.tagRead.of_load_eq (agrees.load _ _).symm
      arityRead := by rw [← agrees.load]; exact object.arityRead
      fixedCountRead := by rw [← agrees.load]; exact object.fixedCountRead
      functionRead := by rw [← agrees.load]; exact object.functionRead
      argumentRead := by rw [← agrees.load]; exact object.argumentRead
      sizeWordRead := by rw [← agrees.load]; exact object.sizeWordRead
      freeable := by rw [← agrees.rangePermission]; exact object.freeable
      countWritable := by rw [← agrees.validAccess]; exact object.countWritable
      valid := preservation.validBlock object.valid }

/-- The count word of the closure object, as the count read of the reference-count rules. -/
theorem ClosureAt.countAt {memory : Memory.State} {closure : Block} {count : UInt32}
    {function : Value} {fixed : UInt64} (object : ClosureAt memory closure count function fixed) :
    DecRef.CountAt memory closure Offset.zero count.toInt32 :=
  object.countRead

/-- `lean_inc` on a count 1 gives the count 2. -/
theorem incRefN_one_one : CertiLean.Runtime.RcModel.incRefN 1 1 = 2 := by
  rw [CertiLean.Runtime.RcModel.incRefN_of_le (by
    rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]; simp)]
  simp [CertiLean.Runtime.RcModel.isSt]

set_option maxRecDepth 8000 in
/-- **The satisfiability instance of the shared application leaves.** When `block` holds `first` and
the fixed argument `a` is a scalar (an odd word), the call of `shared` on the pointer to `first`,
`a` and `b` has an execution returning `a` at `sharedRuntime`: `lean_alloc_closure` and
`lean_closure_set` make the closure object of count 1 (`ClosureAt.of_allocation`), `lean_inc` raises
its count to 2 (`CallsReturnOwned.incRef`), the first `lean_apply_1` takes the shared rule
(`CallsReturnOwned.applyOneShared`: no fixed argument to increment, `first` runs on `[a, b]`, and
`lean_dec_ref` stores the count 1), and the second takes the exclusive rule
(`CallsReturnOwned.applyOneExclusive`: `first` runs again, and the closure block is freed). The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem sharedFunction_computes {block : Block}
    (found : (clightModel sharedProgram (dispatcher sharedProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal firstFunction))
    (fixed applied : UInt64) (odd : fixed % 2 = 1) :
    Computes sharedProgram sharedRuntime sharedFunction
      [.pointer block Offset.zero, .long fixed, .long applied] (.long fixed) := by
  have includes : ClosureRuntimeLayer.Includes sharedRuntime :=
    (closureRuntimeIncludes_dispatcher sharedProgram).lift
      (ClosureApplicationRuntimeLayer.Call sharedProgram (dispatcher sharedProgram))
  have refIncludes : RefCountRuntimeLayer.Includes sharedRuntime :=
    (dataRuntimeIncludes_dispatcher sharedProgram).refCount.lift
      (ClosureApplicationRuntimeLayer.Call sharedProgram (dispatcher sharedProgram))
  refine computes_of_callsReturnOwned
    (var := declaredParameterValue? sharedFunction.parameters
      [.pointer block Offset.zero, .long fixed, .long applied])
    (by decide)
    (fun _ member => by
      simp only [sharedFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    (fun h => .inl (member_of_declaredParameterValue? h))
    fun {_ _ entryTemps bodyMemory} _ => ⟨fun memory var temps => memory = bodyMemory ∧
      var = declaredParameterValue? sharedFunction.parameters
        [.pointer block Offset.zero, .long fixed, .long applied] ∧ temps = entryTemps,
      ⟨rfl, rfl, rfl⟩, ?_⟩
  exact .sequence (.externalPreserving
    (S' := fun memory var temps =>
      closureAllocationMemory bodyMemory (.pointer block Offset.zero) 2 1 = some memory ∧
      var = declaredParameterValue? sharedFunction.parameters
        [.pointer block Offset.zero, .long fixed, .long applied] ∧
      temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
    ⟨by decide, .head _, by decide⟩
    (allocation_externalCall (result := some closureTemp) (arity := 2) (numFixed := 1)
      (S' := fun memory var temps =>
        closureAllocationMemory bodyMemory (.pointer block Offset.zero) 2 1 = some memory ∧
        var = declaredParameterValue? sharedFunction.parameters
          [.pointer block Offset.zero, .long fixed, .long applied] ∧
        temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes (by decide) (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨rfl, rfl, rfl⟩ := hS
        exact ⟨_, rfl, fun _ allocated => ⟨allocated, rfl, rfl⟩⟩))
    (.next (.sequence (CallsReturnOwned.setter (index := 0) (numFixed := 1)
      (S' := fun memory var temps =>
        ClosureAt memory bodyMemory.nextBlock 1 (.pointer block Offset.zero) fixed ∧
          var = declaredParameterValue? sharedFunction.parameters
            [.pointer block Offset.zero, .long fixed, .long applied] ∧
          temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨allocated, rfl, rfl⟩ := hS
        exact ⟨bodyMemory.nextBlock, closureHeaderWord, .long fixed, rfl, Nat.le_refl _,
          closureAllocationMemory_headerRead allocated, extractBitfield_closureHeaderWord,
          closureAllocationMemory_fixedCountRead allocated,
          closureAllocationMemory_argumentWritable allocated (by decide),
          fun _ stored => ⟨ClosureAt.of_allocation allocated stored
            (closureAllocationMemory_functionRead allocated), rfl, rfl⟩⟩)
      (.next (.sequence (CallsReturnOwned.incRef
        (S' := fun memory var temps =>
          ClosureAt memory bodyMemory.nextBlock 2 (.pointer block Offset.zero) fixed ∧
            var = declaredParameterValue? sharedFunction.parameters
              [.pointer block Offset.zero, .long fixed, .long applied] ∧
            temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
        refIncludes (.inl rfl) ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
        (fun _ _ _ hS => by
          obtain ⟨object, rfl, rfl⟩ := hS
          refine ⟨bodyMemory.nextBlock, 1, rfl, Nat.le_refl _, object.countAt,
            object.countWritable, fun later increment => ?_⟩
          obtain ⟨rc, count, stored | ⟨same, -⟩⟩ := increment
          · cases DecRef.CountAt.unique count object.countAt
            rw [show UInt32.toInt32 1 = 1 from rfl, incRefN_one_one] at stored
            exact ⟨object.storeCount stored, rfl, rfl⟩
          · cases DecRef.CountAt.unique count object.countAt
            rw [show UInt32.toInt32 1 = 1 from rfl, incRefN_one_one] at same
            exact absurd same (by decide))
        (.next (.sequence (CallsReturnOwned.applyOneShared
          (S' := fun memory var temps =>
            ClosureAt memory bodyMemory.nextBlock 1 (.pointer block Offset.zero) fixed ∧
              var = declaredParameterValue? sharedFunction.parameters
                [.pointer block Offset.zero, .long fixed, .long applied] ∧
              temps = (entryTemps.set closureTemp
                (.pointer bodyMemory.nextBlock Offset.zero)).set sharedTemp (.long fixed))
          ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
          (fun memory _ _ hS => by
            obtain ⟨object, rfl, rfl⟩ := hS
            have one : ((2 : UInt32).toInt32 - 1).toUInt32 = 1 := by decide
            obtain ⟨callMemory, store⟩ := DecRef.store_some
              (.int ((2 : UInt32).toInt32 - 1).toUInt32) object.countWritable
            obtain ⟨finalMemory, calleePreservation, calleeRun⟩ :=
              firstFunction_computes fixed applied callMemory
            obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
            have internal := Concrete.InternalSteps.ofSilent calleeSteps
            refine ⟨.long applied, .pointer block Offset.zero, bodyMemory.nextBlock, 2,
              [.long fixed], 1, firstFunction, rfl, Nat.le_refl _, by decide, object.countRead,
              by decide, object.tagRead, object.arityRead, object.fixedCountRead,
              object.functionRead, ?_,
              fun _ member => by simp at member, found, rfl, .long fixed, memory, callMemory,
              finalMemory, calleeTraces, .scalar odd .nil,
              .decrement object.countAt (by decide) store,
              (Memory.State.PreservesBlocksOutside.refl _ memory).release_of_lt
                (.inr (Nat.le_refl _)) object.countAt (by decide)
                (.decrement object.countAt (by decide) store),
              internal.toSteps, internal.traces_empty, calleePreservation.outside _, ?_, rfl, rfl⟩
            · simp only [closureArgumentLoads, object.argumentRead]
              rfl
            · rw [one] at store
              exact (object.storeCount store).preserved calleePreservation)
          (.next (.sequence (CallsReturnOwned.applyOneExclusive
            (S' := fun _ var temps =>
              var = declaredParameterValue? sharedFunction.parameters
                [.pointer block Offset.zero, .long fixed, .long applied] ∧
              temps = ((entryTemps.set closureTemp
                (.pointer bodyMemory.nextBlock Offset.zero)).set sharedTemp (.long fixed)).set
                  resultTemp (.long fixed))
            ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
            (fun memory _ _ hS => by
              obtain ⟨object, rfl, rfl⟩ := hS
              have freeing := Memory.State.mallocFree_eq_clearRange
                (size := closureAllocationBytes 1) object.sizeWordRead (by decide)
                (by decide) object.freeable
              obtain ⟨finalMemory, calleePreservation, calleeRun⟩ :=
                firstFunction_computes fixed applied _
              obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
              have internal := Concrete.InternalSteps.ofSilent calleeSteps
              refine ⟨.pointer bodyMemory.nextBlock Offset.zero, .long applied,
                .pointer block Offset.zero, [.long fixed, .long applied], 1, firstFunction,
                bodyMemory.nextBlock, rfl, rfl, Nat.le_refl _,
                ⟨by simp only [List.length_singleton]; decide, bodyMemory.nextBlock,
                  [.long fixed], rfl, object.countRead, object.tagRead,
                  object.arityRead, object.fixedCountRead, object.functionRead, ?_, rfl⟩,
                found, rfl, .long fixed, _, finalMemory, calleeTraces, freeing, internal.toSteps,
                internal.traces_empty, calleePreservation.outside _, rfl, rfl⟩
              simp only [closureArgumentLoads, object.argumentRead]
              rfl)
            (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl)))))))))))))))

/-- The block of `first` exists in the global environment of `sharedProgram`. -/
theorem exists_firstBlock : ∃ block : Block,
    (clightModel sharedProgram (dispatcher sharedProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal firstFunction) := by
  obtain ⟨block, _, found⟩ := Global.ofDefinitions_member_resolution sharedInput.publicNames
    sharedInput.definitions (by decide) firstId _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine ⟨block, ?_⟩
  have same : Global.ofProgram sharedProgram.input =
      Global.ofDefinitions sharedInput.publicNames sharedInput.definitions := rfl
  simp [clightModel, Global.Environment.findFunction, Global.Environment.findFunctionPointer,
    same, found]

/-- **`shared` computes on the pointer to `first`**: some block holds `first` (`exists_firstBlock`),
and for every scalar `a` the call of `shared` on the pointer to it, `a` and `b` has an execution
returning `a`. The statement is `∃ block, Computes ...` at that block, where `Computes` is: for
every initial memory there exists a final memory preserving its existing blocks such that, for every
continuation, some finite execution returns the stated value to `continuation.callContinuation` in
that final memory. -/
theorem sharedFunction_computes_some (fixed applied : UInt64) (odd : fixed % 2 = 1) :
    ∃ block : Block, Computes sharedProgram sharedRuntime sharedFunction
      [.pointer block Offset.zero, .long fixed, .long applied] (.long fixed) :=
  let ⟨_, found⟩ := exists_firstBlock
  ⟨_, sharedFunction_computes found fixed applied odd⟩

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms firstFunction_computes ClosureAt.of_allocation ClosureAt.storeCount
  ClosureAt.preserved ClosureAt.countAt incRefN_one_one sharedFunction_computes exists_firstBlock
  sharedFunction_computes_some

end CertiLeanTest.Header.SharedApplication

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318 CertiLean.EmitC

/-- NON-VACUITY of the premise `tagged` of `applySharedFixedAt` and `ofClosureConstruction`: the
boxed `true`, the word `lean_box(1) = 3`, is one tagged fixed argument. -/
example : ∀ value ∈ [Concrete.Value.long (UInt64.ofNat (2 * 1 + 1))],
    ∃ word : UInt64, value = .long word ∧ word % 2 = 1 :=
  tagged_cons (by decide) tagged_nil

/-- For a binary closure with one captured argument, the fixed count fits in the
header and leaves exactly one argument for the caller. -/
example : [Concrete.Value.long 3].length + 1 ≤ RuntimeHeaderClight.closureMaxArgs ∧
    ([] : List Concrete.Value).length < 1 ∧ (1 : Nat) < 2 ^ 16 ∧ (1 : Nat) < 2 := by
  decide

end CertiLean.Runtime.Header.Inline

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject

open CertiLean.Runtime

/-- NON-VACUITY of the count premises of `increment` and `release`: `lean_inc_ref` takes the
count 1 of a fresh closure to 2, which is above 1, and its release takes it back to 1. -/
example : (if RcModel.isSt (1 : UInt32).toInt32 then (1 : UInt32).toInt32 + (1 : UInt32).toInt32
      else if (1 : UInt32).toInt32.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 then
        (1 : UInt32).toInt32 - (1 : UInt32).toInt32
      else (1 : UInt32).toInt32).toUInt32 = 2 ∧
    ¬ (2 : UInt32).toInt32 ≤ 1 ∧ ((2 : UInt32).toInt32 - 1).toUInt32 = 1 := by
  decide

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject
