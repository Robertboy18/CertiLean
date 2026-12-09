/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.ExternalCallTotal
import LeanCodegen.Runtime.Header.Inline.CallSiteOwned
import LeanCodegen.Runtime.Concrete.ClosureBlock
import LeanCodegen.Simulation.Concrete.UnsignedToNat

/-!
# NON-VACUITY of the owned-block call contract

* `runFunction_computes`: the body
  `t = lean_alloc_closure(c, 2, 1); lean_closure_set(t, 0, a); r = lean_apply_1(t, b); return r`
  `Computes` `a` from every memory at
  `ClosureApplicationRuntimeLayer.extend ownedProgram (dispatcher ownedProgram)`, when `c` points
  to `first(x, y) { return x; }`: `computes_of_callsReturnOwned` with `allocation_externalCall`,
  `CallsReturnOwned.setter` (a store into the fresh closure block, valid in the calling memory)
  and `CallsReturnOwned.applyOneExclusive` (the free of that block): the closure block is valid
  in the calling memories of the setter and of the application, which `CallsReturnFrom` asks
  to preserve.
* `exists_firstBlock`, `runFunction_computes_some`: the block of `first` exists, so the premise
  of `runFunction_computes` holds.

Here `Computes` is: for every initial memory there exists a final memory preserving its existing
blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.OwnedApplication

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Runtime.Header.Inline

/-- The parameters and temporaries of `run`: the function pointer `c`, the fixed argument `a`,
the applied argument `b`, the closure `t` and the result `r`. -/
abbrev closureId : Clight.Ident := .one
@[inherit_doc closureId] abbrev fixedId : Clight.Ident := .bit0 .one
@[inherit_doc closureId] abbrev appliedId : Clight.Ident := .bit1 .one
@[inherit_doc closureId] abbrev closureTemp : Clight.Ident := .bit0 (.bit0 .one)
@[inherit_doc closureId] abbrev resultTemp : Clight.Ident := .bit1 (.bit0 .one)
/-- The parameters of `first`. -/
abbrev firstX : Clight.Ident := .bit0 (.bit1 .one)
@[inherit_doc firstX] abbrev firstY : Clight.Ident := .bit1 (.bit1 .one)
/-- The global definitions: `lean_alloc_closure`, `lean_closure_set`, `lean_apply_1`, `first`
and `run`. -/
abbrev allocId : Clight.Ident := .bit0 (.bit0 (.bit0 .one))
@[inherit_doc allocId] abbrev setId : Clight.Ident := .bit1 (.bit0 (.bit0 .one))
@[inherit_doc allocId] abbrev applyId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))
@[inherit_doc allocId] abbrev firstId : Clight.Ident := .bit1 (.bit1 (.bit0 .one))
@[inherit_doc allocId] abbrev runId : Clight.Ident := .bit0 (.bit0 (.bit1 .one))

/-- `lean_object *first(lean_object *x, lean_object *y) { return x; }`: a function of the callee
type of `lean_apply_1` at arity 2 (`ClosureApplicationRuntimeLayer.calleeFunctionType 2`). -/
def firstFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(firstX, ExternalCallTotal.objectType), (firstY, ExternalCallTotal.objectType)]
  variables := []
  temporaries := []
  body := .return (some (.variable firstX ExternalCallTotal.objectType))

/-- `lean_object *run(lean_object *c, lean_object *a, lean_object *b) { t = lean_alloc_closure(c,
2, 1); lean_closure_set(t, 0, a); r = lean_apply_1(t, b); return r; }`: the closure of `c` of
arity 2 with the fixed argument `a`, applied to `b`. -/
def runFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(closureId, ExternalCallTotal.objectType), (fixedId, ExternalCallTotal.objectType),
    (appliedId, ExternalCallTotal.objectType)]
  variables := []
  temporaries := [(closureTemp, ExternalCallTotal.objectType),
    (resultTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some closureTemp)
      (.variable allocId (.function PartialApplicationHeaderClight.allocationParameters
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.variable closureId ExternalCallTotal.objectType,
        .constInt 2 RuntimeHeaderClight.uint32Type, .constInt 1 RuntimeHeaderClight.uint32Type])
    (.sequence
      (.call none
        (.variable setId (.function (RuntimeHeaderClight.objectSetParameters
          LP64ClightContext.context) .void Clight.defaultCallingConvention))
        [.tempVariable closureTemp ExternalCallTotal.objectType,
          .constInt 0 RuntimeHeaderClight.uint32Type,
          .variable fixedId ExternalCallTotal.objectType])
      (.sequence
        (.call (some resultTemp)
          (.variable applyId (.function (List.replicate 2 ExternalCallTotal.objectType)
            ExternalCallTotal.objectType Clight.defaultCallingConvention))
          [.tempVariable closureTemp ExternalCallTotal.objectType,
            .variable appliedId ExternalCallTotal.objectType])
        (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType)))))

/-- The program of `run`, `first` and the header declarations of `lean_alloc_closure`,
`lean_closure_set` and `lean_apply_1`. -/
def ownedInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(allocId, .function (.external
        (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
        PartialApplicationHeaderClight.allocationParameters ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (setId, .function (.external
        (ClosureRuntimeLayer.setterExternal LP64ClightContext.context)
        (RuntimeHeaderClight.objectSetParameters LP64ClightContext.context) .void
        Clight.defaultCallingConvention)),
      (applyId, .function (.external
        (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
        (List.replicate 2 ExternalCallTotal.objectType) ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (firstId, .function (.internal firstFunction)),
      (runId, .function (.internal runFunction))]
  publicNames := []
  main := runId

/-- The checked program of `ownedInput`. -/
def ownedProgram : CheckedProgram where
  input := ownedInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of the test: the dispatcher with the rules of `lean_apply_1`. -/
abbrev ownedRuntime : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend ownedProgram (dispatcher ownedProgram)

set_option maxRecDepth 8000 in
/-- `first` has an execution returning its first argument at the silent dispatcher. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem firstFunction_computes (fixed applied : UInt64) :
    Computes ownedProgram (dispatcher ownedProgram).silent firstFunction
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

set_option maxRecDepth 8000 in
/-- **The satisfiability instance of the owned-block call contract.** When `block` holds `first`,
the call of `run` on the pointer to `first`, `a` and `b` has an execution returning `a` at
`ownedRuntime`: after the entry into `bodyMemory`, the frame owns the blocks from the frontier of
`bodyMemory` on; `lean_alloc_closure` returns the fresh block `bodyMemory.nextBlock`
(`allocation_externalCall`, `CallsReturnOwned.externalPreserving`), `lean_closure_set` stores `a`
into it (`CallsReturnOwned.setter`, the block is owned), and `lean_apply_1` calls `first` on
`[a, b]`, which returns `a` silently and preserves every block, then frees the closure block
(`CallsReturnOwned.applyOneExclusive`). The statement is `Computes`: for every initial memory there
exists a final memory preserving its existing blocks such that, for every continuation, some finite
execution returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem runFunction_computes {block : Block}
    (found : (clightModel ownedProgram (dispatcher ownedProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal firstFunction))
    (fixed applied : UInt64) :
    Computes ownedProgram ownedRuntime runFunction
      [.pointer block Offset.zero, .long fixed, .long applied] (.long fixed) := by
  have includes : ClosureRuntimeLayer.Includes ownedRuntime :=
    (closureRuntimeIncludes_dispatcher ownedProgram).lift
      (ClosureApplicationRuntimeLayer.Call ownedProgram (dispatcher ownedProgram))
  refine computes_of_callsReturnOwned
    (var := declaredParameterValue? runFunction.parameters
      [.pointer block Offset.zero, .long fixed, .long applied])
    (by decide)
    (fun _ member => by
      simp only [runFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    (fun h => .inl (member_of_declaredParameterValue? h))
    fun {_ _ entryTemps bodyMemory} _ => ⟨fun memory var temps => memory = bodyMemory ∧
      var = declaredParameterValue? runFunction.parameters
        [.pointer block Offset.zero, .long fixed, .long applied] ∧ temps = entryTemps,
      ⟨rfl, rfl, rfl⟩, ?_⟩
  exact .sequence (.externalPreserving
    (S' := fun memory var temps =>
      closureAllocationMemory bodyMemory (.pointer block Offset.zero) 2 1 = some memory ∧
      var = declaredParameterValue? runFunction.parameters
        [.pointer block Offset.zero, .long fixed, .long applied] ∧
      temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
    ⟨by decide, .head _, by decide⟩
    (allocation_externalCall (result := some closureTemp) (arity := 2) (numFixed := 1)
      (S' := fun memory var temps =>
        closureAllocationMemory bodyMemory (.pointer block Offset.zero) 2 1 = some memory ∧
        var = declaredParameterValue? runFunction.parameters
          [.pointer block Offset.zero, .long fixed, .long applied] ∧
        temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes (by decide) (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨rfl, rfl, rfl⟩ := hS
        exact ⟨_, rfl, fun _ allocated => ⟨allocated, rfl, rfl⟩⟩))
    (.next (.sequence (CallsReturnOwned.setter (index := 0) (numFixed := 1)
      (S' := fun memory var temps =>
        ∃ allocatedMemory,
          closureAllocationMemory bodyMemory (.pointer block Offset.zero) 2 1 =
            some allocatedMemory ∧
          allocatedMemory.store .int64 bodyMemory.nextBlock (closureArgumentOffset 0)
            (.long fixed) = some memory ∧
          var = declaredParameterValue? runFunction.parameters
            [.pointer block Offset.zero, .long fixed, .long applied] ∧
          temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨allocated, rfl, rfl⟩ := hS
        exact ⟨bodyMemory.nextBlock, closureHeaderWord, .long fixed, rfl, Nat.le_refl _,
          closureAllocationMemory_headerRead allocated, extractBitfield_closureHeaderWord,
          closureAllocationMemory_fixedCountRead allocated,
          closureAllocationMemory_argumentWritable allocated (by decide),
          fun _ stored => ⟨_, allocated, stored, rfl, rfl⟩⟩)
      (.next (.sequence (CallsReturnOwned.applyOneExclusive
        (S' := fun _ var temps =>
          var = declaredParameterValue? runFunction.parameters
            [.pointer block Offset.zero, .long fixed, .long applied] ∧
          temps = (entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero)).set
            resultTemp (.long fixed))
        ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
        (fun memory _ _ hS => by
          obtain ⟨allocatedMemory, allocated, stored, rfl, rfl⟩ := hS
          have valid : memory.validBlock bodyMemory.nextBlock := by
            unfold Memory.State.validBlock
            rw [Memory.State.nextBlock_store stored]
            exact closureAllocationMemory_validBlock allocated
          obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
            firstFunction_computes fixed applied memory
          obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
          have internal := Concrete.InternalSteps.ofSilent calleeSteps
          have agrees := calleePreservation.agrees bodyMemory.nextBlock valid
          refine ⟨.pointer bodyMemory.nextBlock Offset.zero, .long applied,
            .pointer block Offset.zero, [.long fixed, .long applied], 1, firstFunction,
            bodyMemory.nextBlock, rfl, rfl, Nat.le_refl _,
            ⟨by simp only [List.length_singleton]; decide, bodyMemory.nextBlock, [.long fixed], rfl,
              ?_, ?_, ?_, ?_, ?_, rfl⟩,
            found, rfl, .long fixed, returnMemory, _, calleeTraces, internal.toSteps,
            internal.traces_empty, calleePreservation.outside _,
            Memory.State.mallocFree_eq_clearRange (size := closureAllocationBytes 1) ?_
              (by decide) (by decide) ?_, rfl, rfl⟩
          · rw [Memory.State.load_store_other_same_block stored
              (by simp [Memory.chunkSize, closureArgumentOffset])]
            exact closureAllocationMemory_referenceCountRead allocated
          · rw [Memory.State.load_store_other_same_block stored
              (by simp [Memory.chunkSize, closureArgumentOffset])]
            exact closureAllocationMemory_arityRead allocated
          · rw [Memory.State.load_store_other_same_block stored
              (by simp [Memory.chunkSize, closureArgumentOffset])]
            exact closureAllocationMemory_fixedCountRead allocated
          · rw [Memory.State.load_store_other_same_block stored
              (by simp [Memory.chunkSize, closureArgumentOffset])]
            exact closureAllocationMemory_functionRead allocated
          · simp only [closureArgumentLoads, Memory.State.load_store_same stored,
              Memory.decode_encode_of_canonical (type := .pointer .void Clight.noAttr)
                (chunk := .int64) (value := .long fixed) (by rfl) trivial]
            rfl
          · rw [← agrees.load .int64 (-8), Memory.State.load_store_other_same_block stored
              (by simp [Memory.chunkSize, closureArgumentOffset])]
            exact closureAllocationMemory_sizeWordRead allocated
          · rw [← agrees.rangePermission .current (-8) _ .freeable,
              Memory.State.rangePermission_store stored]
            exact closureAllocationMemory_freeable allocated)
        (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl)))))))))

/-- The block of `first` exists in the global environment of `ownedProgram`. -/
theorem exists_firstBlock : ∃ block : Block,
    (clightModel ownedProgram (dispatcher ownedProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal firstFunction) := by
  obtain ⟨block, _, found⟩ := Global.ofDefinitions_member_resolution ownedInput.publicNames
    ownedInput.definitions (by decide) firstId _
    (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨block, ?_⟩
  have same : Global.ofProgram ownedProgram.input =
      Global.ofDefinitions ownedInput.publicNames ownedInput.definitions := rfl
  simp [clightModel, Global.Environment.findFunction, Global.Environment.findFunctionPointer,
    same, found]

/-- **`run` computes on the pointer to `first`**: some block holds `first` (`exists_firstBlock`),
and the call of `run` on the pointer to it, `a` and `b` has an execution returning `a`. The
statement is `∃ block, Computes ...` at that block, where `Computes` is: for every initial memory
there exists a final memory preserving its existing blocks such that, for every continuation, some
finite execution returns the stated value to `continuation.callContinuation` in that final memory.
-/
theorem runFunction_computes_some (fixed applied : UInt64) :
    ∃ block : Block, Computes ownedProgram ownedRuntime runFunction
      [.pointer block Offset.zero, .long fixed, .long applied] (.long fixed) :=
  let ⟨_, found⟩ := exists_firstBlock
  ⟨_, runFunction_computes found fixed applied⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms firstFunction_computes runFunction_computes exists_firstBlock
  runFunction_computes_some

end LeanCodegenTest.Header.OwnedApplication
