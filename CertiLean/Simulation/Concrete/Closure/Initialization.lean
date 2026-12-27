/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.ClosureBlock
public import CertiLean.Simulation.Concrete.Data.ScalarHeap
public import CertiLean.Simulation.Concrete.Layers.Closure

/-!
# Closure initialization through the closure runtime layer

For `let x := pap f a₀ … aₙ₋₁` the 4.37 emitter writes
`x = lean_alloc_closure((void*)f, arity, n); lean_closure_set(x, 0, a₀); …;
lean_closure_set(x, n - 1, aₙ₋₁);`. This module runs that sequence of external calls in every
runtime that includes `ClosureRuntimeLayer` (in particular in `EndToEnd.Dispatcher.dispatcher`,
`closureRuntimeIncludes_dispatcher`), and relates the resulting block to the source closure that
`State.allocateClosure` adds to the heap.

* `SetterCalls`: the `lean_closure_set` calls for consecutive indices, as external calls of a
  runtime;
* `Includes.setterCalls`: the stores `closureSetMemory` are such a run of external calls;
* `closureInitialization_memory`: the memories of the allocation and the stores of the fixed
  arguments hold a fresh block related by `ClosureBlockRelation` to
  `HeapObject.initialClosure function arity fixedArgs`;
* `Includes.initialization`: these memories are the allocation call followed by the setter calls;
* `stateRelation_of_closureBlock`: such a fresh block carries the generated-function state relation
  and the closure heap relation to the source state with the new closure;
* `Includes.stateRelation_of_initialization`: the same run carries the generated-function state
  relation `GeneratedFunctionStateRelation` and the closure heap relation to the extended
  world, preserves every block of the initial memory, and relates the source result
  `.heap state.next` to the returned pointer;
* `EmbeddedConstructorScalarHeapRelation.allocateClosure`: the scalar-field relation of the
  constructors of the heap survives the closure allocation in every memory transition that
  preserves the existing blocks.

The Clight statement-level steps of the emitted call sequence (the pap let-lowering) are not part
of this module.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
Allocating the closure `HeapObject.initialClosure function arity fixedArgs` at `state.next`, with a
memory transition that preserves every existing block, keeps `EmbeddedConstructorScalarHeapRelation`
in the extended world `allocation.extend`, for a heap below the source frontier of `allocation` whose blocks
are valid: the new object is not a constructor, and every other object keeps its block.
-/
theorem EmbeddedConstructorScalarHeapRelation.allocateClosure
    {blockAllocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory finalMemory : Memory.State}
    {function : Lean.Name} {arity : Nat} {fixedArgs : List SourceValue}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation blockAllocation.embedding state.heap memory)
    (heapBelow :
      ∀ address object, state.heap address = some object → address < blockAllocation.sourceNext)
    (valid :
      ∀ address object, state.heap address = some object →
        memory.validBlock (blockAllocation.embedding address))
    (preservation : memory.PreservesExistingBlocks finalMemory) :
    EmbeddedConstructorScalarHeapRelation blockAllocation.extend.embedding
      (state.allocateClosure function arity fixedArgs).1.heap finalMemory := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  by_cases newAddress : address = state.next
  · subst newAddress
    rw [CertiLean.Runtime.State.allocateClosure_lookup] at lookup
    have object_eq := Option.some.inj lookup
    subst object_eq
    simp [CertiLean.Runtime.HeapObject.initialClosure] at payload
  · have oldLookup : state.heap address = some object :=
      (state.allocate_preserves_lookup
        (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs) address
        newAddress).symm.trans lookup
    exact
      (scalarHeap.transport heapBelow valid blockAllocation.extend_extends preservation) address object
        objectFields usizeFields scalarBytes oldLookup payload

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
`SetterCalls runtime block index values memory finalMemory`: the external calls
`lean_closure_set(block, index + i, values[i])`, for `i` from `0` to `values.length - 1` in order,
each with the empty trace and the undefined result, lead from `memory` to `finalMemory`.
-/
inductive SetterCalls (runtime : Runtime.Interface) (block : Block) :
    Nat → List Value → Memory.State → Memory.State → Prop
  | nil (index : Nat) (memory : Memory.State) : SetterCalls runtime block index [] memory memory
  | cons {index : Nat} {value : Value} {values : List Value}
      {memory stored finalMemory : Memory.State}
      (call :
        runtime.externalCall (setterExternal LP64ClightContext.context)
          [.pointer block Offset.zero, constructorNaturalValue index, value] memory
          runtime.emptyTrace .undefined stored)
      (rest : SetterCalls runtime block (index + 1) values stored finalMemory) :
      SetterCalls runtime block index (value :: values) memory finalMemory

/--
In a runtime that includes the closure layer, the stores `closureSetMemory block index values`
of a closure block with header word `closureHeaderWord` and `m_num_fixed = numFixed` are the
external calls `lean_closure_set(block, index + i, values[i])`, provided every index is below
`numFixed`.
-/
theorem Includes.setterCalls
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    {block : Block} {numFixed : Nat}
    (numFixedFit : numFixed < 2 ^ 16) :
    ∀ {index : Nat} {values : List Value} {memory finalMemory : Memory.State},
      memory.load .int32 block 4 = some (.int closureHeaderWord) →
      memory.load .int16Unsigned block 18 = some (halfwordValue numFixed) →
      index + values.length ≤ numFixed →
      closureSetMemory block index values memory = some finalMemory →
      SetterCalls runtime block index values memory finalMemory := by
  intro index values
  induction values generalizing index with
  | nil =>
      intro memory finalMemory _ _ _ set
      simp only [closureSetMemory, Option.some.injEq] at set
      rw [← set]
      exact .nil index memory
  | cons value values ih =>
      intro memory finalMemory headerRead fixedCountRead fits set
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      have below :
          ∀ offset (chunk : Clight.MemoryChunk),
            offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 →
              stored.load chunk block offset = memory.load chunk block offset := by
        intro offset chunk bound
        exact Memory.State.load_store_other_same_block store
          (Or.inr (by simp [closureArgumentOffset] at bound ⊢ <;> omega))
      have storedHeader : stored.load .int32 block 4 = some (.int closureHeaderWord) := by
        rw [below 4 .int32 (by simp [Memory.chunkSize])]
        exact headerRead
      have storedFixedCount :
          stored.load .int16Unsigned block 18 = some (halfwordValue numFixed) := by
        rw [below 18 .int16Unsigned (by simp [Memory.chunkSize])]
        exact fixedCountRead
      refine .cons
        (includes.setter (by simp at fits; omega) numFixedFit headerRead
          extractBitfield_closureHeaderWord fixedCountRead store)
        (ih storedHeader storedFixedCount (by simp at fits; omega) rest)

/--
The memories of the emitted closure initialization: after `closureAllocationMemory memory
(code function) arity n` and the stores `closureSetMemory` of the targets of the `n` fixed
arguments, where each target represents its fixed argument, the fresh block `memory.nextBlock`
represents `HeapObject.initialClosure function arity fixedArgs`, the final memory preserves every
block of `memory` and has the frontier `positiveSucc memory.nextBlock`.
-/
theorem closureInitialization_memory
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {memory allocatedMemory finalMemory : Memory.State} {functionBlock : Block}
    {functionOffset : Offset}
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue →
          EmbeddedValueRelation embedding sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs)
    (allocated :
      closureAllocationMemory memory (code function) arity fixedArgs.length = some allocatedMemory)
    (set : closureSetMemory memory.nextBlock 0 targets allocatedMemory = some finalMemory) :
    ClosureBlockRelation embedding code
        (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header
        function arity fixedArgs finalMemory memory.nextBlock ∧
      memory.PreservesExistingBlocks finalMemory ∧
      finalMemory.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
  refine ⟨closureBlockRelation_of_initialization codePointer allocated set lengths related objects,
    closureSetMemory_preservesExistingBlocks set
      (closureAllocationMemory_preservesExistingBlocks allocated)
      (by simp [Memory.State.validBlock]), ?_⟩
  rw [closureSetMemory_nextBlock set]
  exact closureAllocationMemory_nextBlock allocated

/--
In a runtime that includes the closure layer, `lean_alloc_closure(code function, arity, n)`
followed by `lean_closure_set(x, i, targets[i])` for `i < n`, where `n = fixedArgs.length` and
each target represents its fixed argument, runs as external calls, and the fresh block
`memory.nextBlock` then represents `HeapObject.initialClosure function arity fixedArgs`. The final
memory preserves every block of `memory` and has the frontier `positiveSucc memory.nextBlock`.
-/
theorem Includes.initialization
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {memory : Memory.State} {functionBlock : Block} {functionOffset : Offset}
    (arityFit : arity < 2 ^ 16)
    (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue →
          EmbeddedValueRelation embedding sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ allocatedMemory finalMemory,
      runtime.externalCall (allocationExternal LP64ClightContext.context)
          [code function, constructorNaturalValue arity,
            constructorNaturalValue fixedArgs.length]
          memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) allocatedMemory ∧
        SetterCalls runtime memory.nextBlock 0 targets allocatedMemory finalMemory ∧
        ClosureBlockRelation embedding code
          (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header
          function arity fixedArgs finalMemory memory.nextBlock ∧
        memory.PreservesExistingBlocks finalMemory ∧
        finalMemory.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (code function) arity fixedArgs.length
  obtain ⟨finalMemory, set⟩ :=
    exists_closureSetMemory memory.nextBlock 0 targets allocatedMemory (by
      intro position fits
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (lengths ▸ fits))
  exact ⟨allocatedMemory, finalMemory,
    includes.allocation (by omega) numFixedFit (by simp [UInt32.size]; omega) allocated,
    includes.setterCalls (numFixed := fixedArgs.length) (by omega)
      (closureAllocationMemory_headerRead allocated)
      (closureAllocationMemory_fixedCountRead allocated) (by omega) set,
    closureInitialization_memory codePointer lengths related objects allocated set⟩

/--
A fresh block `memory.nextBlock` of a final memory that preserves every block of `memory`, at the
frontier `positiveSucc memory.nextBlock`, that represents `HeapObject.initialClosure function arity
fixedArgs` (`ClosureBlockRelation`) carries the generated-function state relation and the closure
heap relation from `allocation`, `sourceState` and `memory` to `allocation.extend`, the source
state of `sourceState.allocateClosure function arity fixedArgs` and the final memory, and the
pointer to the block represents the source result
`(sourceState.allocateClosure function arity fixedArgs).2` in `allocation.extend`.
-/
theorem stateRelation_of_closureBlock
    {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {blockAllocation : BlockAllocation} {code : Name → Value} {sourceState : CertiLean.Runtime.State}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue}
    {memory finalMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals blockAllocation sourceState memory)
    (closures : EmbeddedClosureHeapRelation blockAllocation.embedding code sourceState.heap memory)
    (numFixedFit : fixedArgs.length < arity)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs)
    (fresh :
      ClosureBlockRelation blockAllocation.embedding code
        (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header
        function arity fixedArgs finalMemory memory.nextBlock)
    (preservation : memory.PreservesExistingBlocks finalMemory)
    (frontier : finalMemory.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock) :
    GeneratedFunctionStateRelation ids composites locals blockAllocation.extend
        (sourceState.allocateClosure function arity fixedArgs).1 finalMemory ∧
      EmbeddedClosureHeapRelation blockAllocation.extend.embedding code
        (sourceState.allocateClosure function arity fixedArgs).1.heap finalMemory ∧
      blockAllocation.extend.ValueRelation (sourceState.allocateClosure function arity fixedArgs).2
        (.pointer memory.nextBlock Offset.zero) := by
  have transition : ObjectAllocationMemory memory finalMemory :=
    { preservesExistingBlocks := preservation
      freshBlockValid := fresh.validBlock
      nextBlock := frontier }
  obtain ⟨stateRelation, resultRelation⟩ :=
    relation.allocateNonConstructorObject
      (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs)
      (CertiLean.Runtime.HeapObject.initialClosure_valid function arity fixedArgs numFixedFit
        objects)
      (by
        intro objectFields usizeFields scalarBytes payload
        cases payload)
      transition
  exact ⟨stateRelation,
    closures.allocate (fun address object lookup => relation.runtime.heapAddressBelow lookup)
      relation.runtime.sourceNext_eq.symm relation.runtime.targetNext_eq.symm preservation fresh,
    resultRelation⟩

/--
In a runtime that includes the closure layer, the run of `Includes.initialization` carries the
generated-function state relation and the closure heap relation from `allocation`, `sourceState` and
`memory` to `allocation.extend`, the source state of `sourceState.allocateClosure function arity
fixedArgs` and the final memory, the final memory preserves every block of `memory`, and the
returned pointer represents the source result
`(sourceState.allocateClosure function arity fixedArgs).2 = .heap sourceState.next` in
`allocation.extend`.
-/
theorem Includes.stateRelation_of_initialization
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {blockAllocation : BlockAllocation} {code : Name → Value} {sourceState : CertiLean.Runtime.State}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {memory : Memory.State} {functionBlock : Block} {functionOffset : Offset}
    (relation :
      GeneratedFunctionStateRelation ids composites locals blockAllocation sourceState memory)
    (closures : EmbeddedClosureHeapRelation blockAllocation.embedding code sourceState.heap memory)
    (arityFit : arity < 2 ^ 16)
    (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue →
          blockAllocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ allocatedMemory finalMemory,
      runtime.externalCall (allocationExternal LP64ClightContext.context)
          [code function, constructorNaturalValue arity,
            constructorNaturalValue fixedArgs.length]
          memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) allocatedMemory ∧
        SetterCalls runtime memory.nextBlock 0 targets allocatedMemory finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals blockAllocation.extend
          (sourceState.allocateClosure function arity fixedArgs).1 finalMemory ∧
        EmbeddedClosureHeapRelation blockAllocation.extend.embedding code
          (sourceState.allocateClosure function arity fixedArgs).1.heap finalMemory ∧
        memory.PreservesExistingBlocks finalMemory ∧
        blockAllocation.extend.ValueRelation (sourceState.allocateClosure function arity fixedArgs).2
          (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨allocatedMemory, finalMemory, allocation, setters, fresh, preservation, frontier⟩ :=
    includes.initialization arityFit numFixedFit codePointer lengths related objects
  obtain ⟨stateRelation, closuresAfter, resultRelation⟩ :=
    stateRelation_of_closureBlock relation closures numFixedFit objects fresh preservation frontier
  exact ⟨allocatedMemory, finalMemory, allocation, setters, stateRelation, closuresAfter,
    preservation, resultRelation⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer
