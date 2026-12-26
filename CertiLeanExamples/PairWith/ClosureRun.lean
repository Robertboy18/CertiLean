/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Dispatcher
import CertiLeanExamples.PairWith.Closure
import CertiLean.Runtime.Concrete.ClosureApply
import CertiLean.Simulation.Concrete.Closure.Initialization
import CertiLean.Simulation.Concrete.HeapImage

/-!
# The closure of `pairWith` in the dispatcher runtime

`pairWith x y` builds the closure `pap pair x`, emitted as
`lean_alloc_closure((void*)(pair), 2, 1); lean_closure_set(_x, 0, x);`, and passes it to `applyTo`,
whose body applies it with `lean_apply_1(f, y)`. This module runs the closure's construction in the
runtime of the closed theorems, `dispatcher checked`, and derives the two halves of
`lean_apply_1` on it:

* `closure_applyOneCall`: for a tagged natural `x`, the two helper calls run as external calls of
  every runtime that includes the closure layer (`dispatcher checked` among them), the fresh block
  represents `HeapObject.initialClosure pair 2 [x]` in every block embedding, `lean_apply_1` on it
  reaches the exclusive saturating call of `pair`'s code pointer on the target of `x` and the
  applied argument, and the free of the closure block succeeds in every memory that agrees with
  the memory after the setter on that block.
* `closure_stateRelation`: the same two helper calls from the empty source state and its entry
  world carry the generated-function state relation and the closure heap relation to the source
  state holding the closure, the final memory preserves every block of the initial memory, and the
  returned pointer represents the closure; every hypothesis of
  `ClosureRuntimeLayer.Includes.stateRelation_of_initialization` is discharged concretely.

The Clight statement steps of `pairWith` and `applyTo` around these calls are not part of this
module.
-/

namespace CertiLean.EndToEnd.PairWith

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- In every block embedding, `taggedWord payload` represents the argument `.tagged payload`. -/
private theorem taggedArgument_related {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) :
    ∀ (index : Nat) sourceValue targetValue,
      [CertiLean.Runtime.Value.tagged payload][index]? = some sourceValue →
        [Value.long (taggedWord payload)][index]? = some targetValue →
          EmbeddedValueRelation embedding sourceValue targetValue := by
  intro index sourceValue targetValue sourceLookup targetLookup
  cases index with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at sourceLookup targetLookup
      subst sourceLookup targetLookup
      exact ⟨.tagged payload fits, trivial⟩
  | succ index => simp at sourceLookup

/-- The fixed argument `.tagged payload` is an object value. -/
private theorem taggedArgument_objects (payload : Nat) :
    CertiLean.Runtime.allObjectValues [.tagged payload] := by
  intro value member
  simp only [List.mem_singleton] at member
  subst member
  trivial

/--
The closure `pap pair x` of `pairWith`, for `x = .tagged payload` below the small-natural bound and
a code map `code` that sends `pair` to a pointer, from every memory `memory`, in every runtime
`runtime` that includes the closure layer (`dispatcher checked` by
`closureRuntimeIncludes_dispatcher`): `lean_alloc_closure(code pair, 2, 1)` returns the fresh block
`memory.nextBlock` and `lean_closure_set(p, 0, taggedWord payload)` stores `x` (the memories
`closureAllocationMemory` and `closureSetMemory`, reached by external calls with the empty trace); the block then represents `HeapObject.initialClosure pair 2 [x]` in every
block embedding; `lean_apply_1(p, argument)` reaches its exclusive saturating call with the direct
calling convention (arity 2), the call of `code pair` on `[taggedWord payload, argument]` in the
memory after the setter; and in every memory `callMemory` that agrees with that memory on the
closure block, the free of the closure block that precedes the call succeeds.
-/
theorem closure_applyOneCall
    {runtime : Runtime.Interface} (includes : ClosureRuntimeLayer.Includes runtime)
    {code : Name → Value} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (memory : Memory.State) {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (argument : Value) :
    ∃ allocatedMemory finalMemory,
      closureAllocationMemory memory (code ``pair) 2 1 = some allocatedMemory ∧
        closureSetMemory memory.nextBlock 0 [.long (taggedWord payload)] allocatedMemory =
          some finalMemory ∧
      runtime.externalCall
          (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
          [code ``pair, constructorNaturalValue 2, constructorNaturalValue 1] memory
          runtime.emptyTrace (.pointer memory.nextBlock Offset.zero)
          allocatedMemory ∧
        ClosureRuntimeLayer.SetterCalls runtime memory.nextBlock 0
          [.long (taggedWord payload)] allocatedMemory finalMemory ∧
        (∀ {sourceNext : SourceAddress} {targetNext : Block}
            (embedding : BlockEmbedding sourceNext targetNext),
          ClosureBlockRelation embedding code
            (CertiLean.Runtime.HeapObject.initialClosure ``pair 2 [.tagged payload]).header
            ``pair 2 [.tagged payload] finalMemory memory.nextBlock) ∧
        ApplyExclusiveCall finalMemory (.pointer memory.nextBlock Offset.zero) [argument]
          (code ``pair) [.long (taggedWord payload), argument] 1 ∧
        ∀ callMemory, finalMemory.AgreesAt callMemory memory.nextBlock →
          ∃ freedMemory,
            ApplyOneExclusiveRelease (.pointer memory.nextBlock Offset.zero) callMemory
              freedMemory := by
  have objects := taggedArgument_objects payload
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (code ``pair) 2 1
  obtain ⟨finalMemory, set⟩ :=
    exists_closureSetMemory memory.nextBlock 0 [.long (taggedWord payload)] allocatedMemory (by
      intro position fits
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (by simpa using fits))
  have block :
      ∀ {sourceNext : SourceAddress} {targetNext : Block}
        (embedding : BlockEmbedding sourceNext targetNext),
        ClosureBlockRelation embedding code
          (CertiLean.Runtime.HeapObject.initialClosure ``pair 2 [.tagged payload]).header
          ``pair 2 [.tagged payload] finalMemory memory.nextBlock :=
    fun embedding =>
      closureBlockRelation_of_initialization codePointer allocated set rfl
        (taggedArgument_related fits embedding) objects
  let embedding := (BlockAllocation.entry memory.nextBlock).embedding
  obtain ⟨targets, call, length, targetsRelated⟩ :=
    (block embedding).exists_applyExclusiveCall (fixedArgs := [.tagged payload]) [argument] rfl
      rfl Nat.one_pos
      (by simp only [List.length_singleton]; decide)
  obtain ⟨target, rfl⟩ : ∃ target, targets = [target] := by
    match targets, length with
    | [target], _ => exact ⟨target, rfl⟩
  have target_eq : target = .long (taggedWord payload) :=
    (targetsRelated 0 _ _ rfl rfl).target_unique
      (taggedArgument_related fits embedding 0 _ _ rfl rfl)
  subst target_eq
  exact ⟨allocatedMemory, finalMemory, allocated, set,
    includes.allocation (by decide) (by decide) (by decide) allocated,
    includes.setterCalls (numFixed := 1) (by decide) (closureAllocationMemory_headerRead allocated)
      (closureAllocationMemory_fixedCountRead allocated) (by simp) set,
    block, call, fun _ agreement =>
      (block embedding).exists_applyOneExclusiveRelease nofun
        (show closureAllocationBytes 1 < 2 ^ 64 by decide) agreement⟩

/--
The closure `pap pair x` of `pairWith`, for `x = .tagged payload` below the small-natural bound and
a code map `code` that sends `pair` to a pointer, from the empty source state
`Runtime.State.empty` and every memory `memory`, in the dispatcher runtime of `checked`: the two
helper calls of `closure_applyOneCall` run as external calls, and in the extension of the entry
world `BlockAllocation.entry memory.nextBlock digits`, for every table of digits, the source state
with the closure allocated at address 0 is related to the final memory by `GeneratedFunctionStateRelation` (for the empty local
environment and every `ids` and `composites`) and by `EmbeddedClosureHeapRelation`, the final
memory preserves every block of `memory`, and the returned pointer represents the source result
`.heap 0`.
-/
theorem closure_stateRelation
    {code : Name → Value} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) {digits : DigitTable} {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
    ∃ allocatedMemory finalMemory,
      (dispatcher checked).externalCall
          (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
          [code ``pair, constructorNaturalValue 2, constructorNaturalValue 1] memory
          (dispatcher checked).emptyTrace (.pointer memory.nextBlock Offset.zero)
          allocatedMemory ∧
        ClosureRuntimeLayer.SetterCalls (dispatcher checked) memory.nextBlock 0
          [.long (taggedWord payload)] allocatedMemory finalMemory ∧
        GeneratedFunctionStateRelation ids composites
          (ClightSemantics.emptyLocalEnvironment (clightModel checked (dispatcher checked)))
          (BlockAllocation.entry memory.nextBlock digits).extend
          (CertiLean.Runtime.State.empty.allocateClosure ``pair 2 [.tagged payload]).1
          finalMemory ∧
        EmbeddedClosureHeapRelation
          (BlockAllocation.entry memory.nextBlock digits).extend.embedding code
          (CertiLean.Runtime.State.empty.allocateClosure ``pair 2 [.tagged payload]).1.heap
          finalMemory ∧
        memory.PreservesExistingBlocks finalMemory ∧
        (BlockAllocation.entry memory.nextBlock digits).extend.ValueRelation
          (CertiLean.Runtime.State.empty.allocateClosure ``pair 2 [.tagged payload]).2
          (.pointer memory.nextBlock Offset.zero) := by
  have emptyClosures :
      EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock digits).embedding code
        CertiLean.Runtime.State.empty.heap memory := by
    intro address object function arity fixedArgs lookup
    exact absurd lookup (by simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty])
  exact (closureRuntimeIncludes_dispatcher checked).stateRelation_of_initialization
    (GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) rfl rfl
      { blockValid := fun lookup => by cases lookup
        rangeFreeable := fun lookup => by cases lookup
        scalarWritable := fun lookup => by cases lookup
        arrayElementWritable := fun lookup => by cases lookup })
    emptyClosures (by decide) (by simp) codePointer (targets := [.long (taggedWord payload)]) rfl
    (taggedArgument_related fits _) (taggedArgument_objects payload)

end CertiLean.EndToEnd.PairWith
