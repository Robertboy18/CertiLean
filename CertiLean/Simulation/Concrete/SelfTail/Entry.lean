/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.SelfTail.Closed

/-!
# The call of a self tail recursive generated function

A call of the Clight function of a self tail recursive declaration enters its frame and runs the
body from `_start`. This module composes the function entry with the located body over the closed
module (`SelfTailFunction.closedRecursive`):

* `AllocationStateRelation.ofEmptyHeap`: a source state with an empty heap is related to every memory
  in the entry world of the memory;
* `SelfTailFunction.execution_closed`: from a caller state related to the memory, arguments
  related to the argument values, which are fixed by the casts to the parameter types and have the
  parameter types, the call of the Clight function takes Clight1 steps to a state related to the
  result of the body from the frame of the bound parameters.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A source state with an empty heap is related, in the entry world of a memory, to that memory,
for every set of reserved blocks. -/
theorem AllocationStateRelation.ofEmptyHeap
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {source : CertiLean.Runtime.State}
    {memory : Memory.State} {digits : DigitTable}
    (heap_eq : source.heap = CertiLean.Runtime.Heap.empty)
    (next_eq : source.next = 0) :
    AllocationStateRelation ids reserved (BlockAllocation.entry memory.nextBlock digits) source memory where
  sourceNext_eq := next_eq
  targetNext_eq := rfl
  sourceWellFormed := {
    heapBelowNext := by
      intro address object found
      simp [heap_eq, CertiLean.Runtime.Heap.empty] at found
    validObjects := by
      intro address object found
      simp [heap_eq, CertiLean.Runtime.Heap.empty] at found }
  avoidsReserved := fun _ below => absurd below (Nat.not_lt_zero _)
  constructors := by
    intro address object objectFields usizeFields scalarBytes found
    simp [heap_eq, CertiLean.Runtime.Heap.empty] at found

namespace SelfTailFunction

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
**The call of a self tail recursive generated function refines its body over the closed module.**

Let the caller's state `state` be related to the memory `memory` in `allocation`, the source arguments
related to the argument values, which the casts to the parameter types of the Clight function
fix, and the arguments of the parameter types. When `bindParams` binds the parameters to the
arguments in the frame `Source.Model.enter state`, giving `entryState`, and the body runs from
`entryState` to `sourceResult` under the closed calls of `[f.callee.declaration]`, the call of
the Clight function on the argument values takes Clight1 steps to a state related to
`sourceResult`, whose self tail calls jump back to `_start`.
-/
theorem execution_closed (f : SelfTailFunction program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (f.callee.lowered.function.parameters.map Prod.snd) argumentValues)
    (typed : ParametersTyped f.callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model f.closedPrimitives)
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState)
    {sourceResult : ExecResult (CertiLean.Runtime.model f.closedPrimitives)}
    (execution :
      Exec (CertiLean.Runtime.model f.closedPrimitives) JoinEnv.empty entryState
        f.callee.code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal f.callee.lowered.function) argumentValues continuation memory)
          traces targetState ∧
        ResultRelation program runtime f.closedPrimitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState := by
  have length_eq :
      f.callee.lowered.function.parameters.length = argumentValues.length := by
    simpa using casted.length_eq
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime f.callee.lowered.function argumentValues memory
      f.callee.namesNodup f.callee.parametersByValue length_eq
  obtain ⟨preservation, fresh⟩ := functionEntry1_frame entry
  obtain ⟨entryHeap, entryNext⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  obtain ⟨entryAllocation, entryExtension, -, later⟩ :=
    (relation.reserveFrontier.ofSameHeap entryHeap entryNext).preserveTarget preservation
  have stateRelation :
      GeneratedFunctionStateRelation projectionIds program.composites entryLocals
        entryAllocation entryState entryMemory :=
    { runtime :=
        { later with
          avoidsReserved := fun address below owned =>
            later.avoidsReserved address below (fresh owned) }
      callerLocals := Memory.functionEntry_localAllocationInvariant program runtime entry }
  have parametersCasted :
      ArgumentsCasted program runtime memory (f.callee.origins.clightParameters.map Prod.snd)
        argumentValues := by
    rw [← f.callee.parameters_eq]
    exact casted
  obtain ⟨reads⟩ :=
    ScopedCapturedReadBoundary.nonempty_of_bindParams (targetTemps := entryTemps)
      (memory := entryMemory) f.callee.parametersNodup f.callee.origins bound
      ((related.nonvoid (bindParams_length_eq_of_some bound) f.callee.parameters_length
        casted).transport entryExtension)
      parametersCasted
      (by
        rw [← f.callee.parameters_eq]
        exact f.callee.parametersByValue)
      (fun member readback =>
        entry.parameterDereference (Laws.assignmentSeparation program runtime)
          (Laws.functionEntryLocalBlocksInjective program runtime entry)
          (by rw [f.callee.parameters_eq]; exact member) readback)
  obtain ⟨root⟩ :=
    f.rootAt projectionIds continuation stateRelation reads
      { loweringIdentifiers := f.callee.loweringIdentifiers
        localNamesInjective := f.callee.localNamesInjective
        localBlocksInjective := Laws.functionEntryLocalBlocksInjective program runtime entry
        functionAllocation :=
          ⟨allocator program runtime, argumentValues, memory, entryTemps, entryMemory, entry⟩ }
  have sourceTyped : SourceStateTyped f.callee.directContext entryState :=
    SourceStateTyped.of_bindParams f.callee.parameterTypes typed
      (SourceStateTyped.enter _ state) bound
  obtain ⟨certificate⟩ :=
    root.body_of_located f.callee.joinPoints fun located =>
      f.closedRecursive located sourceTyped (BlockAllocation.Extends.refl _) execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution f.callee.outerEmpty entry
  exact ⟨entryLocals, _, traces, _, steps, certificate.resultRelated⟩

end SelfTailFunction

end CertiLean.CompCert.V318.Concrete.Runtime
