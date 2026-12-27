/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Ctor.PendingScalar

import all CertiLean.Simulation.Block.Locals

/-!
# Concrete constructor allocation

`lean_alloc_ctor` and the assignment of its result to the generated destination, in
an evolving world.
-/

@[expose] public section

/-!
## Executing constructor allocation in an evolving world

This module joins the exact generated `lean_alloc_ctor` argument evaluation
with the concrete runtime transition and the paired source/target world
extension. The result retains both views:

* `ConstructorAllocationExecution.CallExecution` executes the literal
  generated Clight call; and
* `PendingConstructorRelationCore` records the fresh source object and
  target block in `baseAllocation.extend`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/--
Generated allocator execution and its world-indexed semantic result.
-/
structure ConstructorAllocationExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState : Runtime.State)
    (initialMemory : Memory.State)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue) : Type where
  callMemory : Memory.State
  transition :
    ConstructorAllocationMemory initialMemory callMemory
      info.cidx info.size info.usize info.ssize
  call :
    ConstructorAllocationExecution.CallExecution header info targetLocals
      targetTemps initialMemory
  callMemory_eq :
    call.callMemory = callMemory
  resultValue_eq :
    call.resultValue =
      .pointer initialMemory.nextBlock Offset.zero
  pending :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation baseAllocation.extend baseState
      (baseState.allocateConstructor info sourceArguments).1
      (baseState.allocateConstructor info sourceArguments).2
      info sourceArguments
      (.pointer initialMemory.nextBlock Offset.zero) 0 callMemory

namespace ConstructorAllocationExecution

/--
Execute the exact generated allocator call and establish the empty pending
constructor prefix in the paired successor world.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {header :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState : Runtime.State}
    {initialMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals baseAllocation baseState initialMemory)
    (readiness : CtorReady RuntimeLimits.lean64 info)
    (arity : sourceArguments.length = info.size)
    (objectArguments : Runtime.allObjectValues sourceArguments)
    (argumentsAllocated :
      ∀ (index : Nat) (sourceValue : SourceValue),
        sourceArguments[index]? = some sourceValue →
          ValueAllocatedBelow baseAllocation.sourceNext sourceValue)
    (target :
      ConstructorAllocationExecution.ResolvedTarget
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        targetLocals targetTemps initialMemory LP64ClightContext.context
        header)
    (arguments :
      ConstructorAllocationExecution.ArgumentExecution
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        LP64ClightContext.context targetLocals targetTemps initialMemory
        info) :
    Nonempty
      (ConstructorAllocationExecution base program projectionIds header
        targetLocals targetTemps baseAllocation baseState initialMemory info
        sourceArguments) := by
  let runtime :=
    ConstructorRuntimeLayer.extend base program projectionIds
  have tagFit : info.cidx < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (readiness.1 : info.cidx ≤ 243)
      (Nat.lt_of_lt_of_le (by decide : 243 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by decide)))
  have sizeFit : info.size < 2 ^ 63 :=
    Nat.lt_of_lt_of_le (readiness.2.1 : info.size < 256)
      (Nat.le_trans (by decide : 256 ≤ 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by decide)))
  have scalarTotalFit :
      constructorScalarBytes info.usize info.ssize <
        RuntimeLimits.lean64.maxCtorScalarBytes :=
    readiness.2.2
  have scalarBytesBound : 8 * info.usize + info.ssize < 1024 :=
    readiness.2.2
  have scalarBytesSmall : 1024 ≤ 2 ^ 63 :=
    Nat.le_trans (by decide : 1024 ≤ 2 ^ 10)
      (Nat.pow_le_pow_right (by decide) (by decide))
  have usizeFit : info.usize < 2 ^ 63 :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left info.usize (by decide : 0 < 8))
          (Nat.le_add_right _ _))
        scalarBytesBound)
      scalarBytesSmall
  have scalarFit : info.ssize < 2 ^ 63 :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) scalarBytesBound)
      scalarBytesSmall
  have tagValue_eq :
      arguments.tagValue = constructorNaturalValue info.cidx := by
    have related :=
      ConstructorAllocationExecution.ArgumentExecution.tagRelated
        program runtime arguments
    unfold ConstructorNaturalRelation at related
    rw [emittedConstructorNaturalValue_of_lt tagFit] at related
    exact related
  have sizeValue_eq :
      arguments.sizeValue = constructorNaturalValue info.size := by
    have related :=
      ConstructorAllocationExecution.ArgumentExecution.sizeRelated
        program runtime arguments
    unfold ConstructorNaturalRelation at related
    rw [emittedConstructorNaturalValue_of_lt sizeFit] at related
    exact related
  have scalarSizeValue_eq :
      arguments.scalarSize.convertedValue =
        constructorScalarSizeValue info.usize info.ssize := by
    have related :=
      ConstructorAllocationExecution.ScalarSizeArgumentExecution.related
        program runtime arguments.scalarSize
    unfold ConstructorScalarSizeRelation at related
    rw [
      emittedConstructorScalarSizeValue_eq_constructorScalarSizeValue
        usizeFit scalarFit] at related
    exact related
  obtain ⟨callMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition initialMemory
      info.cidx info.size info.usize info.ssize
  have externalCall :
      runtime.externalCall
        (ConstructorAllocation.external LP64ClightContext.context)
        [constructorNaturalValue info.cidx,
          constructorNaturalValue info.size,
          constructorScalarSizeValue info.usize info.ssize]
        initialMemory base.emptyTrace
        (.pointer initialMemory.nextBlock Offset.zero) callMemory :=
    ConstructorRuntimeLayer.call_external
      (.allocation readiness.1 readiness.2.1 scalarTotalFit rfl rfl rfl rfl
        transition)
  refine ⟨{
    callMemory
    transition
    call := {
      target
      arguments
      trace := base.emptyTrace
      resultValue := .pointer initialMemory.nextBlock Offset.zero
      callMemory
      externalCall := ?_
    }
    callMemory_eq := rfl
    resultValue_eq := rfl
    pending :=
      PendingConstructorRelationCore.ofAllocation state readiness arity
        objectArguments argumentsAllocated transition
  }⟩
  simpa [clightModel, runtime, tagValue_eq, sizeValue_eq,
    scalarSizeValue_eq] using externalCall

end ConstructorAllocationExecution

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Executing the generated constructor destination assignment

The generated reference-constructor prefix first calls `lean_alloc_ctor`, then
copies the returned object pointer from its fresh temporary into the automatic
local for the enclosing LCNF let. This module composes those two exact Clight
steps with the matching source-local write.

The result also retains a concrete read of the assigned destination after the
fresh temporary has been added to the lowering state. That read is the object
argument used by every following `lean_ctor_set` call.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

/--
Rebase one generated local across allocation of the constructor-result
temporary. Fresh temporaries do not change generated local lookup.
-/
def rebaseGeneratedLocalAfterFreshTemporary
    {loweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {temporaryType : Clight.CType}
    (generatedLocal :
      GeneratedLocalBindingCertificate LP64ClightContext.context
        loweringState surfaceType name)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState temporaryType) :
    GeneratedLocalBindingCertificate LP64ClightContext.context
      fresh.finalState surfaceType name :=
  GeneratedLocalBindingCertificate.ofResolution
    generatedLocal.binding
    generatedLocal.typeTranslation
    generatedLocal.kind
    (by
      simpa [ToClight.FreshTemporaryCertificate.finalState] using
        generatedLocal.resolves)

/--
Rebasing a generated local across a fresh temporary (`rebaseGeneratedLocalAfterFreshTemporary`)
keeps its binding.
-/
@[simp]
theorem rebaseGeneratedLocalAfterFreshTemporary_binding
    {loweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {temporaryType : Clight.CType}
    (generatedLocal :
      GeneratedLocalBindingCertificate LP64ClightContext.context
        loweringState surfaceType name)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState temporaryType) :
    (rebaseGeneratedLocalAfterFreshTemporary generatedLocal fresh).binding =
      generatedLocal.binding :=
  by rfl

/--
The exact allocation call, destination assignment, source-local write, and
post-assignment destination read for one reference constructor.
-/
structure ConstructorLocalBindingExecution
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds)
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds)))
    (baseAllocation : BlockAllocation)
    (baseState : Runtime.State)
    (initialMemory : Memory.State)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (loweringState : ToClight.State)
    (surfaceType : Surface.CType)
    (name : String)
    (generatedLocal :
      GeneratedLocalBindingCertificate LP64ClightContext.context
        loweringState surfaceType name)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context))
    (fvarId : Lean.FVarId) : Type where
  finalMemory : Memory.State
  assignment :
    ConstructorAllocationExecution.CallAssignmentExecution header
      generatedLocal info fresh targetLocals targetTemps initialMemory
      finalMemory
  callPreservation :
    initialMemory.PreservesExistingBlocks assignment.callMemory
  pending :
    PendingConstructorRelationCore projectionIds program.composites
      targetLocals baseAllocation baseAllocation.extend baseState
      ((baseState.allocateConstructor info sourceArguments).1.write fvarId
        (baseState.allocateConstructor info sourceArguments).2)
      (baseState.allocateConstructor info sourceArguments).2
      info sourceArguments
      (.pointer initialMemory.nextBlock Offset.zero) 0 finalMemory
  read :
    GeneratedLocalRead (clightContext := LP64ClightContext.context)
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds))
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier assignment.resultValue)
      finalMemory
  readSurfaceType_eq :
    read.surfaceType = surfaceType
  readName_eq :
    read.name = name
  readBinding_eq :
    read.generatedLocal.binding = generatedLocal.binding
  readValue_eq :
    read.targetValue =
      .pointer initialMemory.nextBlock Offset.zero
  /-- Readback of the initialized part of the fresh constructor's scalar area. -/
  initializedReads :
    ScalarReads (.initial info.ssize) sourceArguments (List.replicate info.usize 0)
      (List.replicate info.ssize 0) finalMemory baseAllocation.targetNext
  /-- For a constructor with no `size_t` field and fewer than eight scalar
  bytes, allocation and the destination assignment take the scalar heap
  relation before allocation to that of the allocated source heap. -/
  scalarHeap :
    info.usize = 0 → info.ssize < 8 →
      EmbeddedConstructorScalarHeapRelation baseAllocation.embedding baseState.heap
          initialMemory →
        EmbeddedConstructorScalarHeapRelation baseAllocation.extend.embedding
          (baseState.allocateConstructor info sourceArguments).1.heap
          finalMemory

namespace ConstructorLocalBindingExecution

/--
Execute the generated destination assignment and prepare its exact local read.
-/
theorem execute
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    {initializationIds : InitializationHeaderClight.Identifiers}
    {header :
      ConstructorAllocation.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader initializationIds}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {baseAllocation : BlockAllocation}
    {baseState : Runtime.State}
    {initialMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {loweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate LP64ClightContext.context
        loweringState surfaceType name}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    (allocation :
      ConstructorAllocationExecution base program projectionIds header
        targetLocals targetTemps baseAllocation baseState initialMemory info
        sourceArguments)
    (destinationType :
      generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
    (destinationBlock : Block)
    (destinationLookup :
      targetLocals generatedLocal.binding.identifier =
        some (destinationBlock, generatedLocal.binding.type))
    (fvarId : Lean.FVarId) :
    Nonempty
      (ConstructorLocalBindingExecution base program projectionIds header
        targetLocals targetTemps baseAllocation baseState initialMemory info
        sourceArguments loweringState surfaceType name generatedLocal fresh
        fvarId) := by
  have pendingAtCall :
      PendingConstructorRelationCore projectionIds program.composites
        targetLocals baseAllocation baseAllocation.extend baseState
        (baseState.allocateConstructor info sourceArguments).1
        (baseState.allocateConstructor info sourceArguments).2
        info sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero) 0
        allocation.call.callMemory := by
    rw [allocation.callMemory_eq]
    exact allocation.pending
  have destinationByValue :
      ClightSemantics.ByValueType generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer _ _
  have castResult :
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).cast
          allocation.call.resultValue
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context)
          generatedLocal.binding.type allocation.call.callMemory =
        some (.pointer initialMemory.nextBlock Offset.zero) := by
    rw [allocation.resultValue_eq, destinationType]
    rfl
  obtain ⟨finalMemory, assignResult⟩ :=
    pendingAtCall.callerLocals.toStoresAvailable.scalar
      (value := .pointer initialMemory.nextBlock Offset.zero)
      destinationByValue destinationLookup
  let assignment :=
    allocation.call.withAssignment (fresh := fresh) destinationBlock
      (.pointer initialMemory.nextBlock Offset.zero)
      destinationLookup castResult assignResult
  have finalPending :
      PendingConstructorRelationCore projectionIds program.composites
        targetLocals baseAllocation baseAllocation.extend baseState
        ((baseState.allocateConstructor info sourceArguments).1.write fvarId
          (baseState.allocateConstructor info sourceArguments).2)
        (baseState.allocateConstructor info sourceArguments).2
        info sourceArguments
        (.pointer initialMemory.nextBlock Offset.zero) 0 finalMemory :=
    pendingAtCall.writeAssignLocal destinationLookup fvarId assignResult
  let rebasedLocal :=
    rebaseGeneratedLocalAfterFreshTemporary generatedLocal fresh
  have pointerCasted :
      ClightSemantics.CastedValue
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        rebasedLocal.binding.type
        (.pointer initialMemory.nextBlock Offset.zero) := by
    intro memory
    rw [rebaseGeneratedLocalAfterFreshTemporary_binding, destinationType]
    rfl
  have readback :
      ClightSemantics.AssignmentReadback
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        rebasedLocal.binding.type
        (.pointer initialMemory.nextBlock Offset.zero) :=
    (byValueAssignment program
      (ConstructorRuntimeLayer.extend base program projectionIds)).byValueReadback
      (by simpa [rebasedLocal] using destinationByValue)
      pointerCasted
  have destinationDereference :=
    readback assignResult
  have rebasedLookup :
      targetLocals rebasedLocal.binding.identifier =
        some (destinationBlock, rebasedLocal.binding.type) := by
    change
      targetLocals generatedLocal.binding.identifier =
        some (destinationBlock, generatedLocal.binding.type)
    exact destinationLookup
  have rebasedDereference :
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).dereference
          rebasedLocal.binding.type finalMemory destinationBlock
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)).zeroOffset
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)).fullBitfield
          (.pointer initialMemory.nextBlock Offset.zero) := by
    change
      (clightModel program
        (ConstructorRuntimeLayer.extend base program projectionIds)).dereference
          generatedLocal.binding.type finalMemory destinationBlock
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)).zeroOffset
          (clightModel program
            (ConstructorRuntimeLayer.extend base program projectionIds)).fullBitfield
          (.pointer initialMemory.nextBlock Offset.zero)
    exact destinationDereference
  have decay :
      ToClight.decayArray (ToClight.localExpr rebasedLocal.binding) =
        ToClight.localExpr rebasedLocal.binding := by
    change
      ToClight.decayArray (ToClight.localExpr generatedLocal.binding) =
        ToClight.localExpr generatedLocal.binding
    simp [ToClight.decayArray, ToClight.localExpr, generatedLocal.kind,
      destinationType, RuntimeHeaderClight.objectPointerType,
      InitializationHeaderClight.objectPointerType, ToClight.pointerType,
      Clight.Expr.typeOf]
  let read :
      GeneratedLocalRead
        (clightContext := LP64ClightContext.context)
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))
        fresh.finalState targetLocals
        (targetTemps.set fresh.identifier assignment.resultValue)
        finalMemory := {
    surfaceType := surfaceType
    name := name
    generatedLocal := rebasedLocal
    readBlock := destinationBlock
    targetValue := .pointer initialMemory.nextBlock Offset.zero
    localLookup := rebasedLookup
    evaluation := by
      rw [decay]
      simpa [ToClight.localExpr, rebasedLocal.kind] using
        ClightSemantics.EvalExpr.lvalue
          (ClightSemantics.EvalLValue.local rebasedLookup)
          rebasedDereference
  }
  exact ⟨{
    finalMemory
    assignment
    callPreservation := by
      change
        initialMemory.PreservesExistingBlocks allocation.call.callMemory
      rw [allocation.callMemory_eq]
      exact allocation.transition.preservesExistingBlocks
    pending := finalPending
    read
    readSurfaceType_eq := by rfl
    readName_eq := by rfl
    readBinding_eq := by
      simp [read, rebasedLocal]
    readValue_eq := by rfl
    initializedReads := by
      have neq : baseAllocation.targetNext ≠ destinationBlock := by
        intro eq
        apply pendingAtCall.avoidsReserved baseAllocation.sourceNext
          (by simp [BlockAllocation.extend])
        rw [BlockAllocation.extend_new, eq]
        exact ⟨_, _, destinationLookup⟩
      apply ScalarReads.agrees _ (Memory.assignLocation_agreesAt_of_ne neq assignResult)
      rw [allocation.callMemory_eq]
      have target := pendingAtCall.resultRelation
      rw [pendingAtCall.sourceResult_eq] at target
      have heq := (EmbeddedValueRelation.heap_iff.mp target).2
      rw [pendingAtCall.baseNext_eq, BlockAllocation.extend_new] at heq
      injection heq with block
      rw [← block]
      apply ScalarReads.of_constructor
      rw [pendingAtCall.arity]
      exact allocation.transition
    scalarHeap := fun noUSize small scalarHeap =>
      pendingAtCall.scalarHeap_assignLocal
        (by
          rw [allocation.callMemory_eq]
          exact
            allocation.pending.scalarHeap_ofAllocation scalarHeap
              allocation.transition noUSize small)
        ⟨_, _, destinationLookup⟩ assignResult
  }⟩

end ConstructorLocalBindingExecution

end CertiLean.CompCert.V318.Concrete.Runtime
