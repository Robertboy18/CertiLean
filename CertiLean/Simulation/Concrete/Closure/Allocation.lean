/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.Resolution
public import CertiLean.Simulation.Concrete.Layers.Closure

/-!
# Allocation statement of a partial application in the concrete Clight model

The first statement of a partial-application let `let x := pap f ys`,
`x = lean_alloc_closure((void*)(f), arity, n);`, run in `Concrete.clightModel program runtime` for
a runtime that includes the closure layer:

* `evalFunctionPointer`: the code pointer `(void*)f` evaluates to the pointer to the block of the
  final-program occurrence of `f`;
* `exists_papAllocationExecution`: the statement has a `PapAllocationExecution` whose allocator
  call returns the fresh block of `closureAllocationMemory` with the empty trace, so
  `PapAllocationExecution.steps` runs it to `skip`.

The `lean_closure_set` statements that follow are not covered here.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Closure

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.CompCert.V318.Concrete.Runtime

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}

/--
In the concrete Clight model, the cast `(void*)f` of the code pointer of a partial application
evaluates to the pointer to the block of the final-program occurrence of `f`, in every local
environment that does not bind the identifier of `f`.
-/
theorem evalFunctionPointer
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {directContext : Direct.Context}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    (occurrence :
      PartialApplicationFunctionResolution.Occurrence (clightModel program runtime) memory
        directContext LP64ClightContext.context functionName info source)
    (localAbsent : locals source.identifier = none) :
    ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
      (.cast source.clightFunction RuntimeHeaderClight.voidPointerType)
      (.pointer occurrence.resolution.block Offset.zero) := by
  obtain ⟨arguments, result, -, -, functionType⟩ := source.callShape
  have value_eq :
      occurrence.resolution.value = .pointer occurrence.resolution.block Offset.zero := by
    have dereference := occurrence.resolution.dereference
    rw [occurrence.functionType, functionType] at dereference
    simpa [clightModel, Memory.dereference, Memory.dereferenceLocation, accessMode]
      using dereference.symm
  have evaluation := (occurrence.resolution.withLocals locals localAbsent).evaluation temps
  rw [occurrence.functionType, functionType] at evaluation
  have clightFunction_eq :
      source.clightFunction =
        .variable source.identifier
          (.function arguments result Clight.defaultCallingConvention) := by
    simp [PartialApplicationSourceFunction.clightFunction, functionType,
      ToClight.decayArray, Clight.Expr.typeOf]
  rw [clightFunction_eq]
  refine .cast (value := occurrence.resolution.value) ?_ ?_
  · simpa [LeanObjectTagClight.ProgramFundefResolution.withLocals] using evaluation
  · rw [value_eq]
    simp [clightModel, Clight.Expr.typeOf, Scalar.cast, classifyCast,
      RuntimeHeaderClight.voidPointerType]

/--
In the concrete Clight model of `program`, whose input is the assembled program of `certified`, for
a runtime that includes the closure layer, the lowered allocation statement of a partial
application with arity `arity` and `count < arity` fixed arguments runs from the entry of
`function`: the allocator call returns the fresh block `memory.nextBlock` of
`closureAllocationMemory` on the code pointer of `f` with the empty trace, and the result is stored
into the destination local, provided `function` declares neither the allocator nor `f`, the locals
of the frame satisfy `LocalAllocationInvariant` and the destination has type `lean_object *`.
-/
theorem exists_papAllocationExecution
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (input : program.input = certified.program)
    {runtime : Runtime.Interface}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        function locals)
    (identifierAbsent :
      header.allocationIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst)
    (callerLocals : Memory.LocalAllocationInvariant program.composites locals memory)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {arity count : Nat}
    (occurrence :
      PartialApplicationFunctionResolution.Occurrence (clightModel program runtime) memory
        directContext LP64ClightContext.context functionName info source)
    (functionAbsent :
      source.identifier ∉ (function.parameters ++ function.variables).map Prod.fst)
    (arityPositive : 0 < arity)
    (countFit : count < arity)
    (arityFit : arity < UInt32.size)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    {block : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type)) :
    ∃ (allocatedMemory finalMemory : Memory.State)
      (execution :
        PapAllocationExecution header destination source arity count locals temps memory
          finalMemory),
      closureAllocationMemory memory (.pointer occurrence.resolution.block Offset.zero) arity
          count =
        some allocatedMemory ∧
        execution.callMemory = allocatedMemory ∧
        execution.resultValue = .pointer memory.nextBlock Offset.zero ∧
        execution.trace = runtime.emptyTrace := by
  have arityLiteral : arity < 2 ^ 63 := by
    simp [UInt32.size] at arityFit
    omega
  have countLiteral : count < 2 ^ 63 := by
    simp [UInt32.size] at arityFit
    omega
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (.pointer occurrence.resolution.block Offset.zero)
      arity count
  have externalCall :=
    includes.allocation arityPositive countFit arityFit allocated
  have allocatedLocals :
      Memory.LocalAllocationInvariant program.composites locals allocatedMemory :=
    callerLocals.ofPreservesExistingBlocks
      (closureAllocationMemory_preservesExistingBlocks allocated)
  have destinationByValue :
      ClightSemantics.ByValueType destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    allocatedLocals.toStoresAvailable.scalar
      (value := .pointer memory.nextBlock Offset.zero)
      destinationByValue destinationLookup
  have castResult :
      (clightModel program runtime).cast (.pointer memory.nextBlock Offset.zero)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
          destination.generatedLocal.binding.type allocatedMemory =
        some (.pointer memory.nextBlock Offset.zero) := by
    rw [destinationType]
    rfl
  have pointerCast :
      (clightModel program runtime).cast (.pointer occurrence.resolution.block Offset.zero)
          RuntimeHeaderClight.voidPointerType RuntimeHeaderClight.voidPointerType memory =
        some (.pointer occurrence.resolution.block Offset.zero) := by
    simp [clightModel, RuntimeHeaderClight.voidPointerType, Scalar.cast, classifyCast]
  have arityCast :=
    emittedConstructorNaturalCast program runtime arity memory
  have countCast :=
    emittedConstructorNaturalCast program runtime count memory
  rw [emittedConstructorNaturalValue_of_lt arityLiteral] at arityCast
  rw [emittedConstructorNaturalValue_of_lt countLiteral] at countCast
  exact ⟨allocatedMemory, finalMemory, {
    target :=
      allocationTarget_of_function_entry certified program input runtime header allocation
        identifierAbsent
    argumentValues :=
      [.pointer occurrence.resolution.block Offset.zero, constructorNaturalValue arity,
        constructorNaturalValue count]
    arguments :=
      .cons (evalFunctionPointer occurrence (allocation.elim (·.localAbsent functionAbsent)))
        pointerCast <|
      .cons
        (evalEmittedNatLiteral (clightModel program runtime) LP64ClightContext.context
          locals temps memory arity)
        arityCast <|
      .cons
        (evalEmittedNatLiteral (clightModel program runtime) LP64ClightContext.context
          locals temps memory count)
        countCast <|
      .nil
    trace := runtime.emptyTrace
    resultValue := .pointer memory.nextBlock Offset.zero
    callMemory := allocatedMemory
    externalCall := externalCall
    block
    convertedValue := .pointer memory.nextBlock Offset.zero
    localLookup := destinationLookup
    castResult
    assignResult
  }, allocated, rfl, rfl, rfl⟩

end CertiLean.CompCert.V318.Concrete.Closure
