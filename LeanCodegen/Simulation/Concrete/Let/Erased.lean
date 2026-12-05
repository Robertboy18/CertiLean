/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Inline

/-!
# Concrete erased values

The `lean_box(0)` call of an erased value and the assignment of its result to a caller local, used
by erased jump arguments. Erased lets are the index-`0` case of the boxed-scalar lets
(`Clight1BoxedScalarLetExecution`, `Concrete/Let/BoxedScalar.lean`).
-/

/-!
## World-indexed erased-value call and assignment

This module composes the exact source-stage execution of `lean_box(0)` with
the generated assignment of its result to a caller local. The helper advances
the target allocation frontier, while the local assignment and matching Lean
local write preserve the resulting world.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC

/--
Witness for one generated erased-value call followed by its
assignment to a generated local.
-/
structure Clight1ErasedAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (initialMemory : Memory.State)
    (result : Clight.Ident)
    (destination : ToClight.LocalBinding)
    (fvarId : Lean.FVarId) : Type where
  callMemory : Memory.State
  finalMemory : Memory.State
  laterAllocation : BlockAllocation
  assignment :
    Clight1.BoxCallExecution.CallAssignmentExecution
      header (Clight1FunctionEntry program runtime)
      caller continuation locals temps initialMemory callMemory
      finalMemory result (ToClight.localExpr destination)
  destinationLookup :
    locals destination.identifier =
      some (assignment.block, destination.type)
  callPreservation :
    initialMemory.PreservesExistingBlocks callMemory
  resultValue_eq :
    assignment.resultValue = .long Word64.one
  allocationExtension :
    allocation.Extends laterAllocation
  sourceFrontier :
    laterAllocation.sourceNext = allocation.sourceNext
  targetFrontier :
    laterAllocation.targetNext =
      FrontendHelpers.positiveSucc allocation.targetNext
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      locals laterAllocation
      (source.write fvarId Runtime.Value.erased) finalMemory
  erasedRelated :
    laterAllocation.ValueRelation Runtime.Value.erased (.long Word64.one)

/-- Existence of the complete exact erased-call assignment witness. -/
abbrev Clight1ErasedAssignmentOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (initialMemory : Memory.State)
    (result : Clight.Ident)
    (destination : ToClight.LocalBinding)
    (fvarId : Lean.FVarId) : Prop :=
  Nonempty
    (Clight1ErasedAssignmentExecution program runtime header
      projectionIds caller continuation locals temps allocation source
      initialMemory result destination fvarId)

/--
The concrete Clight1 helper call and generated local assignment implement one
source erased-value write while advancing only the target side of the world.
-/
theorem clight1ErasedAssignmentOutcome
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (caller : Clight.Function)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals allocation source initialMemory)
    (arguments :
      Clight1.BoxCallExecution.ArgumentExecution
        (clightModel program runtime) LP64ClightContext.context
        locals temps initialMemory)
    (target :
      Clight1.BoxCallExecution.ResolvedTarget
        (clightModel program runtime) locals temps initialMemory
        LP64ClightContext.context header)
    (result : Clight.Ident)
    (destination : ToClight.LocalBinding)
    (destinationKind : destination.kind = .variable)
    (destinationBlock : Block)
    (destinationLookup :
      locals destination.identifier =
        some (destinationBlock, destination.type))
    (destinationByValue :
      ClightSemantics.ByValueType destination.type)
    (resultCast :
      ∀ memory,
        ∃ converted,
          (clightModel program runtime).cast
              (.long Word64.one)
              (RuntimeHeaderClight.objectPointerType
                LP64ClightContext.context)
              destination.type memory =
            some converted)
    (fvarId : Lean.FVarId) :
    Clight1ErasedAssignmentOutcome program runtime header projectionIds
      caller continuation locals temps allocation source initialMemory result
      destination fvarId := by
  obtain
      ⟨callMemory, laterAllocation, bodyNonempty, callPreservation, allocationExtension,
        sourceFrontier, targetFrontier, callRelation, erasedRelated⟩ :=
    clight1BoxErasedOutcome program runtime projectionIds header.ids
      relation arguments
  obtain ⟨body⟩ := bodyNonempty
  obtain ⟨converted, castResult⟩ := resultCast callMemory
  obtain ⟨finalMemory, assignResult⟩ :=
    callRelation.callerLocals.toStoresAvailable.scalar
      (value := converted) destinationByValue destinationLookup
  have finalRelation :
      GeneratedFunctionStateRelation projectionIds program.composites
        locals laterAllocation
        (source.write fvarId Runtime.Value.erased) finalMemory :=
    callRelation.writeAssignLocal destinationLookup fvarId
      Runtime.Value.erased assignResult
  let assignment :
      Clight1.BoxCallExecution.CallAssignmentExecution
        header (Clight1FunctionEntry program runtime)
        caller continuation locals temps initialMemory callMemory
        finalMemory result (ToClight.localExpr destination) := {
    target := target
    arguments := arguments
    resultValue := .long Word64.one
    convertedValue := converted
    body := body
    block := destinationBlock
    offset := (clightModel program runtime).zeroOffset
    bitfield := (clightModel program runtime).fullBitfield
    evaluateLeft := by
      simpa [ToClight.localExpr, destinationKind] using
        (ClightSemantics.EvalLValue.local
          (temps := temps.set result (.long Word64.one))
          (memory := callMemory)
          destinationLookup)
    castResult := by
      simpa [ToClight.localExpr, destinationKind, Clight.Expr.typeOf] using
        castResult
    assignResult := by
      simpa [ToClight.localExpr, destinationKind, Clight.Expr.typeOf,
        clightModel] using assignResult
  }
  exact ⟨{
    callMemory := callMemory
    finalMemory := finalMemory
    laterAllocation := laterAllocation
    assignment := assignment
    destinationLookup := by
      change
        locals destination.identifier =
          some (destinationBlock, destination.type)
      exact destinationLookup
    callPreservation := callPreservation
    resultValue_eq := rfl
    allocationExtension := allocationExtension
    sourceFrontier := sourceFrontier
    targetFrontier := targetFrontier
    finalRelation := finalRelation
    erasedRelated := erasedRelated
  }⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime
