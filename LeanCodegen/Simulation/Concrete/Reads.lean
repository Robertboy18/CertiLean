/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Ctor.Pending
import LeanCodegen.Simulation.Contract.Alloc
import LeanCodegen.Simulation.Lexical.Origin

/-!
# Concrete reads of generated locals

World-indexed reads of generated locals and of the remaining LCNF arguments, carried by
a proof that keeps an evolving embedding from Lean heap addresses to CompCert blocks.
`AllocationCapturedLocalRead` reads one live LCNF variable through its generated Clight
local. It can forget the world, survives changes of temporaries and binding-preserving
lowering, relocates across control flow using binding origins, and transports to later
allocation worlds and to any later memory that agrees on the local blocks
(`transportOfAgreesAt`; target-only memory activity in particular), and across assignments to
distinct blocks.
`ScopedCapturedReadBoundary` lifts these operations to all reads of one lexical
scope.

For the arguments that constructor setters consume left to right,
`AllocationRemainingFVarReads` aligns the remaining LCNF arguments with their values and
survives assignment to the fresh constructor block; real argument evaluation with
lexical readiness supplies these reads. Finally, the world-free local, argument, object
and jump-boundary reads are shown to survive memory transitions that preserve the
generated function's blocks and assignments outside its local frame.
-/

/-!
### World-indexed reads of generated locals

The exact source-stage proof carries an evolving finite embedding from Lean
heap addresses to CompCert blocks. A captured generated-local read therefore
uses the value relation of the current `BlockAllocation`, rather than a fixed
whole-execution block map.

The target-side compiler evidence is unchanged: the source variable emits to
one exact Surface-C local, lowering resolves that local to one exact Clight
binding, and evaluating the binding reads the related concrete value.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- One live LCNF variable read through its exact generated Clight local. -/
structure AllocationCapturedLocalRead
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (memory : Memory.State)
    (argumentId : Lean.FVarId)
    (sourceValue : Runtime.Value) : Type where
  sourceName : String
  sourceSurfaceType : Surface.CType
  sourceBinding : ToClight.LocalBinding
  readBlock : Block
  targetValue : Value
  argumentEmission :
    directContext.local argumentId =
      .ok (.local sourceName sourceSurfaceType)
  sourceBindingLookup :
    ToClight.findLocal? sourceName loweringState.locals =
      some sourceBinding
  sourceTypeTranslation :
    ToClight.ofType LP64ClightContext.context sourceSurfaceType =
      .ok sourceBinding.type
  sourceKind :
    sourceBinding.kind = .variable
  sourceLocalLookup :
    targetLocals sourceBinding.identifier =
      some (readBlock, sourceBinding.type)
  valueRelated :
    allocation.ValueRelation sourceValue targetValue
  targetObjectCasted :
    sourceSurfaceType = .leanObjectPointer →
      ClightSemantics.CastedValue (clightModel program runtime)
        sourceBinding.type targetValue
  evaluation :
    ClightSemantics.EvalExpr (clightModel program runtime)
      targetLocals targetTemps memory
      (ToClight.decayArray (ToClight.localExpr sourceBinding))
      targetValue

namespace AllocationCapturedLocalRead

/-- Forget the world relation while retaining exact target emission and read. -/
def toTargetRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue) :
    CapturedLocalTargetRead (clightModel program runtime)
      LP64ClightContext.context directContext loweringState targetLocals
      targetTemps memory argumentId where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  sourceBinding := read.sourceBinding
  readBlock := read.readBlock
  targetValue := read.targetValue
  argumentEmission := read.argumentEmission
  sourceBindingLookup := read.sourceBindingLookup
  sourceTypeTranslation := read.sourceTypeTranslation
  sourceKind := read.sourceKind
  sourceLocalLookup := read.sourceLocalLookup
  targetObjectCasted := read.targetObjectCasted
  evaluation := read.evaluation

/-- Recover the ordinary target-only generated-local binding certificate. -/
def generatedLocalBindingCertificate
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue) :
    GeneratedLocalBindingCertificate LP64ClightContext.context
      loweringState read.sourceSurfaceType read.sourceName :=
  GeneratedLocalBindingCertificate.ofResolution
    read.sourceBinding read.sourceTypeTranslation read.sourceKind
    read.sourceBindingLookup

/-- Forget the source value and world while retaining the exact target read. -/
def toGeneratedLocalRead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue) :
    GeneratedLocalRead
      (clightContext := LP64ClightContext.context)
      (clightModel program runtime) loweringState targetLocals targetTemps
      memory where
  surfaceType := read.sourceSurfaceType
  name := read.sourceName
  generatedLocal := read.generatedLocalBindingCertificate
  readBlock := read.readBlock
  targetValue := read.targetValue
  localLookup := read.sourceLocalLookup
  evaluation := read.evaluation

/-- The prepared read lowers to its exact generated local expression. -/
theorem lowerExpression
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue) :
    (ToClight.lowerExpr LP64ClightContext.context
        (.local read.sourceName read.sourceSurfaceType)).run
          loweringState =
      .ok
        ({ setup := []
           value :=
             ToClight.decayArray
               (ToClight.localExpr read.sourceBinding) },
          loweringState) :=
  read.toGeneratedLocalRead.lowerExpression

/-- Changing only temporary values preserves a generated-local read. -/
def rebaseTargetTemps
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals initialTemps allocation memory argumentId sourceValue) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals finalTemps allocation memory argumentId sourceValue := by
  let targetRead := read.toGeneratedLocalRead.rebaseTargetTemps
    (finalTemps := finalTemps)
  exact {
    sourceName := read.sourceName
    sourceSurfaceType := read.sourceSurfaceType
    sourceBinding := read.sourceBinding
    readBlock := read.readBlock
    targetValue := read.targetValue
    argumentEmission := read.argumentEmission
    sourceBindingLookup := read.sourceBindingLookup
    sourceTypeTranslation := read.sourceTypeTranslation
    sourceKind := read.sourceKind
    sourceLocalLookup := read.sourceLocalLookup
    valueRelated := read.valueRelated
    targetObjectCasted := read.targetObjectCasted
    evaluation := targetRead.evaluation
  }

/--
Re-index a read after lowering preserves its exact generated-local binding.
-/
def rebaseLoweringStatePreserving
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (read :
      AllocationCapturedLocalRead program runtime directContext
        initialLoweringState targetLocals targetTemps allocation memory
        argumentId sourceValue) :
    AllocationCapturedLocalRead program runtime directContext finalLoweringState
      targetLocals targetTemps allocation memory argumentId sourceValue where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  sourceBinding := read.sourceBinding
  readBlock := read.readBlock
  targetValue := read.targetValue
  argumentEmission := read.argumentEmission
  sourceBindingLookup := preserves read.sourceBindingLookup
  sourceTypeTranslation := read.sourceTypeTranslation
  sourceKind := read.sourceKind
  sourceLocalLookup := read.sourceLocalLookup
  valueRelated := read.valueRelated
  targetObjectCasted := read.targetObjectCasted
  evaluation := read.evaluation

/--
Relocate one captured read to another lowering state once its exact generated
local binding is known to resolve there.

This pointwise boundary is needed at a selected join label: inner-block locals
may leave scope, while every variable captured by the join retains its exact
generated binding.
-/
def relocateLoweringState
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext
        initialLoweringState targetLocals targetTemps allocation memory
        argumentId sourceValue)
    (finalLookup :
      ToClight.findLocal? read.sourceName finalLoweringState.locals =
        some read.sourceBinding) :
    AllocationCapturedLocalRead program runtime directContext finalLoweringState
      targetLocals targetTemps allocation memory argumentId sourceValue where
  sourceName := read.sourceName
  sourceSurfaceType := read.sourceSurfaceType
  sourceBinding := read.sourceBinding
  readBlock := read.readBlock
  targetValue := read.targetValue
  argumentEmission := read.argumentEmission
  sourceBindingLookup := finalLookup
  sourceTypeTranslation := read.sourceTypeTranslation
  sourceKind := read.sourceKind
  sourceLocalLookup := read.sourceLocalLookup
  valueRelated := read.valueRelated
  targetObjectCasted := read.targetObjectCasted
  evaluation := read.evaluation

/--
Transport a captured read to a later allocation world and a later memory that agrees with the
earlier one on every local block of `targetLocals`. The value relation is monotone under world
extension.
-/
noncomputable def transportOfAgreesAt
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation}
    {earlierMemory laterMemory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
        initialTemps earlier earlierMemory argumentId sourceValue)
    (extension : earlier.Extends laterAllocation)
    (agrees :
      ∀ {identifier block type}, targetLocals identifier = some (block, type) →
        earlierMemory.AgreesAt laterMemory block) :
    AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
      finalTemps laterAllocation laterMemory argumentId sourceValue := by
  exact {
    sourceName := read.sourceName
    sourceSurfaceType := read.sourceSurfaceType
    sourceBinding := read.sourceBinding
    readBlock := read.readBlock
    targetValue := read.targetValue
    argumentEmission := read.argumentEmission
    sourceBindingLookup := read.sourceBindingLookup
    sourceTypeTranslation := read.sourceTypeTranslation
    sourceKind := read.sourceKind
    sourceLocalLookup := read.sourceLocalLookup
    valueRelated := read.valueRelated.transport extension
    targetObjectCasted := read.targetObjectCasted
    evaluation := by
      have readEvaluation := read.evaluation
      have sourceLocalLookup := read.sourceLocalLookup
      have agreement := agrees sourceLocalLookup
      generalize hreadType : read.sourceBinding.type = readType
        at sourceLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            sourceLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local sourceLocalLookup)
          (by
            have earlierDereference :=
              ClightSemantics.EvalExpr.local_variable_dereference
                sourceLocalLookup readEvaluation
            simp only [Clight.Expr.typeOf, clightModel,
              Memory.dereference] at earlierDereference ⊢
            rw [← agreement.dereferenceLocation]
            exact earlierDereference)
  }

/--
Transport a captured read across target-only memory activity and a later
allocation world. Existing local blocks keep their contents, and the value
relation is monotone under world extension.
-/
noncomputable def transport
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation}
    {earlierMemory laterMemory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals initialTemps earlier earlierMemory argumentId
        sourceValue)
    (locals :
      Memory.LocalAllocationInvariant program.composites targetLocals
        earlierMemory)
    (extension : earlier.Extends laterAllocation)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals finalTemps laterAllocation laterMemory argumentId sourceValue :=
  read.transportOfAgreesAt extension fun lookup =>
    preservation.agrees _ (locals.blockValid lookup)

/--
A captured generated-local read survives an assignment to a distinct local
block. The allocation world is unchanged because assignments do not allocate.
-/
noncomputable def ofDistinctBlockAssignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory assignedMemory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals initialTemps allocation memory argumentId sourceValue)
    (different : assignedBlock ≠ read.readBlock)
    (assignment :
      Memory.assign program.composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals finalTemps allocation assignedMemory argumentId sourceValue := by
  exact {
    sourceName := read.sourceName
    sourceSurfaceType := read.sourceSurfaceType
    sourceBinding := read.sourceBinding
    readBlock := read.readBlock
    targetValue := read.targetValue
    argumentEmission := read.argumentEmission
    sourceBindingLookup := read.sourceBindingLookup
    sourceTypeTranslation := read.sourceTypeTranslation
    sourceKind := read.sourceKind
    sourceLocalLookup := read.sourceLocalLookup
    valueRelated := read.valueRelated
    targetObjectCasted := read.targetObjectCasted
    evaluation := by
      have readEvaluation := read.evaluation
      have sourceLocalLookup := read.sourceLocalLookup
      generalize hreadType : read.sourceBinding.type = readType
        at sourceLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            sourceLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local sourceLocalLookup)
          (by
            have before :=
              ClightSemantics.EvalExpr.local_variable_dereference
                sourceLocalLookup readEvaluation
            simp only [Clight.Expr.typeOf, clightModel,
              Memory.dereference] at before ⊢
            exact
              Memory.assign_preserves_other_dereference
                different assignment before)
  }

end AllocationCapturedLocalRead

namespace AllocationCapturedLocalRead

/--
A world-indexed read of the same variable uses the exact binding
recorded by its lowering-state origin.
-/
theorem origin_binding_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory fvarId sourceValue)
    (origin :
      LocalBindingOrigin directContext LP64ClightContext.context
        loweringState fvarId) :
    origin.binding = read.sourceBinding := by
  have expression_eq :
      (.local origin.sourceName origin.sourceSurfaceType : Surface.Expr) =
        .local read.sourceName read.sourceSurfaceType :=
    Except.ok.inj
      (origin.localEmission.symm.trans read.argumentEmission)
  injection expression_eq with sourceName_eq sourceSurfaceType_eq
  have originLookup :
      ToClight.findLocal? read.sourceName loweringState.locals =
        some origin.binding := by
    simpa only [sourceName_eq] using origin.bindingLookup
  exact Option.some.inj (originLookup.symm.trans read.sourceBindingLookup)

end AllocationCapturedLocalRead

/-- Captured generated-local reads restricted to one lexical LCNF scope. -/
structure ScopedCapturedReadBoundary
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (directContext : Direct.Context)
    (scope : Scope)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (memory : Memory.State)
    (sourceState : Runtime.State) : Type where
  capture :
    ∀ {fvarId : Lean.FVarId} {sourceValue : Runtime.Value},
      scope.variables fvarId →
      sourceState.read fvarId = some sourceValue →
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory fvarId sourceValue

namespace ScopedCapturedReadBoundary

/-- Restrict scoped reads along lexical-scope containment. -/
def restrict
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {smaller larger : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    (extension :
      ScopeExtension smaller larger)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext larger
        loweringState targetLocals targetTemps allocation memory sourceState) :
    ScopedCapturedReadBoundary program runtime directContext smaller
      loweringState targetLocals targetTemps allocation memory sourceState where
  capture inScope sourceRead :=
    reads.capture (extension.variables _ inScope) sourceRead

/--
Re-index captured reads along a pointwise inclusion of live variables.

This is useful when a lexical transition changes only the visible join set:
the variable component of the scope remains unchanged, so every existing
captured read can be retained verbatim.
-/
def reindexVariables
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {sourceScope targetScope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    (variables :
      ∀ fvarId,
        targetScope.variables fvarId →
          sourceScope.variables fvarId)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext
        sourceScope loweringState targetLocals targetTemps allocation memory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      targetScope loweringState targetLocals targetTemps allocation memory
      sourceState where
  capture inScope sourceRead :=
    reads.capture (variables _ inScope) sourceRead

/-- Transport every live lexical read to a later target allocation world. -/
noncomputable def transport
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation}
    {earlierMemory laterMemory : Memory.State}
    {sourceState : Runtime.State}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals initialTemps earlier earlierMemory
        sourceState)
    (locals :
      Memory.LocalAllocationInvariant program.composites targetLocals
        earlierMemory)
    (extension : earlier.Extends laterAllocation)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals finalTemps laterAllocation laterMemory
      sourceState where
  capture inScope sourceRead :=
    (reads.capture inScope sourceRead).transport
      locals extension preservation

/-- Transport every live read across lowering that preserves local bindings. -/
def rebaseLoweringStatePreserving
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        initialLoweringState targetLocals targetTemps allocation memory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext scope
      finalLoweringState targetLocals targetTemps allocation memory sourceState where
  capture inScope sourceRead :=
    (reads.capture inScope sourceRead).rebaseLoweringStatePreserving
      preserves

/--
Relocate scoped reads when the selected generated entry resolves exactly the
binding required by each captured variable.
-/
def relocateLoweringState
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        initialLoweringState targetLocals targetTemps allocation memory
        sourceState)
    (resolves :
      ∀ {fvarId : Lean.FVarId} {sourceValue : Runtime.Value}
          (inScope : scope.variables fvarId)
          (sourceRead : sourceState.read fvarId = some sourceValue),
        let read := reads.capture inScope sourceRead
        ToClight.findLocal? read.sourceName finalLoweringState.locals =
          some read.sourceBinding) :
    ScopedCapturedReadBoundary program runtime directContext scope
      finalLoweringState targetLocals targetTemps allocation memory sourceState where
  capture inScope sourceRead :=
    let read := reads.capture inScope sourceRead
    read.relocateLoweringState (resolves inScope sourceRead)

/--
Transport every live lexical read across an assignment whose destination
block is distinct from the block used by each captured read.
-/
noncomputable def ofDistinctBlockAssignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory assignedMemory : Memory.State}
    {sourceState : Runtime.State}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals initialTemps allocation memory sourceState)
    (different :
      ∀ {fvarId sourceValue}
        (inScope : scope.variables fvarId)
        (sourceRead : sourceState.read fvarId = some sourceValue),
        assignedBlock ≠
          (reads.capture inScope sourceRead).readBlock)
    (assignment :
      Memory.assign program.composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals finalTemps allocation assignedMemory
      sourceState where
  capture inScope sourceRead :=
    (reads.capture inScope sourceRead).ofDistinctBlockAssignment
      (different inScope sourceRead) assignment

end ScopedCapturedReadBoundary

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
### World-indexed reads for remaining LCNF arguments

Constructor setters consume an LCNF argument list from left to right while
target allocation and field assignments change the concrete memory. This
module packages the exact generated-local reads for every remaining captured
argument and transports them through those concrete transitions.

Erased arguments carry no source-local read. Captured arguments carry a
`AllocationCapturedLocalRead`, so their value relation follows the current
allocation world rather than a fixed whole-execution embedding.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The target read required by one evaluated LCNF argument. -/
def CapturedArgumentRead
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (memory : Memory.State)
    (sourceValue : Runtime.Value) :
    Arg .impure → Type
  | .erased =>
      Unit
  | .fvar argumentId =>
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue

/--
Target reads for two structurally aligned LCNF argument/value lists.
-/
def AllocationRemainingFVarReads
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (memory : Memory.State) :
    List (Arg .impure) → List Runtime.Value → Type
  | [], [] =>
      Unit
  | argument :: arguments, sourceValue :: sourceValues =>
      CapturedArgumentRead program runtime directContext loweringState
          targetLocals targetTemps allocation memory sourceValue argument ×
        AllocationRemainingFVarReads program runtime directContext loweringState
          targetLocals targetTemps allocation memory arguments sourceValues
  | _, _ =>
      Empty

namespace AllocationRemainingFVarReads

/-- Expose the exact read for a captured-variable head argument. -/
def fvarHead
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : FVarId}
    {arguments : List (Arg .impure)}
    {sourceValue : Runtime.Value}
    {sourceValues : List Runtime.Value}
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation memory
        (.fvar argumentId :: arguments) (sourceValue :: sourceValues)) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation memory argumentId sourceValue :=
  reads.1

/-- Drop the aligned argument/value head. -/
def tail
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argument : Arg .impure}
    {arguments : List (Arg .impure)}
    {sourceValue : Runtime.Value}
    {sourceValues : List Runtime.Value}
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation memory
        (argument :: arguments) (sourceValue :: sourceValues)) :
    AllocationRemainingFVarReads program runtime directContext loweringState
      targetLocals targetTemps allocation memory arguments sourceValues :=
  reads.2

/--
Every evaluated value represented by the prepared argument reads is already
allocated in the current source world.
-/
theorem valuesAllocatedBelow
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation memory arguments sourceValues)
    (evaluation :
      EvalArgs (Runtime.model primitives) sourceState arguments sourceValues) :
    ∀ (index : Nat) (sourceValue : Runtime.Value),
      sourceValues[index]? = some sourceValue →
        ValueAllocatedBelow allocation.sourceNext sourceValue := by
  let motive :=
    fun (arguments : List (Arg .impure))
        (sourceValues : List Runtime.Value)
        (_ :
          EvalArgs (Runtime.model primitives) sourceState
            arguments sourceValues) =>
      AllocationRemainingFVarReads program runtime directContext loweringState
          targetLocals targetTemps allocation memory arguments sourceValues →
        ∀ (index : Nat) (sourceValue : Runtime.Value),
          sourceValues[index]? = some sourceValue →
            ValueAllocatedBelow allocation.sourceNext sourceValue
  let nilCase :
      motive [] []
        (EvalArgs.nil
          (rt := Runtime.model primitives)
          (state := sourceState)) := by
    intro _ index sourceValue sourceValueLookup
    simp at sourceValueLookup
  let consCase :
      ∀ {argument : Arg .impure}
        {headValue : Runtime.Value}
        {tailArguments : List (Arg .impure)}
        {tailValues : List Runtime.Value}
        (headEvaluation :
          EvalArg (Runtime.model primitives) sourceState argument headValue)
        (tailEvaluation :
          EvalArgs (Runtime.model primitives) sourceState
            tailArguments tailValues),
        motive tailArguments tailValues tailEvaluation →
          motive (argument :: tailArguments) (headValue :: tailValues)
            (.cons headEvaluation tailEvaluation) := by
    intro argument headValue tailArguments tailValues headEvaluation
      tailEvaluation inductionHypothesis reads index sourceValue
      sourceValueLookup
    cases index with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq]
          at sourceValueLookup
        subst sourceValue
        refine
          @EvalArg.rec (Runtime.model primitives) sourceState
            (fun argument headValue _ =>
              CapturedArgumentRead program runtime directContext
                  loweringState targetLocals targetTemps allocation memory
                  headValue argument →
                ValueAllocatedBelow allocation.sourceNext headValue)
            ?_ ?_ argument headValue headEvaluation reads.1
        · intro _
          trivial
        · intro argumentId value sourceRead read
          exact read.valueRelated.allocated
    | succ index =>
        apply inductionHypothesis reads.2 index sourceValue
        simpa only [List.getElem?_cons_succ] using sourceValueLookup
  exact
    (@EvalArgs.rec (Runtime.model primitives) sourceState motive nilCase
      consCase arguments sourceValues evaluation)
      reads

/-- Changing only target temporaries preserves every prepared read. -/
noncomputable def rebaseTargetTemps
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals initialTemps allocation memory arguments sourceValues) :
    AllocationRemainingFVarReads program runtime directContext loweringState
      targetLocals finalTemps allocation memory arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil => exact ()
      | cons _ _ => exact nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil => exact nomatch reads
      | cons sourceValue sourceValues =>
          cases argument with
          | erased =>
              exact
                ((),
                  inductionHypothesis reads.2)
          | fvar argumentId =>
              exact
                (reads.1.rebaseTargetTemps,
                  inductionHypothesis reads.2)
          | type _ impossible =>
              cases impossible

/--
Lowering-state changes that preserve existing local bindings preserve every
prepared argument read.
-/
noncomputable def rebaseLoweringStatePreserving
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (reads :
      AllocationRemainingFVarReads program runtime directContext
        initialLoweringState targetLocals targetTemps allocation memory
        arguments sourceValues) :
    AllocationRemainingFVarReads program runtime directContext finalLoweringState
      targetLocals targetTemps allocation memory arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil => exact ()
      | cons _ _ => exact nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil => exact nomatch reads
      | cons sourceValue sourceValues =>
          cases argument with
          | erased =>
              exact
                ((),
                  inductionHypothesis reads.2)
          | fvar argumentId =>
              exact
                (reads.1.rebaseLoweringStatePreserving preserves,
                  inductionHypothesis reads.2)
          | type _ impossible =>
              cases impossible

/--
Transport every remaining read through target-only allocation and a memory
transition that preserves existing local blocks.
-/
noncomputable def transport
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation}
    {earlierMemory laterMemory : Memory.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals initialTemps earlier earlierMemory
        arguments sourceValues)
    (locals :
      Memory.LocalAllocationInvariant program.composites targetLocals
        earlierMemory)
    (extension : earlier.Extends laterAllocation)
    (preservation :
      earlierMemory.PreservesExistingBlocks laterMemory) :
    AllocationRemainingFVarReads program runtime directContext loweringState
      targetLocals finalTemps laterAllocation laterMemory arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil => exact ()
      | cons _ _ => exact nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil => exact nomatch reads
      | cons sourceValue sourceValues =>
          cases argument with
          | erased =>
              exact
                ((),
                  inductionHypothesis reads.2)
          | fvar argumentId =>
              exact
                (reads.1.transport locals extension preservation,
                  inductionHypothesis reads.2)
          | type _ impossible =>
              cases impossible

/--
Every remaining local read survives assignment to the fresh constructor
block, which the pending relation proves is outside the generated local frame.
-/
noncomputable def ofConstructorFieldAssignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {constructorArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory assignedMemory : Memory.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    {assignedValue : Value}
    (reads :
      AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals initialTemps allocation memory arguments sourceValues)
    (pending :
      PendingConstructorRelationCore
        projectionIds program.composites targetLocals baseAllocation allocation
        baseState sourceState
        sourceResult info constructorArguments targetResult initialized memory)
    (assignment :
      Memory.assign program.composites
        (ProjectionHeaderClight.objectPointerType projectionIds)
        memory baseAllocation.targetNext
        (Layout.constructorObjectFieldOffset initialized)
        .full assignedValue assignedMemory) :
    AllocationRemainingFVarReads program runtime directContext loweringState
      targetLocals finalTemps allocation assignedMemory arguments sourceValues := by
  induction arguments generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil => exact ()
      | cons _ _ => exact nomatch reads
  | cons argument arguments inductionHypothesis =>
      cases sourceValues with
      | nil => exact nomatch reads
      | cons sourceValue sourceValues =>
          cases argument with
          | erased =>
              exact
                ((),
                  inductionHypothesis reads.2)
          | fvar argumentId =>
              have localBlock :
                  LocalBlock targetLocals reads.1.readBlock :=
                ⟨reads.1.sourceBinding.identifier,
                  reads.1.sourceBinding.type,
                  reads.1.sourceLocalLookup⟩
              have different :
                  baseAllocation.targetNext ≠ reads.1.readBlock := by
                intro equal
                apply pending.freshBlock_not_local
                simpa [equal] using localBlock
              exact
                (reads.1.ofDistinctBlockAssignment different assignment,
                  inductionHypothesis reads.2)
          | type _ impossible =>
              cases impossible

end AllocationRemainingFVarReads

namespace ScopedCapturedReadBoundary

/--
Every live lexical read survives assignment to the fresh constructor block,
which is outside the generated local frame.
-/
noncomputable def ofConstructorFieldAssignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {constructorArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory assignedMemory : Memory.State}
    {readState : Runtime.State}
    {assignedValue : Value}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals initialTemps allocation memory readState)
    (pending :
      PendingConstructorRelationCore
        projectionIds program.composites targetLocals baseAllocation allocation
        baseState sourceState sourceResult info constructorArguments
        targetResult initialized memory)
    (assignment :
      Memory.assign program.composites
        (ProjectionHeaderClight.objectPointerType projectionIds)
        memory baseAllocation.targetNext
        (Layout.constructorObjectFieldOffset initialized)
        .full assignedValue assignedMemory) :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals finalTemps allocation assignedMemory
      readState :=
  reads.ofDistinctBlockAssignment
    (assignment := assignment)
    (by
      intro fvarId sourceValue inScope sourceRead
      let read := reads.capture inScope sourceRead
      have localBlock :
          LocalBlock targetLocals read.readBlock :=
        ⟨read.sourceBinding.identifier,
          read.sourceBinding.type,
          read.sourceLocalLookup⟩
      intro equal
      apply pending.freshBlock_not_local
      simpa [equal] using localBlock)

/--
Real LCNF argument evaluation plus lexical readiness supplies the exact
world-indexed target reads for all remaining captured arguments.
-/
theorem evalArgsRemainingFVarReadsNonempty
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (argumentsReady :
      Every (ArgReady scope) arguments)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation memory sourceState)
    (evaluation :
      EvalArgs (Runtime.model primitives) sourceState arguments sourceValues) :
    Nonempty
      (AllocationRemainingFVarReads program runtime directContext loweringState
        targetLocals targetTemps allocation memory arguments sourceValues) := by
  let motive :=
    fun (arguments : List (Arg .impure))
        (sourceValues : List Runtime.Value)
        (_ :
          EvalArgs (Runtime.model primitives) sourceState
            arguments sourceValues) =>
      Every (ArgReady scope) arguments →
        Nonempty
          (AllocationRemainingFVarReads program runtime directContext
            loweringState targetLocals targetTemps allocation memory
            arguments sourceValues)
  let nilCase :
      motive [] []
        (EvalArgs.nil
          (rt := Runtime.model primitives)
          (state := sourceState)) := by
    intro _
    exact ⟨()⟩
  let consCase :
      ∀ {argument : Arg .impure}
        {sourceValue : Runtime.Value}
        {arguments : List (Arg .impure)}
        {sourceValues : List Runtime.Value}
        (head :
          EvalArg (Runtime.model primitives) sourceState argument
            sourceValue)
        (tail :
          EvalArgs (Runtime.model primitives) sourceState arguments
            sourceValues),
        motive arguments sourceValues tail →
          motive (argument :: arguments) (sourceValue :: sourceValues)
            (.cons head tail) := by
    intro argument sourceValue arguments sourceValues head tail induction
      ready
    change
      ArgReady scope argument ∧ Every (ArgReady scope) arguments at ready
    rcases ready with ⟨headReady, tailReady⟩
    rcases induction tailReady with ⟨tailReads⟩
    refine
      @EvalArg.rec (Runtime.model primitives) sourceState
        (fun argument sourceValue _ =>
          ArgReady scope argument →
            Nonempty
              (AllocationRemainingFVarReads program runtime directContext
                loweringState targetLocals targetTemps allocation memory
                (argument :: arguments) (sourceValue :: sourceValues)))
        ?_ ?_ argument sourceValue head headReady
    · intro _
      exact ⟨(), tailReads⟩
    · intro argumentId value sourceRead inScope
      exact ⟨reads.capture inScope sourceRead, tailReads⟩
  exact
    (@EvalArgs.rec (Runtime.model primitives) sourceState motive nilCase
      consCase arguments sourceValues evaluation)
      argumentsReady

/-- Choose the reads justified by source evaluation and lexical readiness. -/
noncomputable def evalArgsRemainingFVarReads
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List Runtime.Value}
    (argumentsReady :
      Every (ArgReady scope) arguments)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation memory sourceState)
    (evaluation :
      EvalArgs (Runtime.model primitives) sourceState arguments sourceValues) :
    AllocationRemainingFVarReads program runtime directContext loweringState
      targetLocals targetTemps allocation memory arguments sourceValues :=
  Classical.choice
    (evalArgsRemainingFVarReadsNonempty argumentsReady reads evaluation)

end ScopedCapturedReadBoundary

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318

open LeanCodegen.CompCert.V318.Concrete

open LeanCodegen

open LeanCodegen.EmitC

open LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.EmitC.SemanticBridge

open LeanCodegen.EmitC.Simulation

open LeanCodegen.EmitC.SequentialObjectInitializationRuntime

/--
A target-only generated-local read survives a memory transition that preserves
all blocks allocated for the active generated function.
-/
noncomputable def GeneratedLocalRead.ofPreservesExistingBlocks
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier later : Memory.State}
    (read :
      GeneratedLocalRead (clightContext := clightContext)
        (clightModel program runtime) loweringState targetLocals initialTemps
        earlier)
    (locals :
      Memory.LocalAllocationInvariant program.composites targetLocals earlier)
    (preservation : earlier.PreservesExistingBlocks later) :
    GeneratedLocalRead (clightContext := clightContext)
      (clightModel program runtime) loweringState targetLocals finalTemps later := by
  exact {
    surfaceType := read.surfaceType
    name := read.name
    generatedLocal := read.generatedLocal
    readBlock := read.readBlock
    targetValue := read.targetValue
    localLookup := read.localLookup
    evaluation := by
      have readEvaluation := read.evaluation
      have localLookup := read.localLookup
      have readBlockValid :=
        locals.blockValid localLookup
      generalize hreadType : read.binding.type = readType
        at localLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            localLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local localLookup)
          (by
            have earlierDereference :=
              ClightSemantics.EvalExpr.local_variable_dereference
                localLookup readEvaluation
            simp only [Clight.Expr.typeOf, clightModel,
              Memory.dereference] at earlierDereference ⊢
            rw [← preservation.dereferenceLocation readBlockValid]
            exact earlierDereference)
  }

/--
A target-only generated-local read survives an assignment outside the active
generated function's local frame and a lowering-state change that leaves the
local list unchanged.
-/
noncomputable def GeneratedLocalRead.ofNonLocalAssignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory assignedMemory : Memory.State}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (read :
      GeneratedLocalRead (clightContext := clightContext)
        (clightModel program runtime) initialLoweringState targetLocals
        initialTemps memory)
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (assignedNotLocal : ¬ LocalBlock targetLocals assignedBlock)
    (assignment :
      Memory.assign program.composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    GeneratedLocalRead (clightContext := clightContext)
      (clightModel program runtime) finalLoweringState targetLocals finalTemps
      assignedMemory := by
  let finalGeneratedLocal :
      GeneratedLocalBindingCertificate clightContext finalLoweringState
        read.surfaceType read.name :=
    GeneratedLocalBindingCertificate.ofResolution read.binding
      read.generatedLocal.typeTranslation read.generatedLocal.kind
      (by simpa only [localsEqual] using read.generatedLocal.resolves)
  have different : assignedBlock ≠ read.readBlock := by
    intro equal
    apply assignedNotLocal
    have lookup := read.localLookup
    simp only [clightModel] at lookup
    exact
      ⟨read.binding.identifier, read.binding.type,
        by simpa [equal] using lookup⟩
  exact {
    surfaceType := read.surfaceType
    name := read.name
    generatedLocal := finalGeneratedLocal
    readBlock := read.readBlock
    targetValue := read.targetValue
    localLookup := by
      simpa [finalGeneratedLocal,
        GeneratedLocalBindingCertificate.ofResolution] using
        read.localLookup
    evaluation := by
      change
        ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
          finalTemps assignedMemory
          (ToClight.decayArray (ToClight.localExpr read.binding))
          read.targetValue
      have readEvaluation := read.evaluation
      have localLookup := read.localLookup
      generalize hreadType : read.binding.type = readType
        at localLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            localLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local localLookup)
          (by
            have before :=
              ClightSemantics.EvalExpr.local_variable_dereference
                localLookup readEvaluation
            simp only [Clight.Expr.typeOf, clightModel,
              Memory.dereference] at before ⊢
            exact
              Memory.assign_preserves_other_dereference
                different assignment before)
  }

end LeanCodegen.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp]
  LeanCodegen.CompCert.V318.Concrete.Runtime.AllocationCapturedLocalRead.generatedLocalBindingCertificate
