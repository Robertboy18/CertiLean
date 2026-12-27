/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Reads

/-!
# Captured reads across a store outside the local frame

A store of any chunk at any offset in a block that is not a block of the
target locals keeps every world-indexed captured local read
(`AllocationCapturedLocalRead.afterStore`), and so every scoped captured
read boundary whose source reads are unchanged
(`ScopedCapturedReadBoundary.afterStore`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace AllocationCapturedLocalRead

/--
A captured local read survives a store of `value` with chunk `chunk` at
`offset` in a block `block` that is not a block of the target locals.
-/
def afterStore
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : CertiLean.Runtime.Value}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (stored : memory.store chunk block offset value = some laterMemory)
    (notLocal : ¬ LocalBlock targetLocals block) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation laterMemory argumentId sourceValue := by
  have different : read.readBlock ≠ block := by
    intro equal
    have localLookup := read.sourceLocalLookup
    rw [equal] at localLookup
    exact notLocal
      ⟨read.sourceBinding.identifier, read.sourceBinding.type, localLookup⟩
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
            rw [((Memory.State.store_agreesAt_of_ne different
              stored).dereferenceLocation _ _ _).symm]
            exact before)
  }

end AllocationCapturedLocalRead

namespace ScopedCapturedReadBoundary

/--
Scoped captured reads survive a source step that keeps every local read and a
store in a block that is not a block of the target locals.
-/
def afterStore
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
    {memory laterMemory : Memory.State}
    {source later : CertiLean.Runtime.State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (boundary :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation memory source)
    (reads : ∀ fvarId, later.read fvarId = source.read fvarId)
    (stored : memory.store chunk block offset value = some laterMemory)
    (notLocal : ¬ LocalBlock targetLocals block) :
    ScopedCapturedReadBoundary program runtime directContext scope
      loweringState targetLocals targetTemps allocation laterMemory later where
  capture := fun inScope sourceRead =>
    (boundary.capture inScope (by rw [← reads]; exact sourceRead)).afterStore
      stored notLocal

end ScopedCapturedReadBoundary

end CertiLean.CompCert.V318.Concrete.Runtime
