/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Simulation

/-!
# The write cases of explicit boxing through `afterWrite_nonempty`

Each of the retired `ExplicitCastPlan.Simulation.toUSizeSetSimulation_nonempty` and
`ExplicitCastPlan.Simulation.toScalarSetSimulation_nonempty` is one application of
`ExplicitCastPlan.Simulation.afterWrite_nonempty` (Passes/Boxing/Simulation.lean) to a concrete
write simulation (`concreteUSizeSet_simulation`, `concreteScalarSet_simulation`) and to the
`usizeSet` or `scalarSet` constructor of `ExplicitCodePlan.Simulation`. Each `example` below is
the unchanged statement of one of them, proved by that one application.
-/

namespace LeanCodegenTest.Passes.BoxingWrite

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.Runtime

/-- The statement of the retired `ExplicitCastPlan.Simulation.toUSizeSetSimulation_nonempty`,
as one application of `afterWrite_nonempty`. -/
example
    {primitives : Primitives} {sourceId castId objectId : FVarId} {sourceType : Expr} {index : Nat}
    {value : ExplicitCastPlan sourceId castId sourceType ImpureType.usize}
    {sourceNext targetNext : Code .impure} {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv} {sourceState targetState sourceSetState : State}
    {context : ExplicitValueContext} {sourceObject targetObject : Value}
    {sourceResult targetResult : ExecResult (model primitives.withConcreteBoxing)}
    (hvalue : ExplicitCastPlan.Simulation primitives value sourceState targetState context)
    (hsourceObject : sourceState.read objectId = some sourceObject)
    (htargetObject : hvalue.targetFinal.read objectId = some targetObject)
    (hobject :
      ExplicitValueRelation primitives.byteOrder hvalue.targetFinal hvalue.post.embedding
        ImpureType.tobject sourceObject targetObject)
    (resources :
      ExplicitMutationResources primitives.byteOrder sourceState hvalue.targetFinal
        hvalue.post.embedding hvalue.finalContext sourceObject targetObject)
    (hsourceSet :
      (model primitives.withConcreteBoxing).usizeSet sourceObject index hvalue.sourceValue
        sourceState sourceSetState)
    (hnext :
      ∀ {targetSetState : State},
        ExplicitStateRelation primitives sourceSetState targetSetState hvalue.finalContext →
        Nonempty
          (ExplicitCodePlan.Simulation primitives nextPlan sourceJoins targetJoins
            sourceSetState targetSetState hvalue.finalContext sourceResult targetResult)) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives
        (.usizeSet (objectId := objectId) (index := index) value nextPlan)
        sourceJoins targetJoins sourceState targetState context sourceResult targetResult) :=
  hvalue.afterWrite_nonempty hsourceSet.preserves_read
    (concreteUSizeSet_simulation hvalue.post.sourceHeapBelowNext hvalue.post.sourceHeapClosed
      hvalue.post.targetWellFormed hvalue.post.heapCorrespondence hobject hvalue.valueRelation
      resources hsourceSet)
    hnext fun htargetSet hpost hnextSimulation =>
      .usizeSet (castContext := hvalue.finalContext) (setContext := hvalue.finalContext) hvalue
        hsourceObject htargetObject hsourceSet htargetSet hpost hnextSimulation

/-- The statement of the retired `ExplicitCastPlan.Simulation.toScalarSetSimulation_nonempty`,
as one application of `afterWrite_nonempty`. -/
example
    {primitives : Primitives} {sourceId castId objectId : FVarId} {sourceType fieldType : Expr}
    {index offset : Nat} {value : ExplicitCastPlan sourceId castId sourceType fieldType}
    {sourceNext targetNext : Code .impure} {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv} {sourceState targetState sourceSetState : State}
    {context : ExplicitValueContext} {sourceObject targetObject : Value}
    {sourceResult targetResult : ExecResult (model primitives.withConcreteBoxing)}
    (hvalue : ExplicitCastPlan.Simulation primitives value sourceState targetState context)
    (hsourceObject : sourceState.read objectId = some sourceObject)
    (htargetObject : hvalue.targetFinal.read objectId = some targetObject)
    (hobject :
      ExplicitValueRelation primitives.byteOrder hvalue.targetFinal hvalue.post.embedding
        ImpureType.tobject sourceObject targetObject)
    (resources :
      ExplicitMutationResources primitives.byteOrder sourceState hvalue.targetFinal
        hvalue.post.embedding hvalue.finalContext sourceObject targetObject)
    (hsourceSet :
      (model primitives.withConcreteBoxing).scalarSet sourceObject index offset
        hvalue.sourceValue fieldType sourceState sourceSetState)
    (hnext :
      ∀ {targetSetState : State},
        ExplicitStateRelation primitives sourceSetState targetSetState hvalue.finalContext →
        Nonempty
          (ExplicitCodePlan.Simulation primitives nextPlan sourceJoins targetJoins
            sourceSetState targetSetState hvalue.finalContext sourceResult targetResult)) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives
        (.scalarSet (objectId := objectId) (index := index) (offset := offset) value nextPlan)
        sourceJoins targetJoins sourceState targetState context sourceResult targetResult) :=
  hvalue.afterWrite_nonempty hsourceSet.preserves_read
    (concreteScalarSet_simulation hvalue.post.sourceHeapBelowNext hvalue.post.sourceHeapClosed
      hvalue.post.targetWellFormed hvalue.post.heapCorrespondence hobject hvalue.valueRelation
      resources hsourceSet)
    hnext fun htargetSet hpost hnextSimulation =>
      .scalarSet (setContext := hvalue.finalContext) hvalue hsourceObject htargetObject
        hsourceSet htargetSet hpost hnextSimulation

end LeanCodegenTest.Passes.BoxingWrite
