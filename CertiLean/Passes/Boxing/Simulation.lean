/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Fields

import all Lean.Compiler.LCNF.Basic

/-!
# Simulation certificates for explicit boxing

The invariant and the certificates of the recursive proof that `explicitBoxing` preserves
the behavior of impure LCNF code. `ExplicitStateRelation` relates a source and a target
state through an address embedding, kept as data because target-only boxing allocations
enlarge the target heap: the source heap is closed and below `next`, the target is well
formed for `RuntimeLimits.lean64`, the values bound in the logical-value context point below
the source frontier, are case-typed and are related, and the two heaps correspond.

`ExplicitLetPlan.Simulation` pairs one source `let` evaluation with the evaluation of its
transformed target let plan and the invariant afterwards. `ExplicitCastPlan.Simulation`
covers a generated cast, which runs only on the target.

`ExplicitCodePlan.Simulation` is the recursive certificate for an `ExplicitCodePlan`, with
cases for `let`, join points, jumps, `cases`, return, unreachable code and the `USize` and
scalar writes. `ExplicitCastPlan.Simulation.afterWrite_nonempty` builds the write cases from
a concrete write simulation (`concreteUSizeSet_simulation`, `concreteScalarSet_simulation`).
From a certificate,
`ExplicitCodePlan.Simulation.toSourceExec` and `ExplicitCodePlan.Simulation.toTargetExec`
extract the source and target `Exec` derivations, and
`ExplicitCodePlan.Simulation.resultsRelated` shows that the two results satisfy
`ExplicitExecResultsRelated`: both return, with values related at the target type, or both
are unreachable, and in either case the final states satisfy `ExplicitStateRelation`.
`Passes.Boxing.Preservation` builds these certificates, and `Passes.ElimDead.Trace` states
its refinement for dead-local elimination in terms of `ExplicitExecResultsRelated`.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/--
The complete source-to-target state invariant threaded through the recursive
`explicitBoxing` proof.

The embedding is data because target-only boxing allocations may enlarge the
target heap. All remaining fields are kernel-checked propositions about the
two concrete runtime states.
-/
structure ExplicitStateRelation
    (primitives : Primitives)
    (source target : State)
    (context : ExplicitValueContext) where
  embedding : AddressEmbedding source.next target.next
  sourceHeapBelowNext : source.HeapBelowNext
  sourceHeapClosed : source.HeapClosed
  targetWellFormed : target.WellFormed RuntimeLimits.lean64
  sourceValuesBelow :
    ExplicitValueContext.SourceBelow source context
  sourceCaseTyping :
    ExplicitValueContext.SourceCaseTyped source context
  relatedValues :
    source.RelatedValues primitives.byteOrder
      target embedding context
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      source target embedding

/--
One source let evaluation and the complete transformed target let plan reach
states satisfying the recursive invariant.
-/
structure ExplicitLetPlan.Simulation
    (primitives : Primitives)
    {sourceDecl : LetDecl .impure}
    (plan : ExplicitLetPlan sourceDecl)
    (source target : State)
    (context : ExplicitValueContext) where
  sourceFinal : State
  targetFinal : State
  sourceValue : Value
  targetValue : Value
  finalContext : ExplicitValueContext
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceDecl.type sourceDecl.value
      sourceFinal sourceValue
  targetEvaluation :
    ExplicitLetPlan.Evaluation primitives plan
      target targetFinal targetValue
  post :
    ExplicitStateRelation primitives
      (sourceFinal.write sourceDecl.fvarId sourceValue)
      targetFinal finalContext

/--
A generated cast evaluates only on the target, while the unchanged source
value and the target output remain related.
-/
structure ExplicitCastPlan.Simulation
    (primitives : Primitives)
    {sourceId castId : FVarId}
    {sourceType targetType : Expr}
    (plan :
      ExplicitCastPlan sourceId castId sourceType targetType)
    (source target : State)
    (context : ExplicitValueContext) where
  sourceValue : Value
  targetFinal : State
  targetValue : Value
  finalContext : ExplicitValueContext
  sourceRead : source.read sourceId = some sourceValue
  targetEvaluation :
    ExplicitCastPlan.Evaluation primitives.byteOrder
      plan target targetFinal targetValue
  post :
    ExplicitStateRelation primitives source targetFinal finalContext
  valueRelation :
    ExplicitValueRelation primitives.byteOrder
      targetFinal post.embedding targetType
      sourceValue targetValue

/--
The final observable result of source and target execution is related.

Returned values use the result representation selected by the
recursive plan. Unreachable executions still carry the complete final-state
invariant.
-/
inductive ExplicitExecResultRelation
    (primitives : Primitives) :
    ExecResult (model primitives.withConcreteBoxing) →
      ExecResult (model primitives.withConcreteBoxing) → Type where
  | returned
      (targetType : Expr)
      (context : ExplicitValueContext)
      (post :
        ExplicitStateRelation primitives source target context)
      (hvalue :
        ExplicitValueRelation primitives.byteOrder
          target post.embedding targetType
          sourceValue targetValue) :
      ExplicitExecResultRelation primitives
        (.returned sourceValue source)
        (.returned targetValue target)
  | unreachable
      (context : ExplicitValueContext)
      (post :
        ExplicitStateRelation primitives source target context) :
      ExplicitExecResultRelation primitives
        (.unreachable source)
        (.unreachable target)

/--
Recursive source-to-target execution certificate for the real
`ExplicitCodePlan`.

Every constructor contains both the source semantic step and the transformed
target step. Recursive premises carry the possibly enlarged address embedding
and the updated logical-value context.
-/
inductive ExplicitCodePlan.Simulation
    (primitives : Primitives) :
    {source target : Code .impure} →
      ExplicitCodePlan source target →
      JoinEnv → JoinEnv →
      State → State → ExplicitValueContext →
      ExecResult (model primitives.withConcreteBoxing) →
      ExecResult (model primitives.withConcreteBoxing) → Type where
  | letDecl
      {sourceDecl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {letPlan : ExplicitLetPlan sourceDecl}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hlet :
        ExplicitLetPlan.Simulation primitives
          letPlan sourceState targetState context)
      (hnext :
        Simulation primitives nextPlan
          sourceJoins targetJoins
          (hlet.sourceFinal.write
            sourceDecl.fvarId hlet.sourceValue)
          hlet.targetFinal hlet.finalContext
          sourceResult targetResult) :
      Simulation primitives
        (.letDecl
          (sourceDecl := sourceDecl)
          letPlan nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | joinPoint
      {sourceBody targetBody sourceNext targetNext : Code .impure}
      {joinId : FVarId}
      {binderName : Name}
      {params : Array (Param .impure)}
      {sourceType targetType : Expr}
      {bodyPlan : ExplicitCodePlan sourceBody targetBody}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hnext :
        Simulation primitives nextPlan
          (sourceJoins.insert <|
            .mk joinId binderName params sourceType sourceBody)
          (targetJoins.insert <|
            .mk joinId binderName params targetType targetBody)
          sourceState targetState context
          sourceResult targetResult) :
      Simulation primitives
        (.joinPoint
          (joinId := joinId)
          (binderName := binderName)
          (params := params)
          (sourceType := sourceType)
          (targetType := targetType)
          bodyPlan nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | jump
      {joinId : FVarId}
      {arguments : ExplicitArgsPlan}
      {sourceJoins targetJoins : JoinEnv}
      {sourceDecl targetDecl : FunDecl .impure}
      {bodyPlan :
        ExplicitCodePlan sourceDecl.value targetDecl.value}
      {sourceState targetState argumentTarget
        sourceBodyState targetBodyState : State}
      {context argumentContext bodyContext : ExplicitValueContext}
      {sourceValues targetValues : List Value}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hsourceJoin :
        sourceJoins joinId = some sourceDecl)
      (htargetJoin :
        targetJoins joinId = some targetDecl)
      (hparams :
        sourceDecl.params = targetDecl.params)
      (hsourceArguments :
        EvalArgs (model primitives.withConcreteBoxing)
          sourceState arguments.sourceArgs sourceValues)
      (htargetArgumentsPlan :
        ExplicitArgsPlan.Evaluation primitives.byteOrder
          arguments targetState argumentTarget)
      (htargetArguments :
        EvalArgs (model primitives.withConcreteBoxing)
          argumentTarget arguments.outputArgs targetValues)
      (hargumentsPost :
        ExplicitStateRelation primitives
          sourceState argumentTarget argumentContext)
      (hsourceBind :
        bindParams (model primitives.withConcreteBoxing)
          sourceDecl.params.toList sourceValues sourceState =
            some sourceBodyState)
      (htargetBind :
        bindParams (model primitives.withConcreteBoxing)
          targetDecl.params.toList targetValues argumentTarget =
            some targetBodyState)
      (hbodyPost :
        ExplicitStateRelation primitives
          sourceBodyState targetBodyState bodyContext)
      (hbody :
        Simulation primitives bodyPlan
          sourceJoins targetJoins
          sourceBodyState targetBodyState bodyContext
          sourceResult targetResult) :
      Simulation primitives
        (.jump (joinId := joinId) arguments)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | cases
      {typeName : Name}
      {sourceResultType targetResultType : Expr}
      {sourceDiscr castDiscr : FVarId}
      {sourceDiscrType targetDiscrType : Expr}
      {sourceAlts targetAlts : List (Alt .impure)}
      {discriminator :
        ExplicitCastPlan sourceDiscr castDiscr
          sourceDiscrType targetDiscrType}
      {altsPlan : ExplicitAltsPlan sourceAlts targetAlts}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      {sourceDiscrValue targetDiscrValue : Value}
      {tag : Nat}
      {sourceBody targetBody : Code .impure}
      {bodyPlan : ExplicitCodePlan sourceBody targetBody}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hdiscriminator :
        ExplicitCastPlan.Simulation primitives
          discriminator sourceState targetState context)
      (hsourceTag :
        (model primitives.withConcreteBoxing).tag
          sourceDiscrValue sourceState = some tag)
      (hsourceValue :
        hdiscriminator.sourceValue = sourceDiscrValue)
      (htargetTag :
        (model primitives.withConcreteBoxing).tag
          targetDiscrValue hdiscriminator.targetFinal = some tag)
      (htargetValue :
        hdiscriminator.targetValue = targetDiscrValue)
      (hsourceSelect :
        selectAlt? tag sourceAlts = some sourceBody)
      (htargetSelect :
        selectAlt? tag targetAlts = some targetBody)
      (hbody :
        Simulation primitives bodyPlan
          sourceJoins targetJoins
          sourceState hdiscriminator.targetFinal
          hdiscriminator.finalContext
          sourceResult targetResult) :
      Simulation primitives
        (.cases
          (typeName := typeName)
          (sourceResultType := sourceResultType)
          (targetResultType := targetResultType)
          (sourceDiscr := sourceDiscr)
          (castDiscr := castDiscr)
          (sourceDiscrType := sourceDiscrType)
          (targetDiscrType := targetDiscrType)
          (sourceAlts := sourceAlts)
          (targetAlts := targetAlts)
          discriminator altsPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | return
      (hvalue :
        ExplicitCastPlan.Simulation primitives
          value sourceState targetState context) :
      Simulation primitives
        (.return value)
        sourceJoins targetJoins
        sourceState targetState context
        (.returned hvalue.sourceValue sourceState)
        (.returned hvalue.targetValue hvalue.targetFinal)
  | unreachable
      (hstate :
        ExplicitStateRelation primitives
          sourceState targetState context) :
      Simulation primitives
        (.unreachable
          (sourceType := sourceType)
          (targetType := targetType))
        sourceJoins targetJoins
        sourceState targetState context
        (.unreachable sourceState)
        (.unreachable targetState)
  | usizeSet
      {sourceId castId objectId : FVarId}
      {sourceType : Expr}
      {index : Nat}
      {sourceNext targetNext : Code .impure}
      {value :
        ExplicitCastPlan sourceId castId
          sourceType ImpureType.usize}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState sourceSetState targetSetState : State}
      {context castContext setContext : ExplicitValueContext}
      {sourceObject targetObject : Value}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hvalue :
        ExplicitCastPlan.Simulation primitives
          value sourceState targetState context)
      (hsourceObject :
        sourceState.read objectId = some sourceObject)
      (htargetObject :
        hvalue.targetFinal.read objectId = some targetObject)
      (hsourceSet :
        (model primitives.withConcreteBoxing).usizeSet
          sourceObject index hvalue.sourceValue
          sourceState sourceSetState)
      (htargetSet :
        (model primitives.withConcreteBoxing).usizeSet
          targetObject index hvalue.targetValue
          hvalue.targetFinal targetSetState)
      (hsetPost :
        ExplicitStateRelation primitives
          sourceSetState targetSetState setContext)
      (hnext :
        Simulation primitives nextPlan
          sourceJoins targetJoins
          sourceSetState targetSetState setContext
          sourceResult targetResult) :
      Simulation primitives
        (.usizeSet
          (objectId := objectId)
          (index := index)
          value nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | scalarSet
      {sourceId castId objectId : FVarId}
      {sourceType fieldType : Expr}
      {index offset : Nat}
      {sourceNext targetNext : Code .impure}
      {value :
        ExplicitCastPlan sourceId castId sourceType fieldType}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState sourceSetState targetSetState : State}
      {context setContext : ExplicitValueContext}
      {sourceObject targetObject : Value}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hvalue :
        ExplicitCastPlan.Simulation primitives
          value sourceState targetState context)
      (hsourceObject :
        sourceState.read objectId = some sourceObject)
      (htargetObject :
        hvalue.targetFinal.read objectId = some targetObject)
      (hsourceSet :
        (model primitives.withConcreteBoxing).scalarSet
          sourceObject index offset hvalue.sourceValue fieldType
          sourceState sourceSetState)
      (htargetSet :
        (model primitives.withConcreteBoxing).scalarSet
          targetObject index offset hvalue.targetValue fieldType
          hvalue.targetFinal targetSetState)
      (hsetPost :
        ExplicitStateRelation primitives
          sourceSetState targetSetState setContext)
      (hnext :
        Simulation primitives nextPlan
          sourceJoins targetJoins
          sourceSetState targetSetState setContext
          sourceResult targetResult) :
      Simulation primitives
        (.scalarSet
          (objectId := objectId)
          (index := index)
          (offset := offset)
          value nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult

/--
The explicit state relation after a source write that keeps every source local
(`hreads`), in the final context of a checked generated cast `hvalue`, from the heap and value
facts of the written states that `concreteUSizeSet_simulation` and `concreteScalarSet_simulation`
conclude.
-/
def ExplicitCastPlan.Simulation.writeStateRelation
    {primitives : Primitives} {sourceId castId : FVarId} {sourceType fieldType : Expr}
    {value : ExplicitCastPlan sourceId castId sourceType fieldType}
    {sourceState targetState sourceSetState targetSetState : State}
    {context : ExplicitValueContext}
    (hvalue : ExplicitCastPlan.Simulation primitives value sourceState targetState context)
    (hreads : ∀ fvarId, sourceSetState.read fvarId = sourceState.read fvarId)
    (finalEmbedding : AddressEmbedding sourceSetState.next targetSetState.next)
    (hsourceBelow : sourceSetState.HeapBelowNext) (hsourceClosed : sourceSetState.HeapClosed)
    (htargetWellFormed : targetSetState.WellFormed RuntimeLimits.lean64)
    (hsourceValues : ExplicitValueContext.SourceBelow sourceSetState hvalue.finalContext)
    (hrelated :
      sourceSetState.RelatedValues primitives.byteOrder targetSetState finalEmbedding
        hvalue.finalContext)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder sourceSetState targetSetState
        finalEmbedding) :
    ExplicitStateRelation primitives sourceSetState targetSetState hvalue.finalContext where
  embedding := finalEmbedding
  sourceHeapBelowNext := hsourceBelow
  sourceHeapClosed := hsourceClosed
  targetWellFormed := htargetWellFormed
  sourceValuesBelow := hsourceValues
  sourceCaseTyping :=
    hvalue.post.sourceCaseTyping.of_reads_eq fun binding _ => hreads binding.sourceId
  relatedValues := hrelated
  heapCorrespondence := hcorrespondence

/--
A checked generated cast followed by a source write that keeps every source local (`hreads`)
enters the recursive simulation of `plan`, when the concrete simulation of the write (`write`)
gives a target write `targetWrite` from the final target state of the cast with the heap and
value facts of the written states, the next plan simulates from every related written state
(`hnext`), and a target write, the related written states and the simulation of the next plan
give the simulation of `plan` (`simulation`, a constructor of `ExplicitCodePlan.Simulation`).
-/
theorem ExplicitCastPlan.Simulation.afterWrite_nonempty
    {primitives : Primitives} {sourceId castId : FVarId} {sourceType fieldType : Expr}
    {value : ExplicitCastPlan sourceId castId sourceType fieldType}
    {source target sourceNext targetNext : Code .impure} {plan : ExplicitCodePlan source target}
    {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv} {sourceState targetState sourceSetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult : ExecResult (model primitives.withConcreteBoxing)}
    {targetWrite : State → Prop}
    (hvalue : ExplicitCastPlan.Simulation primitives value sourceState targetState context)
    (hreads : ∀ fvarId, sourceSetState.read fvarId = sourceState.read fvarId)
    (write :
      ∃ targetSetState,
        ∃ finalEmbedding : AddressEmbedding sourceSetState.next targetSetState.next,
          targetWrite targetSetState ∧ sourceSetState.HeapBelowNext ∧
          sourceSetState.HeapClosed ∧ targetSetState.WellFormed RuntimeLimits.lean64 ∧
          ExplicitValueContext.SourceBelow sourceSetState hvalue.finalContext ∧
          sourceSetState.RelatedValues primitives.byteOrder targetSetState finalEmbedding
            hvalue.finalContext ∧
          ExplicitHeapCorrespondence primitives.byteOrder sourceSetState targetSetState
            finalEmbedding)
    (hnext :
      ∀ {targetSetState : State},
        ExplicitStateRelation primitives sourceSetState targetSetState hvalue.finalContext →
        Nonempty
          (ExplicitCodePlan.Simulation primitives nextPlan sourceJoins targetJoins
            sourceSetState targetSetState hvalue.finalContext sourceResult targetResult))
    (simulation :
      ∀ {targetSetState : State}, targetWrite targetSetState →
        ExplicitStateRelation primitives sourceSetState targetSetState hvalue.finalContext →
        ExplicitCodePlan.Simulation primitives nextPlan sourceJoins targetJoins
          sourceSetState targetSetState hvalue.finalContext sourceResult targetResult →
        ExplicitCodePlan.Simulation primitives plan sourceJoins targetJoins sourceState
          targetState context sourceResult targetResult) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives plan sourceJoins targetJoins sourceState
        targetState context sourceResult targetResult) := by
  obtain ⟨targetSetState, finalEmbedding, htargetSet, hsourceBelow, hsourceClosed,
      htargetWellFormed, hsourceValues, hrelated, hcorrespondence⟩ := write
  let hpost := hvalue.writeStateRelation hreads finalEmbedding hsourceBelow hsourceClosed
    htargetWellFormed hsourceValues hrelated hcorrespondence
  obtain ⟨hnextSimulation⟩ := hnext hpost
  exact ⟨simulation htargetSet hpost hnextSimulation⟩

/-- A simulation derivation for `plan` contains a source execution: `source` executes to `sourceResult` from
`sourceState` under `sourceJoins`. -/
theorem ExplicitCodePlan.Simulation.toSourceExec
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsimulation :
      ExplicitCodePlan.Simulation primitives plan
        sourceJoins targetJoins sourceState targetState context
        sourceResult targetResult) :
    Exec (model primitives.withConcreteBoxing)
      sourceJoins sourceState source sourceResult := by
  induction hsimulation with
  | letDecl hlet _ ih =>
      exact .letStep hlet.sourceEvaluation ih
  | joinPoint _ ih =>
      exact .joinPoint ih
  | jump hsourceJoin _ _ hsourceArguments _ _ _
      hsourceBind _ _ _ ih =>
      exact .jump hsourceJoin hsourceArguments hsourceBind ih
  | cases hdiscriminator hsourceTag hsourceValue _ _
      hsourceSelect _ _ ih =>
      cases hsourceValue
      exact .cases hdiscriminator.sourceRead
        hsourceTag hsourceSelect ih
  | «return» hvalue =>
      exact .return hvalue.sourceRead
  | unreachable _ =>
      exact .unreachable
  | usizeSet hvalue hsourceObject _ hsourceSet _ _ _ ih =>
      exact .usizeSet hsourceObject hvalue.sourceRead
        hsourceSet ih
  | scalarSet hvalue hsourceObject _ hsourceSet _ _ _ ih =>
      exact .scalarSet hsourceObject hvalue.sourceRead
        hsourceSet ih

/-- A simulation derivation for `plan` contains a target execution: `target` executes to `targetResult` from
`targetState` under `targetJoins`. -/
theorem ExplicitCodePlan.Simulation.toTargetExec
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsimulation :
      ExplicitCodePlan.Simulation primitives plan
        sourceJoins targetJoins sourceState targetState context
        sourceResult targetResult) :
    Exec (model primitives.withConcreteBoxing)
      targetJoins targetState target targetResult := by
  induction hsimulation with
  | letDecl hlet _ ih =>
      exact hlet.targetEvaluation.toExec ih
  | joinPoint _ ih =>
      exact .joinPoint ih
  | jump _ htargetJoin hparams _ htargetArgumentsPlan
      htargetArguments _ _ htargetBind _ _ ih =>
      exact htargetArgumentsPlan.toJumpExec
        htargetJoin htargetArguments
        (by simpa [hparams] using htargetBind) ih
  | cases hdiscriminator _ _ htargetTag htargetValue
      _ htargetSelect _ ih =>
      cases htargetValue
      exact hdiscriminator.targetEvaluation.toExec
        (.cases hdiscriminator.targetEvaluation.output_read
          htargetTag htargetSelect ih)
  | «return» hvalue =>
      exact hvalue.targetEvaluation.toReturnExec
  | unreachable _ =>
      exact .unreachable
  | usizeSet hvalue _ htargetObject _ htargetSet _ _ ih =>
      exact hvalue.targetEvaluation.toExec
        (.usizeSet htargetObject hvalue.targetEvaluation.output_read htargetSet ih)
  | scalarSet hvalue _ htargetObject _ htargetSet _ _ ih =>
      exact hvalue.targetEvaluation.toExec
        (.scalarSet htargetObject hvalue.targetEvaluation.output_read htargetSet ih)

/-- A source and a target execution result are related by some `ExplicitExecResultRelation` derivation. -/
def ExplicitExecResultsRelated
    (primitives : Primitives)
    (sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)) : Prop :=
  Nonempty
    (ExplicitExecResultRelation primitives
      sourceResult targetResult)

/-- The source and target results of a simulation derivation for `plan` are related (`ExplicitExecResultsRelated`). -/
theorem ExplicitCodePlan.Simulation.resultsRelated
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsimulation :
      ExplicitCodePlan.Simulation primitives plan
        sourceJoins targetJoins sourceState targetState context
        sourceResult targetResult) :
    ExplicitExecResultsRelated primitives
      sourceResult targetResult := by
  induction hsimulation with
  | letDecl _ _ ih =>
      exact ih
  | joinPoint _ ih =>
      exact ih
  | jump _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ih
  | cases _ _ _ _ _ _ _ _ ih =>
      exact ih
  | «return» hvalue =>
      exact ⟨.returned _ _ hvalue.post hvalue.valueRelation⟩
  | unreachable hstate =>
      exact ⟨.unreachable _ hstate⟩
  | usizeSet _ _ _ _ _ _ _ ih | scalarSet _ _ _ _ _ _ _ ih =>
      exact ih

end Runtime

end CertiLean
