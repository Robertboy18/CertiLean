/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Context

/-!
# Explicit boxing of calls and applications

Simulation of the call-shaped let values under explicit boxing. For each primitive the
module states a named refinement contract, which a later verification of function
bodies, foreign calls and linking must discharge: `ExplicitCallRefinement` for full
calls, `ExplicitPartialApplyRefinement` for partial applications (which may switch to a
boxed wrapper and box captured scalars), and `ExplicitClosureApplyRefinement` for
closure applications.

`ExplicitDirectLetSimulation` is the checked simulation package of a let whose result
plan is `.direct`, and `ExplicitDirectLetSimulation.of_step` is its one construction: the
generated argument casts, the paired primitive step and the invariant every contract
returns give the package once the result local is written. The full-call,
partial-application and object-result closure-application packages are that structure at
their let values (the closure package also records that the target result is an object);
`fullApplyDirectSimulation_exists`, `partialApplySimulation_exists` and
`closureApplyDirectSimulation_exists` derive them from call-ready or constructor-ready
arguments and the contract. Both closure branches share the primitive step
`closureApplyStep_exists`, and the scalar-result branch
`closureApplyScalarSimulation_exists` adds the auxiliary result and its concrete unbox.
`evalLet_fullApply_data`, `evalLet_partialApply_data` and `evalLet_closureApply_data` invert
real full-call, partial-application and closure-application evaluations. The reuse
package of `CertiLean.Passes.Boxing.Lets` is the same structure at `.reuse`.
-/

@[expose] public section

namespace CertiLean

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Named refinement contract for the external full-call primitive.

This is the exact boundary that a later verification of function bodies,
foreign calls, and linking must discharge. It relates real source and target
call derivations and returns every invariant needed by the following
code.
-/
structure ExplicitCallRefinement (primitives : Primitives) : Prop where
  simulate :
    ∀ {functionName : Name}
      {source target sourceCallState : State}
      {embedding : AddressEmbedding source.next target.next}
      {context : ExplicitValueContext}
      {targetTypes : List Expr}
      {sourceValues targetValues : List Value}
      {sourceResult : Value}
      {targetResultType : Expr},
      source.RelatedValues primitives.byteOrder target embedding context →
      source.HeapBelowNext →
      source.HeapClosed →
      target.WellFormed RuntimeLimits.lean64 →
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding →
      ValuesReferenceBelow source.next sourceValues →
      ExplicitCallValuesRelation primitives.byteOrder target embedding
        targetTypes sourceValues targetValues →
      primitives.call functionName sourceValues
        source sourceCallState sourceResult →
      ∃ targetCallState targetResult,
        ∃ finalEmbedding :
            AddressEmbedding sourceCallState.next targetCallState.next,
          primitives.call functionName targetValues
            target targetCallState targetResult ∧
          sourceCallState.HeapBelowNext ∧
          sourceCallState.HeapClosed ∧
          targetCallState.WellFormed RuntimeLimits.lean64 ∧
          sourceCallState.RelatedValues primitives.byteOrder
            targetCallState finalEmbedding context ∧
          ExplicitHeapCorrespondence primitives.byteOrder
            sourceCallState targetCallState finalEmbedding ∧
          ExplicitValueRelation primitives.byteOrder
            targetCallState finalEmbedding targetResultType
            sourceResult targetResult

/-- Invert a real full-call evaluation. -/
theorem evalLet_fullApply_data
    (hevaluation :
      EvalLet runtime state resultType
        (.fap functionName arguments)
        finalState result) :
    ∃ values,
      EvalArgs runtime state arguments.toList values ∧
      runtime.call functionName values
        state finalState result := by
  cases hevaluation with
  | fullApply harguments hcall =>
      exact ⟨_, harguments, hcall⟩


/--
Checked source-to-target simulation of a let whose result plan is `.direct`.

The target runs the generated argument casts of `arguments` from `target` to
`argumentTarget` and evaluates `targetValue`, the source evaluates `sourceValue`, and both
write the result local `resultId`. Afterwards both heaps keep their invariants, the two
results are related at `targetType`, and the values of `finalContext` with the result
binding in front are related. The full-call, partial-application, object-result
closure-application and reuse packages are this structure at their let values.
-/
structure ExplicitDirectLetSimulation
    (primitives : Primitives)
    (source target argumentTarget sourceFinal targetFinal : State)
    (embedding : AddressEmbedding source.next target.next)
    (argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next)
    (finalEmbedding :
      AddressEmbedding sourceFinal.next targetFinal.next)
    (arguments : ExplicitArgsPlan)
    (sourceValue targetValue : LetValue .impure)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context finalContext : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop where
  argumentEvaluation :
    ExplicitArgsPlan.Evaluation primitives.byteOrder arguments
      target argumentTarget
  argumentEmbeddingExtends :
    embedding.Extends argumentEmbedding
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceType sourceValue sourceFinal sourceResult
  targetEvaluation :
    ExplicitResultPlan.Evaluation primitives
      {
        fvarId := resultId
        binderName := binderName
        type := targetType
        value := targetValue
      }
      .direct
      argumentTarget
      (targetFinal.write resultId targetResult)
      targetResult
  sourceHeapBelowNext :
    (sourceFinal.write resultId sourceResult).HeapBelowNext
  sourceHeapClosed :
    (sourceFinal.write resultId sourceResult).HeapClosed
  targetWellFormed :
    (targetFinal.write resultId targetResult).WellFormed
      RuntimeLimits.lean64
  relatedValues :
    (sourceFinal.write resultId sourceResult).RelatedValues
      primitives.byteOrder
      (targetFinal.write resultId targetResult)
      finalEmbedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: finalContext)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (sourceFinal.write resultId sourceResult)
      (targetFinal.write resultId targetResult)
      finalEmbedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (targetFinal.write resultId targetResult)
      finalEmbedding targetType sourceResult targetResult

/--
The direct-result construction shared by the call-shaped lets. From the generated argument
casts of `arguments` (`hargumentEvaluation`, `hargumentExtends`), the source evaluation of
`sourceValue`, a target evaluation of `targetValue` from `argumentTarget`
(`htargetStep`) and the invariant at the end of the primitive step (`hpost`, in the form
every named primitive refinement returns it), writing the result local gives
`ExplicitDirectLetSimulation`.
-/
theorem ExplicitDirectLetSimulation.of_step
    {primitives : Primitives}
    {source target argumentTarget sourceFinal targetFinal : State}
    {embedding : AddressEmbedding source.next target.next}
    {argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next}
    {finalEmbedding :
      AddressEmbedding sourceFinal.next targetFinal.next}
    {arguments : ExplicitArgsPlan}
    {sourceValue targetValue : LetValue .impure}
    {sourceType targetType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {context finalContext : ExplicitValueContext}
    {sourceResult targetResult : Value}
    (hargumentEvaluation :
      ExplicitArgsPlan.Evaluation primitives.byteOrder arguments
        target argumentTarget)
    (hargumentExtends : embedding.Extends argumentEmbedding)
    (hfreshResult :
      ExplicitValueContext.FreshFor finalContext resultId resultId)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType sourceValue sourceFinal sourceResult)
    (htargetStep :
      EvalLet (model primitives.withConcreteBoxing)
        argumentTarget targetType targetValue targetFinal targetResult)
    (hpost :
      sourceFinal.HeapBelowNext ∧
      sourceFinal.HeapClosed ∧
      targetFinal.WellFormed RuntimeLimits.lean64 ∧
      sourceFinal.RelatedValues primitives.byteOrder
        targetFinal finalEmbedding finalContext ∧
      ExplicitHeapCorrespondence primitives.byteOrder
        sourceFinal targetFinal finalEmbedding ∧
      ExplicitValueRelation primitives.byteOrder
        targetFinal finalEmbedding targetType
        sourceResult targetResult) :
    ExplicitDirectLetSimulation primitives
      source target argumentTarget sourceFinal targetFinal
      embedding argumentEmbedding finalEmbedding
      arguments sourceValue targetValue sourceType targetType
      resultId binderName context finalContext
      sourceResult targetResult := by
  obtain ⟨hbelow, hclosed, htargetFinal, hrelated, hcorrespondence, hresult⟩ :=
    hpost
  exact {
    argumentEvaluation := hargumentEvaluation
    argumentEmbeddingExtends := hargumentExtends
    sourceEvaluation := hsourceEvaluation
    targetEvaluation := .direct htargetStep
    sourceHeapBelowNext := hbelow.write resultId sourceResult
    sourceHeapClosed := hclosed.write resultId sourceResult
    targetWellFormed := htargetFinal.write resultId targetResult
    relatedValues :=
      hrelated.writePair (sourceType := sourceType) hfreshResult hresult
    heapCorrespondence :=
      hcorrespondence.writePair resultId resultId sourceResult targetResult
    resultRelation := hresult.writeTarget resultId targetResult
  }

/--
Checked source-to-target simulation of the direct full-call result shape.

The target executes all generated argument casts before the call. The named
call refinement supplies the paired target call and post-call correspondence;
the ordinary direct result plan then writes the result local. It is
`ExplicitDirectLetSimulation` at the full application of `functionName`.
-/
abbrev ExplicitFullApplyDirectSimulation
    (primitives : Primitives)
    (source target argumentTarget sourceCallState targetCallState : State)
    (embedding : AddressEmbedding source.next target.next)
    (argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next)
    (finalEmbedding :
      AddressEmbedding sourceCallState.next targetCallState.next)
    (functionName : Name)
    (arguments : ExplicitArgsPlan)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context finalContext : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop :=
  ExplicitDirectLetSimulation primitives
    source target argumentTarget sourceCallState targetCallState
    embedding argumentEmbedding finalEmbedding arguments
    (.fap functionName arguments.sourceArgs.toArray)
    (.fap functionName arguments.outputArgs.toArray)
    sourceType targetType resultId binderName context finalContext
    sourceResult targetResult

/--
Call-ready arguments and the external call refinement simulate the direct
full-application let branch.
-/
theorem ExplicitArgsPlan.CallReady.fullApplyDirectSimulation_exists
    {primitives : Primitives}
    {source target sourceCallState : State}
    {embedding : AddressEmbedding source.next target.next}
    {arguments : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {functionName : Name}
    {sourceType targetType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {sourceResult : Value}
    (hargumentsReady :
      ExplicitArgsPlan.CallReady source arguments
        context finalContext)
    (hfreshArguments :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hfreshResult :
      ExplicitValueContext.FreshFor finalContext resultId resultId)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.fap functionName arguments.sourceArgs.toArray)
        sourceCallState sourceResult)
    (hrefinement :
      ExplicitCallRefinement primitives) :
    ∃ argumentTarget : State,
      ∃ argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next,
      ∃ targetCallState : State,
      ∃ targetResult : Value,
      ∃ finalEmbedding :
          AddressEmbedding sourceCallState.next targetCallState.next,
        ExplicitFullApplyDirectSimulation primitives
          source target argumentTarget sourceCallState targetCallState
          embedding argumentEmbedding finalEmbedding
          functionName arguments sourceType targetType
          resultId binderName context finalContext
          sourceResult targetResult := by
  obtain ⟨sourceValues, hsourceArguments, hsourceCall⟩ :=
    evalLet_fullApply_data hsourceEvaluation
  obtain
      ⟨argumentTarget, argumentEmbedding,
        sourceValues', targetValues, hargumentEvaluation,
        hargumentExtends, hargumentTarget, hargumentRelated,
        hargumentCorrespondence, hsourceArguments',
        htargetArguments, hsourceValues, hvalues⟩ :=
    hargumentsReady.evaluation_exists
      hfreshArguments htarget hrelated hcorrespondence
  cases EvalArgs.values_eq hsourceArguments' hsourceArguments
  obtain ⟨targetCallState, targetResult, finalEmbedding, htargetCall, hpost⟩ :=
    hrefinement.simulate
      (targetResultType := targetType)
      hargumentRelated
      hsourceBelow hsourceClosed hargumentTarget
      hargumentCorrespondence hsourceValues hvalues hsourceCall
  exact
    ⟨argumentTarget, argumentEmbedding,
      targetCallState, targetResult, finalEmbedding,
      ExplicitDirectLetSimulation.of_step hargumentEvaluation
        hargumentExtends hfreshResult hsourceEvaluation
        (.fullApply htargetArguments htargetCall) hpost⟩

/-- Invert a real partial-application evaluation. -/
theorem evalLet_partialApply_data
    (hevaluation :
      EvalLet runtime state resultType
        (.pap functionName arguments)
        finalState result) :
    ∃ values,
      EvalArgs runtime state arguments.toList values ∧
      runtime.partialApply functionName values
        state finalState result := by
  cases hevaluation with
  | partialApply harguments hpartial =>
      exact ⟨_, harguments, hpartial⟩


/--
Named refinement contract for the partial-application primitive.

The pass may replace the function name by its boxed wrapper and
boxes every captured scalar argument. This contract relates those two real
primitive steps while leaving wrapper generation and linking as an explicit
later obligation.
-/
structure ExplicitPartialApplyRefinement
    (primitives : Primitives) : Prop where
  simulate :
    ∀ {sourceFunction targetFunction : Name}
      {source target sourceClosureState : State}
      {embedding : AddressEmbedding source.next target.next}
      {context : ExplicitValueContext}
      {sourceValues targetValues : List Value}
      {sourceResult : Value}
      {targetResultType : Expr},
      source.RelatedValues primitives.byteOrder target embedding context →
      source.HeapBelowNext →
      source.HeapClosed →
      target.WellFormed RuntimeLimits.lean64 →
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding →
      ValuesReferenceBelow source.next sourceValues →
      ExplicitObjectValuesRelation primitives.byteOrder target embedding
        sourceValues targetValues →
      primitives.partialApply sourceFunction sourceValues
        source sourceClosureState sourceResult →
      ∃ targetClosureState targetResult,
        ∃ finalEmbedding :
            AddressEmbedding
              sourceClosureState.next targetClosureState.next,
          primitives.partialApply targetFunction targetValues
            target targetClosureState targetResult ∧
          sourceClosureState.HeapBelowNext ∧
          sourceClosureState.HeapClosed ∧
          targetClosureState.WellFormed RuntimeLimits.lean64 ∧
          sourceClosureState.RelatedValues primitives.byteOrder
            targetClosureState finalEmbedding context ∧
          ExplicitHeapCorrespondence primitives.byteOrder
            sourceClosureState targetClosureState finalEmbedding ∧
          ExplicitValueRelation primitives.byteOrder
            targetClosureState finalEmbedding targetResultType
            sourceResult targetResult

/--
Checked simulation package for one partial application: `ExplicitDirectLetSimulation`
at the partial application of `sourceFunction` on the source and of `targetFunction` (the
function or its boxed wrapper) on the target.
-/
abbrev ExplicitPartialApplySimulation
    (primitives : Primitives)
    (source target argumentTarget sourceClosureState
      targetClosureState : State)
    (embedding : AddressEmbedding source.next target.next)
    (argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next)
    (finalEmbedding :
      AddressEmbedding sourceClosureState.next targetClosureState.next)
    (sourceFunction targetFunction : Name)
    (arguments : ExplicitArgsPlan)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context finalContext : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop :=
  ExplicitDirectLetSimulation primitives
    source target argumentTarget sourceClosureState targetClosureState
    embedding argumentEmbedding finalEmbedding arguments
    (.pap sourceFunction arguments.sourceArgs.toArray)
    (.pap targetFunction arguments.outputArgs.toArray)
    sourceType targetType resultId binderName context finalContext
    sourceResult targetResult

/--
Constructor-ready captured arguments and the named primitive refinement
simulate the real partial-application let branch.
-/
theorem ExplicitArgsPlan.ConstructorReady.partialApplySimulation_exists
    {primitives : Primitives}
    {source target sourceClosureState : State}
    {embedding : AddressEmbedding source.next target.next}
    {arguments : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {sourceFunction targetFunction : Name}
    {sourceType targetType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {sourceResult : Value}
    (hargumentsReady :
      ExplicitArgsPlan.ConstructorReady source arguments
        context finalContext)
    (hfreshArguments :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hfreshResult :
      ExplicitValueContext.FreshFor finalContext resultId resultId)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.pap sourceFunction arguments.sourceArgs.toArray)
        sourceClosureState sourceResult)
    (hrefinement :
      ExplicitPartialApplyRefinement primitives) :
    ∃ argumentTarget : State,
      ∃ argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next,
      ∃ targetClosureState : State,
      ∃ targetResult : Value,
      ∃ finalEmbedding :
          AddressEmbedding
            sourceClosureState.next targetClosureState.next,
        ExplicitPartialApplySimulation primitives
          source target argumentTarget sourceClosureState
          targetClosureState embedding argumentEmbedding finalEmbedding
          sourceFunction targetFunction arguments sourceType targetType
          resultId binderName context finalContext
          sourceResult targetResult := by
  obtain ⟨sourceValues, hsourceArguments, hsourcePartial⟩ :=
    evalLet_partialApply_data hsourceEvaluation
  obtain
      ⟨argumentTarget, argumentEmbedding,
        sourceValues', targetValues, hargumentEvaluation,
        hargumentExtends, hargumentTarget, hargumentRelated,
        hargumentCorrespondence, hsourceArguments',
        htargetArguments, hsourceValues, hvalues⟩ :=
    hargumentsReady.evaluation_exists
      hfreshArguments htarget hrelated hcorrespondence
  cases EvalArgs.values_eq hsourceArguments' hsourceArguments
  obtain
      ⟨targetClosureState, targetResult, finalEmbedding,
        htargetPartial, hpost⟩ :=
    hrefinement.simulate
      (targetFunction := targetFunction)
      (targetResultType := targetType)
      hargumentRelated
      hsourceBelow hsourceClosed hargumentTarget
      hargumentCorrespondence hsourceValues hvalues hsourcePartial
  exact
    ⟨argumentTarget, argumentEmbedding,
      targetClosureState, targetResult, finalEmbedding,
      ExplicitDirectLetSimulation.of_step hargumentEvaluation
        hargumentExtends hfreshResult hsourceEvaluation
        (.partialApply htargetArguments htargetPartial) hpost⟩

/-- Invert a real closure-application evaluation. -/
theorem evalLet_closureApply_data
    (hevaluation :
      EvalLet runtime state resultType
        (.fvar closureId arguments)
        finalState result) :
    ∃ closure values,
      runtime.read state closureId = some closure ∧
      EvalArgs runtime state arguments.toList values ∧
      runtime.applyClosure closure values state finalState result := by
  cases hevaluation with
  | closureApply hclosure harguments happly =>
      exact ⟨_, _, hclosure, harguments, happly⟩

/--
Named refinement contract for the closure-application primitive.

The target closure and all target arguments use object representations. The
contract relates the two real primitive steps; generated argument casts and
result correction are proved separately.
-/
structure ExplicitClosureApplyRefinement
    (primitives : Primitives) : Prop where
  simulate :
    ∀ {sourceClosure targetClosure : Value}
      {source target sourceCallState : State}
      {embedding : AddressEmbedding source.next target.next}
      {context : ExplicitValueContext}
      {sourceValues targetValues : List Value}
      {sourceResult : Value}
      {targetResultType : Expr},
      ExplicitValueRelation primitives.byteOrder target embedding
        ImpureType.tobject sourceClosure targetClosure →
      source.RelatedValues primitives.byteOrder target embedding context →
      source.HeapBelowNext →
      source.HeapClosed →
      target.WellFormed RuntimeLimits.lean64 →
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding →
      ValuesReferenceBelow source.next sourceValues →
      ExplicitObjectValuesRelation primitives.byteOrder target embedding
        sourceValues targetValues →
      primitives.applyClosure sourceClosure sourceValues
        source sourceCallState sourceResult →
      ∃ targetCallState targetResult,
        ∃ finalEmbedding :
            AddressEmbedding sourceCallState.next targetCallState.next,
          primitives.applyClosure targetClosure targetValues
            target targetCallState targetResult ∧
          sourceCallState.HeapBelowNext ∧
          sourceCallState.HeapClosed ∧
          targetCallState.WellFormed RuntimeLimits.lean64 ∧
          sourceCallState.RelatedValues primitives.byteOrder
            targetCallState finalEmbedding context ∧
          ExplicitHeapCorrespondence primitives.byteOrder
            sourceCallState targetCallState finalEmbedding ∧
          ExplicitValueRelation primitives.byteOrder
            targetCallState finalEmbedding targetResultType
            sourceResult targetResult

/--
Checked simulation package for a direct-result closure application:
`ExplicitDirectLetSimulation` at the application of the closure `closureId`, together with
the fact that the target result is an object.
-/
structure ExplicitClosureApplyDirectSimulation
    (primitives : Primitives)
    (source target argumentTarget sourceCallState
      targetCallState : State)
    (embedding : AddressEmbedding source.next target.next)
    (argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next)
    (finalEmbedding :
      AddressEmbedding sourceCallState.next targetCallState.next)
    (closureId : FVarId)
    (arguments : ExplicitArgsPlan)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context finalContext : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop extends
    ExplicitDirectLetSimulation primitives
      source target argumentTarget sourceCallState targetCallState
      embedding argumentEmbedding finalEmbedding arguments
      (.fvar closureId arguments.sourceArgs.toArray)
      (.fvar closureId arguments.outputArgs.toArray)
      sourceType targetType resultId binderName context finalContext
      sourceResult targetResult where
  targetResultIsObject : targetResult.IsObject

/--
The primitive step shared by both closure-application branches. Constructor-ready
arguments, the closure binding in `finalContext` and the closure primitive refinement give
the generated argument casts, a target closure application at any result type
`targetResultType`, and the invariant after the step.
-/
theorem ExplicitArgsPlan.ConstructorReady.closureApplyStep_exists
    {primitives : Primitives}
    {source target sourceCallState : State}
    {embedding : AddressEmbedding source.next target.next}
    {arguments : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {closureId : FVarId}
    {sourceType targetResultType : Expr}
    {sourceResult : Value}
    (hargumentsReady :
      ExplicitArgsPlan.ConstructorReady source arguments
        context finalContext)
    (hfreshArguments :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hclosureBinding :
      ({
        sourceId := closureId
        targetId := closureId
        targetType := ImpureType.tobject
      } : ExplicitValueBinding) ∈ finalContext)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.fvar closureId arguments.sourceArgs.toArray)
        sourceCallState sourceResult)
    (hrefinement :
      ExplicitClosureApplyRefinement primitives) :
    ∃ argumentTarget : State,
      ∃ argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next,
      ∃ targetCallState : State,
      ∃ targetResult : Value,
      ∃ finalEmbedding :
          AddressEmbedding sourceCallState.next targetCallState.next,
        ExplicitArgsPlan.Evaluation primitives.byteOrder arguments
          target argumentTarget ∧
        embedding.Extends argumentEmbedding ∧
        EvalLet (model primitives.withConcreteBoxing)
          argumentTarget targetResultType
          (.fvar closureId arguments.outputArgs.toArray)
          targetCallState targetResult ∧
        sourceCallState.HeapBelowNext ∧
        sourceCallState.HeapClosed ∧
        targetCallState.WellFormed RuntimeLimits.lean64 ∧
        sourceCallState.RelatedValues primitives.byteOrder
          targetCallState finalEmbedding finalContext ∧
        ExplicitHeapCorrespondence primitives.byteOrder
          sourceCallState targetCallState finalEmbedding ∧
        ExplicitValueRelation primitives.byteOrder
          targetCallState finalEmbedding targetResultType
          sourceResult targetResult := by
  obtain
      ⟨sourceClosure, sourceValues, hsourceClosure,
        hsourceArguments, hsourceApply⟩ :=
    evalLet_closureApply_data hsourceEvaluation
  obtain
      ⟨argumentTarget, argumentEmbedding,
        sourceValues', targetValues, hargumentEvaluation,
        hargumentExtends, hargumentTarget, hargumentRelated,
        hargumentCorrespondence, hsourceArguments',
        htargetArguments, hsourceValues, hvalues⟩ :=
    hargumentsReady.evaluation_exists
      hfreshArguments htarget hrelated hcorrespondence
  cases EvalArgs.values_eq hsourceArguments' hsourceArguments
  obtain
      ⟨sourceClosure', targetClosure, hsourceClosure',
        htargetClosure, hclosureRelation⟩ :=
    hargumentRelated _ hclosureBinding
  cases Option.some.inj (hsourceClosure'.symm.trans hsourceClosure)
  obtain ⟨targetCallState, targetResult, finalEmbedding, htargetApply, hpost⟩ :=
    hrefinement.simulate
      (targetResultType := targetResultType)
      hclosureRelation hargumentRelated
      hsourceBelow hsourceClosed hargumentTarget
      hargumentCorrespondence hsourceValues hvalues hsourceApply
  exact
    ⟨argumentTarget, argumentEmbedding,
      targetCallState, targetResult, finalEmbedding,
      hargumentEvaluation, hargumentExtends,
      .closureApply htargetClosure htargetArguments htargetApply, hpost⟩

/--
Constructor-ready arguments and the closure primitive refinement simulate the
non-scalar closure-application branch.
-/
theorem ExplicitArgsPlan.ConstructorReady.closureApplyDirectSimulation_exists
    {primitives : Primitives}
    {source target sourceCallState : State}
    {embedding : AddressEmbedding source.next target.next}
    {arguments : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {closureId : FVarId}
    {sourceType targetType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {sourceResult : Value}
    (hargumentsReady :
      ExplicitArgsPlan.ConstructorReady source arguments
        context finalContext)
    (hfreshArguments :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hclosureBinding :
      ({
        sourceId := closureId
        targetId := closureId
        targetType := ImpureType.tobject
      } : ExplicitValueBinding) ∈ finalContext)
    (hfreshResult :
      ExplicitValueContext.FreshFor finalContext resultId resultId)
    (htargetType :
      isScalarForExplicitBoxing targetType = false)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.fvar closureId arguments.sourceArgs.toArray)
        sourceCallState sourceResult)
    (hrefinement :
      ExplicitClosureApplyRefinement primitives) :
    ∃ argumentTarget : State,
      ∃ argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next,
      ∃ targetCallState : State,
      ∃ targetResult : Value,
      ∃ finalEmbedding :
          AddressEmbedding sourceCallState.next targetCallState.next,
        ExplicitClosureApplyDirectSimulation primitives
          source target argumentTarget sourceCallState targetCallState
          embedding argumentEmbedding finalEmbedding
          closureId arguments sourceType targetType
          resultId binderName context finalContext
          sourceResult targetResult := by
  obtain
      ⟨argumentTarget, argumentEmbedding, targetCallState, targetResult,
        finalEmbedding, hargumentEvaluation, hargumentExtends,
        htargetValue, hpost⟩ :=
    hargumentsReady.closureApplyStep_exists
      (targetResultType := targetType)
      hfreshArguments hclosureBinding htarget hrelated hcorrespondence
      hsourceBelow hsourceClosed hsourceEvaluation hrefinement
  exact
    ⟨argumentTarget, argumentEmbedding,
      targetCallState, targetResult, finalEmbedding,
      { toExplicitDirectLetSimulation :=
          ExplicitDirectLetSimulation.of_step hargumentEvaluation
            hargumentExtends hfreshResult hsourceEvaluation htargetValue hpost
        targetResultIsObject :=
          hpost.2.2.2.2.2.target_isObject htargetType }⟩

/-- Checked simulation package for a scalar-result closure application. -/
structure ExplicitClosureApplyScalarSimulation
    (primitives : Primitives)
    (source target argumentTarget sourceCallState
      targetCallState : State)
    (embedding : AddressEmbedding source.next target.next)
    (argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next)
    (finalEmbedding :
      AddressEmbedding sourceCallState.next targetCallState.next)
    (closureId : FVarId)
    (arguments : ExplicitArgsPlan)
    (sourceType : Expr)
    (scalar : Scalar)
    (resultId auxiliaryId : FVarId)
    (binderName : Name)
    (context finalContext : ExplicitValueContext)
    (targetRawResult : Value) : Prop where
  argumentEvaluation :
    ExplicitArgsPlan.Evaluation primitives.byteOrder arguments
      target argumentTarget
  argumentEmbeddingExtends :
    embedding.Extends argumentEmbedding
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceType
      (.fvar closureId arguments.sourceArgs.toArray)
      sourceCallState (.scalar scalar)
  targetEvaluation :
    ExplicitResultPlan.Evaluation primitives
      {
        fvarId := resultId
        binderName := binderName
        type := scalar.impureType
        value := .fvar closureId arguments.outputArgs.toArray
      }
      (ExplicitResultPlan.scalarUnbox
        {
          fvarId := resultId
          binderName := binderName
          type := scalar.impureType
          value := .fvar closureId arguments.outputArgs.toArray
        }
        auxiliaryId
        (Scalar.impureType_isScalar scalar))
      argumentTarget
      ((targetCallState.write auxiliaryId targetRawResult).write
        resultId (.scalar scalar))
      (.scalar scalar)
  sourceHeapBelowNext :
    (sourceCallState.write resultId (.scalar scalar)).HeapBelowNext
  sourceHeapClosed :
    (sourceCallState.write resultId (.scalar scalar)).HeapClosed
  targetWellFormed :
    ((targetCallState.write auxiliaryId targetRawResult).write
      resultId (.scalar scalar)).WellFormed RuntimeLimits.lean64
  relatedValues :
    (sourceCallState.write resultId (.scalar scalar)).RelatedValues
      primitives.byteOrder
      ((targetCallState.write auxiliaryId targetRawResult).write
        resultId (.scalar scalar))
      finalEmbedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := scalar.impureType
        sourceType := sourceType
      } :: finalContext)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (sourceCallState.write resultId (.scalar scalar))
      ((targetCallState.write auxiliaryId targetRawResult).write
        resultId (.scalar scalar))
      finalEmbedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      ((targetCallState.write auxiliaryId targetRawResult).write
        resultId (.scalar scalar))
      finalEmbedding scalar.impureType
      (.scalar scalar) (.scalar scalar)

/--
Constructor-ready arguments and the closure primitive refinement simulate the
scalar closure-application branch, including its generated
auxiliary result and concrete unbox.
-/
theorem ExplicitArgsPlan.ConstructorReady.closureApplyScalarSimulation_exists
    {primitives : Primitives}
    {source target sourceCallState : State}
    {embedding : AddressEmbedding source.next target.next}
    {arguments : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {closureId resultId auxiliaryId : FVarId}
    {sourceType : Expr}
    {scalar : Scalar}
    {binderName : Name}
    (hargumentsReady :
      ExplicitArgsPlan.ConstructorReady source arguments
        context finalContext)
    (hfreshArguments :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hclosureBinding :
      ({
        sourceId := closureId
        targetId := closureId
        targetType := ImpureType.tobject
      } : ExplicitValueBinding) ∈ finalContext)
    (hauxiliaryFresh :
      ∀ binding ∈ finalContext,
        binding.targetId.name ≠ auxiliaryId.name)
    (hfreshResult :
      ExplicitValueContext.FreshFor finalContext resultId resultId)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.fvar closureId arguments.sourceArgs.toArray)
        sourceCallState (.scalar scalar))
    (hrefinement :
      ExplicitClosureApplyRefinement primitives) :
    ∃ argumentTarget : State,
      ∃ argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next,
      ∃ targetCallState : State,
      ∃ targetRawResult : Value,
      ∃ finalEmbedding :
          AddressEmbedding sourceCallState.next targetCallState.next,
        ExplicitClosureApplyScalarSimulation primitives
          source target argumentTarget sourceCallState targetCallState
          embedding argumentEmbedding finalEmbedding
          closureId arguments sourceType scalar
          resultId auxiliaryId binderName context finalContext
          targetRawResult := by
  obtain
      ⟨argumentTarget, argumentEmbedding, targetCallState, targetRawResult,
        finalEmbedding, hargumentEvaluation, hargumentExtends,
        htargetValue, hsourceCallBelow, hsourceCallClosed,
        htargetCallState, hcallRelated,
        hcallCorrespondence, hrawRelation⟩ :=
    hargumentsReady.closureApplyStep_exists
      (targetResultType := ImpureType.tobject)
      hfreshArguments hclosureBinding htarget hrelated hcorrespondence
      hsourceBelow hsourceClosed hsourceEvaluation hrefinement
  have hunbox :
      UnboxEvaluation primitives.byteOrder scalar.impureType
        targetRawResult targetCallState targetCallState (.scalar scalar) :=
    hrawRelation.unbox_of_tobject
  have hcast :
      ExplicitResultCastPlan.Evaluation primitives
        (.unbox (Scalar.impureType_isScalar scalar))
        (targetCallState.write auxiliaryId targetRawResult)
        ((targetCallState.write auxiliaryId targetRawResult).write
          resultId (.scalar scalar))
        (.scalar scalar) :=
    ExplicitResultCastPlan.Evaluation.unbox
      (sourceId := auxiliaryId)
      (targetId := resultId)
      (sourceType := ImpureType.tobject)
      (targetType := scalar.impureType)
      (input := targetRawResult)
      (state := targetCallState.write auxiliaryId targetRawResult)
      (value := .scalar scalar)
      (by simp [State.write, State.read])
      hunbox.write
  have htargetEvaluation :
      ExplicitResultPlan.Evaluation primitives
        {
          fvarId := resultId
          binderName := binderName
          type := scalar.impureType
          value := .fvar closureId arguments.outputArgs.toArray
        }
        (ExplicitResultPlan.scalarUnbox
          {
            fvarId := resultId
            binderName := binderName
            type := scalar.impureType
            value := .fvar closureId arguments.outputArgs.toArray
          }
          auxiliaryId
          (Scalar.impureType_isScalar scalar))
        argumentTarget
        ((targetCallState.write auxiliaryId targetRawResult).write
          resultId (.scalar scalar))
        (.scalar scalar) :=
    .cast htargetValue hcast
  have hrelatedAux :
      sourceCallState.RelatedValues primitives.byteOrder
        (targetCallState.write auxiliaryId targetRawResult)
        finalEmbedding finalContext :=
    State.RelatedValues.writeTarget
      (targetId := auxiliaryId)
      (targetValue := targetRawResult)
      hcallRelated hauxiliaryFresh
  have hdirect :
      ExplicitValueRelation primitives.byteOrder
        (targetCallState.write auxiliaryId targetRawResult)
        finalEmbedding scalar.impureType
        (.scalar scalar) (.scalar scalar) :=
    .scalar (.direct .impureType)
  have hrelatedAfter :=
    hrelatedAux.writePair
      (sourceType := sourceType) hfreshResult hdirect
  have hresultAfter :=
    hdirect.writeTarget resultId (.scalar scalar)
  exact
    ⟨argumentTarget, argumentEmbedding,
      targetCallState, targetRawResult, finalEmbedding,
      {
        argumentEvaluation := hargumentEvaluation
        argumentEmbeddingExtends := hargumentExtends
        sourceEvaluation := hsourceEvaluation
        targetEvaluation := htargetEvaluation
        sourceHeapBelowNext :=
          hsourceCallBelow.write resultId (.scalar scalar)
        sourceHeapClosed :=
          hsourceCallClosed.write resultId (.scalar scalar)
        targetWellFormed :=
          (htargetCallState.write auxiliaryId targetRawResult).write
            resultId (.scalar scalar)
        relatedValues := hrelatedAfter
        heapCorrespondence :=
          (hcallCorrespondence.writeTarget
            auxiliaryId targetRawResult).writePair
              resultId resultId (.scalar scalar) (.scalar scalar)
        resultRelation := hresultAfter
      }⟩

end Runtime

end CertiLean
