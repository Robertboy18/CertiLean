/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Calls
public import CertiLean.Runtime.Ownership

/-!
# Explicit boxing of non-call let declarations

Simulations for the let values that explicit boxing keeps, or rewrites without
introducing a call. Reuse follows the pattern of the call cases: the resources
`ExplicitReuseResources`, the named contract `ExplicitReuseRefinement`, the package
`ExplicitReuseSimulation` (the direct-result package `ExplicitDirectLetSimulation` of
`CertiLean.Passes.Boxing.Calls` at `.reuse`), the inversion `evalLet_reuse_data`, and
`ExplicitArgsPlan.ConstructorReady.reuseSimulation_exists` for constructor-ready fields,
built by `ExplicitDirectLetSimulation.of_step`. Erased values and object, machine-word and
typed scalar projections each get a retained plan, a simulation package and a simulation
theorem (`erasedSimulation`, `objectProjectionSimulation_exists`,
`usizeProjectionSimulation_exists`, `scalarProjectionSimulation_exists`), the projections
driven by related constructor fields, payloads or byte regions.

Reset has `ExplicitResetOwnershipMode` for its exclusive and shared paths,
`ExplicitResetResources`, the contract `ExplicitResetRefinement`, the inversion
`evalLet_reset_data` and `resetSimulation_exists`. For literals,
`ExplicitObjectAllocationSimulation` and
`ExplicitHeapCorrespondence.allocateObjects` handle paired allocation of strings and
arbitrary-precision naturals, and `ExplicitValueContext.SourceBelow` keeps tracked
source values below the frontier. `explicitLiteralTargetType` specifies the literal
branch of `tryCorrectLetDeclType`, and `ExplicitLiteralSourceReady.simulation_exists`
simulates every source-ready literal at that type, assuming
`Lean64ImmediateNatContract` for `Lean.maxSmallNat`.
-/

@[expose] public section

namespace CertiLean

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/-- Runtime evidence consumed by one paired reuse simulation. -/
structure ExplicitReuseResources
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (context : ExplicitValueContext)
    (sourceReset targetReset : Value)
    (targetFields : List Value)
    (info : CtorInfo) : Prop where
  ready : CtorReady RuntimeLimits.lean64 info
  sourceValuesBelow :
    ∀ binding ∈ context,
      ∃ sourceValue,
        source.read binding.sourceId = some sourceValue ∧
          sourceValue.ReferencesBelow source.next
  targetSynchronous : target.SynchronousHeap
  targetHeapUnowned :
    ∀ address,
      sourceReset = .heap address →
      targetReset = .heap (embedding.toTarget address) →
      target.heapOwnedCount (embedding.toTarget address) = 0
  targetFieldsUnowned :
    ∀ address,
      sourceReset = .heap address →
      targetReset = .heap (embedding.toTarget address) →
      ownedAddressCount (embedding.toTarget address) targetFields = 0
  contextFrame :
    ∀ {source' target' : State}
      {finalEmbedding :
        AddressEmbedding source'.next target'.next},
      source'.HeapBelowNext →
      ExplicitHeapCorrespondence byteOrder
        source' target' finalEmbedding →
      (∀ fvarId, source'.read fvarId = source.read fvarId) →
      (∀ fvarId, target'.read fvarId = target.read fvarId) →
      (∀ address,
        finalEmbedding.toTarget address =
          embedding.toTarget address) →
      (∀ binding ∈ context,
        ∃ sourceValue,
          source'.read binding.sourceId = some sourceValue ∧
            sourceValue.ReferencesBelow source'.next) ∧
        source'.RelatedValues byteOrder
          target' finalEmbedding context

/--
Named refinement contract for the reuse primitive.

The pass boxes every replacement constructor field but retains the
reset value, constructor metadata, and header-update flag. This contract
relates the two real primitive transitions and carries the complete heap and
local invariants needed by the continuation.
-/
structure ExplicitReuseRefinement
    (primitives : Primitives) : Prop where
  simulate :
    ∀ {source target sourceReuseState : State}
      {embedding : AddressEmbedding source.next target.next}
      {context : ExplicitValueContext}
      {resetValue targetResetValue : Value}
      {sourceValues targetValues : List Value}
      {sourceResult : Value}
      {targetResultType : Expr}
      {info : CtorInfo}
      {updateHeader : Bool},
      source.RelatedValues primitives.byteOrder target embedding context →
      source.HeapBelowNext →
      source.HeapClosed →
      target.WellFormed RuntimeLimits.lean64 →
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding →
      resetValue.ReferencesBelow source.next →
      ExplicitValueRelation primitives.byteOrder target embedding
        ImpureType.tobject resetValue targetResetValue →
      ValuesReferenceBelow source.next sourceValues →
      ExplicitObjectValuesRelation primitives.byteOrder target embedding
        sourceValues targetValues →
      ExplicitReuseResources primitives.byteOrder
        source target embedding context resetValue targetResetValue
        targetValues info →
      primitives.reuse resetValue info updateHeader sourceValues
        source sourceReuseState sourceResult →
      ∃ targetReuseState targetResult,
        ∃ finalEmbedding :
            AddressEmbedding sourceReuseState.next targetReuseState.next,
          primitives.reuse targetResetValue info updateHeader targetValues
            target targetReuseState targetResult ∧
          sourceReuseState.HeapBelowNext ∧
          sourceReuseState.HeapClosed ∧
          targetReuseState.WellFormed RuntimeLimits.lean64 ∧
          sourceReuseState.RelatedValues primitives.byteOrder
            targetReuseState finalEmbedding context ∧
          ExplicitHeapCorrespondence primitives.byteOrder
            sourceReuseState targetReuseState finalEmbedding ∧
          ExplicitValueRelation primitives.byteOrder
            targetReuseState finalEmbedding targetResultType
            sourceResult targetResult

/--
Checked simulation package for one reuse declaration: `ExplicitDirectLetSimulation` at the
reuse of the cell `resetId` with constructor `info` and header flag `updateHeader`.
-/
abbrev ExplicitReuseSimulation
    (primitives : Primitives)
    (source target argumentTarget sourceReuseState
      targetReuseState : State)
    (embedding : AddressEmbedding source.next target.next)
    (argumentEmbedding :
      AddressEmbedding source.next argumentTarget.next)
    (finalEmbedding :
      AddressEmbedding sourceReuseState.next targetReuseState.next)
    (resetId : FVarId)
    (info : CtorInfo)
    (updateHeader : Bool)
    (arguments : ExplicitArgsPlan)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context finalContext : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop :=
  ExplicitDirectLetSimulation primitives
    source target argumentTarget sourceReuseState targetReuseState
    embedding argumentEmbedding finalEmbedding arguments
    (.reuse resetId info updateHeader arguments.sourceArgs.toArray)
    (.reuse resetId info updateHeader arguments.outputArgs.toArray)
    sourceType targetType resultId binderName context finalContext
    sourceResult targetResult

/-- Invert a real reuse evaluation. -/
theorem evalLet_reuse_data
    (hevaluation :
      EvalLet runtime state resultType
        (.reuse resetId info updateHeader arguments)
        finalState result) :
    ∃ resetValue values,
      runtime.read state resetId = some resetValue ∧
      EvalArgs runtime state arguments.toList values ∧
      runtime.reuse resetValue info updateHeader values
        state finalState result := by
  cases hevaluation with
  | reuse hreset harguments hreused =>
      exact ⟨_, _, hreset, harguments, hreused⟩

/--
Constructor-ready fields and the named reuse refinement simulate the real
reuse branch.
-/
theorem ExplicitArgsPlan.ConstructorReady.reuseSimulation_exists
    {primitives : Primitives}
    {source target sourceReuseState : State}
    {embedding : AddressEmbedding source.next target.next}
    {arguments : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {resetId resultId : FVarId}
    {info : CtorInfo}
    {updateHeader : Bool}
    {sourceType targetType : Expr}
    {binderName : Name}
    {sourceResult : Value}
    (hargumentsReady :
      ExplicitArgsPlan.ConstructorReady source arguments
        context finalContext)
    (hfreshArguments :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hresetBinding :
      ({
        sourceId := resetId
        targetId := resetId
        targetType := ImpureType.tobject
      } : ExplicitValueBinding) ∈ finalContext)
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
    (hresetReady :
      ∀ resetValue,
        source.read resetId = some resetValue →
          resetValue.ReferencesBelow source.next)
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.reuse resetId info updateHeader arguments.sourceArgs.toArray)
        sourceReuseState sourceResult)
    (hresources :
      ∀ {argumentTarget : State}
        {argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next}
        {sourceResetValue targetResetValue : Value}
        {sourceValues targetValues : List Value},
        source.RelatedValues primitives.byteOrder
          argumentTarget argumentEmbedding finalContext →
        ExplicitHeapCorrespondence primitives.byteOrder
          source argumentTarget argumentEmbedding →
        ExplicitValueRelation primitives.byteOrder
          argumentTarget argumentEmbedding ImpureType.tobject
          sourceResetValue targetResetValue →
        ExplicitObjectValuesRelation primitives.byteOrder
          argumentTarget argumentEmbedding sourceValues targetValues →
        ExplicitReuseResources primitives.byteOrder
          source argumentTarget argumentEmbedding finalContext
          sourceResetValue targetResetValue targetValues info)
    (hrefinement :
      ExplicitReuseRefinement primitives) :
    ∃ argumentTarget : State,
      ∃ argumentEmbedding :
          AddressEmbedding source.next argumentTarget.next,
      ∃ targetReuseState : State,
      ∃ targetResult : Value,
      ∃ finalEmbedding :
          AddressEmbedding sourceReuseState.next targetReuseState.next,
        ExplicitReuseSimulation primitives
          source target argumentTarget sourceReuseState targetReuseState
          embedding argumentEmbedding finalEmbedding resetId info updateHeader
          arguments sourceType targetType resultId binderName
          context finalContext sourceResult targetResult := by
  obtain
      ⟨sourceResetValue, sourceValues, hsourceResetRead,
        hsourceArguments, hsourceReuse⟩ :=
    evalLet_reuse_data hsourceEvaluation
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
      ⟨sourceResetValue', targetResetValue,
        hsourceResetRead', htargetResetRead, hresetRelation⟩ :=
    hargumentRelated _ hresetBinding
  cases Option.some.inj (hsourceResetRead'.symm.trans hsourceResetRead)
  have hresetBelow :
      sourceResetValue.ReferencesBelow source.next :=
    hresetReady sourceResetValue hsourceResetRead
  let resources :=
    hresources hargumentRelated hargumentCorrespondence
      hresetRelation hvalues
  obtain
      ⟨targetReuseState, targetResult, finalEmbedding, htargetReuse, hpost⟩ :=
    hrefinement.simulate
      (targetResultType := targetType)
      hargumentRelated
      hsourceBelow hsourceClosed hargumentTarget
      hargumentCorrespondence hresetBelow hresetRelation
      hsourceValues hvalues resources hsourceReuse
  exact
    ⟨argumentTarget, argumentEmbedding,
      targetReuseState, targetResult, finalEmbedding,
      ExplicitDirectLetSimulation.of_step hargumentEvaluation
        hargumentExtends hfreshResult hsourceEvaluation
        (.reuse htargetResetRead htargetArguments htargetReuse) hpost⟩

/-- The exact retained plan for the erased-value declaration. -/
def ExplicitLetPlan.erasedDirect
    (resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr) :
    ExplicitLetPlan
      {
        fvarId := resultId
        binderName := binderName
        type := sourceType
        value := .erased
      } where
  arguments := []
  targetDecl := {
    fvarId := resultId
    binderName := binderName
    type := targetType
    value := .erased
  }
  result := .direct
  shape := .retained trivial

/-- Checked source-to-target simulation for one retained erased declaration. -/
structure ExplicitErasedSimulation
    (primitives : Primitives)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context : ExplicitValueContext) : Prop where
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceType .erased source Value.erased
  targetEvaluation :
    ExplicitLetPlan.Evaluation primitives
      (ExplicitLetPlan.erasedDirect
        resultId binderName sourceType targetType)
      target
      (target.write resultId Value.erased)
      Value.erased
  sourceHeapBelowNext :
    (source.write resultId Value.erased).HeapBelowNext
  sourceHeapClosed :
    (source.write resultId Value.erased).HeapClosed
  targetWellFormed :
    (target.write resultId Value.erased).WellFormed
      RuntimeLimits.lean64
  relatedValues :
    (source.write resultId Value.erased).RelatedValues
      primitives.byteOrder
      (target.write resultId Value.erased)
      embedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: context)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (source.write resultId Value.erased)
      (target.write resultId Value.erased)
      embedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (target.write resultId Value.erased)
      embedding targetType Value.erased Value.erased

/-- Retained erased declarations preserve the complete simulation invariant. -/
theorem erasedSimulation
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {sourceType targetType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {context : ExplicitValueContext}
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding) :
    ExplicitErasedSimulation primitives source target embedding
      sourceType targetType resultId binderName context := by
  have hvalue :
      ExplicitValueRelation primitives.byteOrder target embedding
        targetType Value.erased Value.erased := by
    exact .tagged 0
  have htargetValue :
      EvalLet (model primitives.withConcreteBoxing)
        target targetType .erased target Value.erased :=
    .erased
  have htargetEvaluation :
      ExplicitLetPlan.Evaluation primitives
        (ExplicitLetPlan.erasedDirect
          resultId binderName sourceType targetType)
        target
        (target.write resultId Value.erased)
        Value.erased :=
    .intro target .nil (.direct htargetValue)
  exact {
    sourceEvaluation := .erased
    targetEvaluation := htargetEvaluation
    sourceHeapBelowNext :=
      hsourceBelow.write resultId Value.erased
    sourceHeapClosed :=
      hsourceClosed.write resultId Value.erased
    targetWellFormed :=
      htarget.write resultId Value.erased
    relatedValues :=
      hrelated.writePair
        (sourceType := sourceType) hfreshResult hvalue
    heapCorrespondence :=
      hcorrespondence.writePair
        resultId resultId Value.erased Value.erased
    resultRelation :=
      hvalue.writeTarget resultId Value.erased
  }

/-- The exact retained plan for an object projection. -/
def ExplicitLetPlan.objectProjectionDirect
    (index : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr) :
    ExplicitLetPlan
      {
        fvarId := resultId
        binderName := binderName
        type := sourceType
        value := .oproj index objectId
      } where
  arguments := []
  targetDecl := {
    fvarId := resultId
    binderName := binderName
    type := targetType
    value := .oproj index objectId
  }
  result := .direct
  shape := .retained trivial

/-- Checked source-to-target simulation for one retained object projection. -/
structure ExplicitObjectProjectionSimulation
    (primitives : Primitives)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (index : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr)
    (context : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop where
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceType (.oproj index objectId) source sourceResult
  targetEvaluation :
    ExplicitLetPlan.Evaluation primitives
      (ExplicitLetPlan.objectProjectionDirect
        index objectId resultId binderName sourceType targetType)
      target
      (target.write resultId targetResult)
      targetResult
  sourceHeapBelowNext :
    (source.write resultId sourceResult).HeapBelowNext
  sourceHeapClosed :
    (source.write resultId sourceResult).HeapClosed
  targetWellFormed :
    (target.write resultId targetResult).WellFormed
      RuntimeLimits.lean64
  relatedValues :
    (source.write resultId sourceResult).RelatedValues
      primitives.byteOrder
      (target.write resultId targetResult)
      embedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: context)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (source.write resultId sourceResult)
      (target.write resultId targetResult)
      embedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (target.write resultId targetResult)
      embedding targetType sourceResult targetResult

/--
Related constructor fields make retained object projection preserve the
complete simulation invariant.
-/
theorem objectProjectionSimulation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {index : Nat}
    {objectId resultId : FVarId}
    {binderName : Name}
    {sourceType targetType : Expr}
    {context : ExplicitValueContext}
    {sourceResult : Value}
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType (.oproj index objectId) source sourceResult)
    (hobjectBinding :
      {
        sourceId := objectId
        targetId := objectId
        targetType := ImpureType.tobject
      } ∈ context)
    (hresultType :
      typesEquivalentForExplicitBoxing
        ImpureType.tobject targetType = true)
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding) :
    ∃ targetResult,
      ExplicitObjectProjectionSimulation primitives
        source target embedding index objectId resultId binderName
        sourceType targetType context sourceResult targetResult := by
  rcases
      (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 hsourceEvaluation with
    ⟨sourceInput, hsourceRead, hsourceProjection⟩
  change
    ObjectProjection index sourceInput source source sourceResult
    at hsourceProjection
  cases hsourceProjection with
  | @constructor sourceObject sourceFields _ _ address _ usizeFields
      scalarBytes hsourceLookup hsourcePayload hsourceField =>
      obtain
          ⟨sourceInput', targetInput, hsourceRead',
            htargetRead, hinputRelation⟩ :=
        hrelated _ hobjectBinding
      have hsourceInput :
          sourceInput' = .heap address :=
        Option.some.inj (hsourceRead'.symm.trans hsourceRead)
      subst sourceInput'
      cases hinputRelation with
      | heap =>
          obtain
              ⟨targetObject, htargetLookup, hobjectRelation⟩ :=
            hcorrespondence.relates address sourceObject hsourceLookup
          obtain
              ⟨targetFields, htargetPayload, hfieldRelation⟩ :=
            hobjectRelation.constructor_data hsourcePayload
          obtain
              ⟨targetResult, htargetField, hresultRelation⟩ :=
            hfieldRelation.get?_some hsourceField
          have htargetProjection :
              ObjectProjection index
                (.heap (embedding.toTarget address))
                target target targetResult :=
            .constructor htargetLookup htargetPayload htargetField
          have htargetLet :
              EvalLet (model primitives.withConcreteBoxing)
                target targetType (.oproj index objectId)
                target targetResult :=
            .objectProjection htargetRead htargetProjection
          have hresultRelation' :=
            hresultRelation.of_typesEquivalent hresultType
          have htargetEvaluation :
              ExplicitLetPlan.Evaluation primitives
                (ExplicitLetPlan.objectProjectionDirect
                  index objectId resultId binderName
                  sourceType targetType)
                target
                (target.write resultId targetResult)
                targetResult :=
            .intro target .nil (.direct htargetLet)
          exact
            ⟨targetResult, {
              sourceEvaluation := hsourceEvaluation
              targetEvaluation := htargetEvaluation
              sourceHeapBelowNext :=
                hsourceBelow.write resultId sourceResult
              sourceHeapClosed :=
                hsourceClosed.write resultId sourceResult
              targetWellFormed :=
                htarget.write resultId targetResult
              relatedValues :=
                hrelated.writePair
                  (sourceType := sourceType)
                  hfreshResult hresultRelation'
              heapCorrespondence :=
                hcorrespondence.writePair
                  resultId resultId sourceResult targetResult
              resultRelation :=
                hresultRelation'.writeTarget resultId targetResult
            }⟩

/-- Expose every concrete component of a machine-word projection. -/
theorem USizeProjection.data
    (hprojection :
      USizeProjection index input state finalState result) :
    ∃ address object objectFields usizeFields scalarBytes scalar,
      input = .heap address ∧
        finalState = state ∧
        result = .scalar (.usize scalar) ∧
        state.heap address = some object ∧
        object.payload =
          .constructor objectFields usizeFields scalarBytes ∧
        objectFields.length ≤ index ∧
        usizeFields[index - objectFields.length]? = some scalar := by
  cases hprojection with
  | constructor hlookup hpayload hindex hfield =>
      exact
        ⟨_, _, _, _, _, _, rfl, rfl, rfl,
          hlookup, hpayload, hindex, hfield⟩

/-- The exact retained plan for a machine-word projection. -/
def ExplicitLetPlan.usizeProjectionDirect
    (index : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr) :
    ExplicitLetPlan
      {
        fvarId := resultId
        binderName := binderName
        type := sourceType
        value := .uproj index objectId
      } where
  arguments := []
  targetDecl := {
    fvarId := resultId
    binderName := binderName
    type := targetType
    value := .uproj index objectId
  }
  result := .direct
  shape := .retained trivial

/-- Expose the runtime premises of a machine-word projection. -/
theorem evalLet_usizeProjection_data
    (hevaluation :
      EvalLet runtime state resultType
        (.uproj index objectId) finalState result) :
    ∃ object,
      runtime.read state objectId = some object ∧
        runtime.usizeProj index object state finalState result := by
  cases hevaluation with
  | usizeProjection hobject hprojection =>
      exact ⟨_, hobject, hprojection⟩

/--
Checked source-to-target simulation for one retained machine-word projection.
-/
structure ExplicitUSizeProjectionSimulation
    (primitives : Primitives)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (index : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr)
    (context : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop where
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceType (.uproj index objectId) source sourceResult
  targetEvaluation :
    ExplicitLetPlan.Evaluation primitives
      (ExplicitLetPlan.usizeProjectionDirect
        index objectId resultId binderName sourceType targetType)
      target
      (target.write resultId targetResult)
      targetResult
  sourceHeapBelowNext :
    (source.write resultId sourceResult).HeapBelowNext
  sourceHeapClosed :
    (source.write resultId sourceResult).HeapClosed
  targetWellFormed :
    (target.write resultId targetResult).WellFormed
      RuntimeLimits.lean64
  relatedValues :
    (source.write resultId sourceResult).RelatedValues
      primitives.byteOrder
      (target.write resultId targetResult)
      embedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: context)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (source.write resultId sourceResult)
      (target.write resultId targetResult)
      embedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (target.write resultId targetResult)
      embedding targetType sourceResult targetResult

/--
Related constructor payloads make retained machine-word projection preserve
the complete simulation invariant.
-/
theorem usizeProjectionSimulation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {index : Nat}
    {objectId resultId : FVarId}
    {binderName : Name}
    {sourceType targetType : Expr}
    {context : ExplicitValueContext}
    {sourceResult : Value}
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType (.uproj index objectId) source sourceResult)
    (hobjectBinding :
      {
        sourceId := objectId
        targetId := objectId
        targetType := ImpureType.tobject
      } ∈ context)
    (hresultType :
      typesEquivalentForExplicitBoxing
        ImpureType.usize targetType = true)
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding) :
    ∃ targetResult,
      ExplicitUSizeProjectionSimulation primitives
        source target embedding index objectId resultId binderName
        sourceType targetType context sourceResult targetResult := by
  rcases
      evalLet_usizeProjection_data hsourceEvaluation with
    ⟨sourceInput, hsourceRead, hsourceProjection⟩
  change
    USizeProjection index sourceInput source source sourceResult
    at hsourceProjection
  obtain
      ⟨address, sourceObject, sourceFields, usizeFields,
        scalarBytes, scalar, hsourceInput, _, hsourceResult,
        hsourceLookup, hsourcePayload, hsourceIndex, hsourceField⟩ :=
    hsourceProjection.data
  subst sourceInput
  subst sourceResult
  obtain
      ⟨sourceInput', targetInput, hsourceRead',
        htargetRead, hinputRelation⟩ :=
    hrelated _ hobjectBinding
  have hsourceInput' :
      sourceInput' = .heap address :=
    Option.some.inj (hsourceRead'.symm.trans hsourceRead)
  subst sourceInput'
  cases hinputRelation with
  | heap =>
      obtain
          ⟨targetObject, htargetLookup, hobjectRelation⟩ :=
        hcorrespondence.relates address sourceObject hsourceLookup
      obtain
          ⟨targetFields, htargetPayload, hfieldRelation⟩ :=
        hobjectRelation.constructor_data hsourcePayload
      have htargetIndex :
          targetFields.length ≤ index := by
        rw [← hfieldRelation.length_eq]
        exact hsourceIndex
      have htargetField :
          usizeFields[index - targetFields.length]? = some scalar := by
        rw [← hfieldRelation.length_eq]
        exact hsourceField
      have htargetProjection :
          USizeProjection index
            (.heap (embedding.toTarget address))
            target target (.scalar (.usize scalar)) :=
        .constructor htargetLookup htargetPayload
          htargetIndex htargetField
      have htargetLet :
          EvalLet (model primitives.withConcreteBoxing)
            target targetType (.uproj index objectId)
            target (.scalar (.usize scalar)) :=
        .usizeProjection htargetRead htargetProjection
      have hresultRelation :
          ExplicitValueRelation primitives.byteOrder target embedding
            targetType (.scalar (.usize scalar))
              (.scalar (.usize scalar)) :=
        (ExplicitValueRelation.scalar
          (ScalarRepresentation.direct .impureType)).of_typesEquivalent hresultType
      have htargetEvaluation :
          ExplicitLetPlan.Evaluation primitives
            (ExplicitLetPlan.usizeProjectionDirect
              index objectId resultId binderName sourceType targetType)
            target
            (target.write resultId (.scalar (.usize scalar)))
            (.scalar (.usize scalar)) :=
        .intro target .nil (.direct htargetLet)
      exact
        ⟨.scalar (.usize scalar), {
          sourceEvaluation := hsourceEvaluation
          targetEvaluation := htargetEvaluation
          sourceHeapBelowNext :=
            hsourceBelow.write resultId (.scalar (.usize scalar))
          sourceHeapClosed :=
            hsourceClosed.write resultId (.scalar (.usize scalar))
          targetWellFormed :=
            htarget.write resultId (.scalar (.usize scalar))
          relatedValues :=
            hrelated.writePair
              (sourceType := sourceType)
              hfreshResult hresultRelation
          heapCorrespondence :=
            hcorrespondence.writePair resultId resultId
              (.scalar (.usize scalar)) (.scalar (.usize scalar))
          resultRelation :=
            hresultRelation.writeTarget
              resultId (.scalar (.usize scalar))
        }⟩

/-- Expose every concrete component of a typed scalar projection. -/
theorem ScalarProjection.data
    (hprojection :
      ScalarProjection byteOrder wordIndex offset resultType input
        state finalState result) :
    ∃ address object objectFields usizeFields scalarBytes scalar bytes,
      input = .heap address ∧
        finalState = state ∧
        result = .scalar scalar ∧
        state.heap address = some object ∧
        object.payload =
          .constructor objectFields usizeFields scalarBytes ∧
        wordIndex = objectFields.length + usizeFields.length ∧
        scalar.MatchesType resultType ∧
        scalar.storedBytes? byteOrder = some bytes ∧
        offset + bytes.length ≤ scalarBytes.length ∧
        (scalarBytes.drop offset).take bytes.length = bytes := by
  cases hprojection with
  | constructor hlookup hpayload hindex htype hbytes hbound hslice =>
      exact
        ⟨_, _, _, _, _, _, _, rfl, rfl, rfl,
          hlookup, hpayload, hindex, htype, hbytes, hbound, hslice⟩

/-- The exact retained plan for a typed scalar projection. -/
def ExplicitLetPlan.scalarProjectionDirect
    (wordIndex offset : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr) :
    ExplicitLetPlan
      {
        fvarId := resultId
        binderName := binderName
        type := sourceType
        value := .sproj wordIndex offset objectId
      } where
  arguments := []
  targetDecl := {
    fvarId := resultId
    binderName := binderName
    type := targetType
    value := .sproj wordIndex offset objectId
  }
  result := .direct
  shape := .retained trivial

/-- Expose the runtime premises of a typed scalar projection. -/
theorem evalLet_scalarProjection_data
    (hevaluation :
      EvalLet runtime state resultType
        (.sproj wordIndex offset objectId) finalState result) :
    ∃ object,
      runtime.read state objectId = some object ∧
        runtime.scalarProj wordIndex offset resultType object
          state finalState result := by
  cases hevaluation with
  | scalarProjection hobject hprojection =>
      exact ⟨_, hobject, hprojection⟩

/-- Checked source-to-target simulation for one retained scalar projection. -/
structure ExplicitScalarProjectionSimulation
    (primitives : Primitives)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (wordIndex offset : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr)
    (context : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop where
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source sourceType
      (.sproj wordIndex offset objectId)
      source sourceResult
  targetEvaluation :
    ExplicitLetPlan.Evaluation primitives
      (ExplicitLetPlan.scalarProjectionDirect
        wordIndex offset objectId resultId binderName
        sourceType targetType)
      target
      (target.write resultId targetResult)
      targetResult
  sourceHeapBelowNext :
    (source.write resultId sourceResult).HeapBelowNext
  sourceHeapClosed :
    (source.write resultId sourceResult).HeapClosed
  targetWellFormed :
    (target.write resultId targetResult).WellFormed
      RuntimeLimits.lean64
  relatedValues :
    (source.write resultId sourceResult).RelatedValues
      primitives.byteOrder
      (target.write resultId targetResult)
      embedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: context)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (source.write resultId sourceResult)
      (target.write resultId targetResult)
      embedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (target.write resultId targetResult)
      embedding targetType sourceResult targetResult

/--
Related constructor byte regions make retained typed scalar projection
preserve the complete simulation invariant.
-/
theorem scalarProjectionSimulation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {wordIndex offset : Nat}
    {objectId resultId : FVarId}
    {binderName : Name}
    {sourceType targetType : Expr}
    {context : ExplicitValueContext}
    {sourceResult : Value}
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source sourceType
        (.sproj wordIndex offset objectId)
        source sourceResult)
    (hobjectBinding :
      {
        sourceId := objectId
        targetId := objectId
        targetType := ImpureType.tobject
      } ∈ context)
    (hresultType : sourceType = targetType)
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding) :
    ∃ targetResult,
      ExplicitScalarProjectionSimulation primitives
        source target embedding wordIndex offset objectId resultId binderName
        sourceType targetType context sourceResult targetResult := by
  subst targetType
  rcases
      evalLet_scalarProjection_data hsourceEvaluation with
    ⟨sourceInput, hsourceRead, hsourceProjection⟩
  change
    ScalarProjection primitives.byteOrder wordIndex offset sourceType
      sourceInput source source sourceResult
    at hsourceProjection
  obtain
      ⟨address, sourceObject, sourceFields, usizeFields,
        scalarBytes, scalar, bytes, hsourceInput, _, hsourceResult,
        hsourceLookup, hsourcePayload, hsourceIndex, hsourceType,
        hsourceBytes, hsourceBound, hsourceSlice⟩ :=
    hsourceProjection.data
  subst sourceInput
  subst sourceResult
  obtain
      ⟨sourceInput', targetInput, hsourceRead',
        htargetRead, hinputRelation⟩ :=
    hrelated _ hobjectBinding
  have hsourceInput' :
      sourceInput' = .heap address :=
    Option.some.inj (hsourceRead'.symm.trans hsourceRead)
  subst sourceInput'
  cases hinputRelation with
  | heap =>
      obtain
          ⟨targetObject, htargetLookup, hobjectRelation⟩ :=
        hcorrespondence.relates address sourceObject hsourceLookup
      obtain
          ⟨targetFields, htargetPayload, hfieldRelation⟩ :=
        hobjectRelation.constructor_data hsourcePayload
      have htargetIndex :
          wordIndex =
            targetFields.length + usizeFields.length := by
        rw [← hfieldRelation.length_eq]
        exact hsourceIndex
      have htargetProjection :
          ScalarProjection primitives.byteOrder wordIndex offset
            sourceType (.heap (embedding.toTarget address))
            target target (.scalar scalar) :=
        .constructor htargetLookup htargetPayload
          htargetIndex hsourceType hsourceBytes
          hsourceBound hsourceSlice
      have htargetLet :
          EvalLet (model primitives.withConcreteBoxing)
            target sourceType
            (.sproj wordIndex offset objectId)
            target (.scalar scalar) :=
        .scalarProjection htargetRead htargetProjection
      have hsourceRepresentation :
          ScalarRepresentation primitives.byteOrder sourceType
            scalar target (.scalar scalar) := by
        rw [← hsourceType]
        exact .direct .impureType
      have hresultRelation :
          ExplicitValueRelation primitives.byteOrder target embedding
            sourceType (.scalar scalar) (.scalar scalar) :=
        .scalar hsourceRepresentation
      have htargetEvaluation :
          ExplicitLetPlan.Evaluation primitives
            (ExplicitLetPlan.scalarProjectionDirect
              wordIndex offset objectId resultId binderName
              sourceType sourceType)
            target
            (target.write resultId (.scalar scalar))
            (.scalar scalar) :=
        .intro target .nil (.direct htargetLet)
      exact
        ⟨.scalar scalar, {
          sourceEvaluation := hsourceEvaluation
          targetEvaluation := htargetEvaluation
          sourceHeapBelowNext :=
            hsourceBelow.write resultId (.scalar scalar)
          sourceHeapClosed :=
            hsourceClosed.write resultId (.scalar scalar)
          targetWellFormed :=
            htarget.write resultId (.scalar scalar)
          relatedValues :=
            hrelated.writePair
              (sourceType := sourceType)
              hfreshResult hresultRelation
          heapCorrespondence :=
            hcorrespondence.writePair resultId resultId
              (.scalar scalar) (.scalar scalar)
          resultRelation :=
            hresultRelation.writeTarget resultId (.scalar scalar)
        }⟩

/--
Checked result of allocating corresponding source and target runtime objects.

Unlike constructor allocation, this certificate does not prescribe the
payload shape. It is used by retained literals whose concrete runtime objects
are strings or arbitrary-precision naturals.
-/
structure ExplicitObjectAllocationSimulation
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (sourceObject targetObject : HeapObject)
    (targetType : Expr) : Prop where
  sourceHeapBelowNext :
    (source.allocate sourceObject).1.HeapBelowNext
  sourceHeapClosed :
    (source.allocate sourceObject).1.HeapClosed
  targetWellFormed :
    (target.allocate targetObject).1.WellFormed
      RuntimeLimits.lean64
  heapCorrespondence :
    ExplicitHeapCorrespondence byteOrder
      (source.allocate sourceObject).1
      (target.allocate targetObject).1
      embedding.extend
  resultRelation :
    ExplicitValueRelation byteOrder
      (target.allocate targetObject).1 embedding.extend targetType
      (source.allocate sourceObject).2
      (target.allocate targetObject).2

/--
Paired allocation of exhaustively related objects preserves the complete
source-to-target heap invariant and relates the fresh pointers.
-/
theorem ExplicitHeapCorrespondence.allocateObjects
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {sourceObject targetObject : HeapObject}
    {targetType : Expr}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hsourceObject :
      sourceObject.ReferencesBelow (source.next + 1))
    (htargetObject :
      targetObject.Valid RuntimeLimits.lean64)
    (hobjects :
      ExplicitHeapObjectRelation byteOrder
        (target.allocate targetObject).1 embedding.extend
        sourceObject targetObject) :
    ExplicitObjectAllocationSimulation byteOrder
      source target embedding sourceObject targetObject targetType := by
  refine {
    sourceHeapBelowNext :=
      source.allocate_heapBelowNext sourceObject hsourceBelow
    sourceHeapClosed :=
      hsourceClosed.allocate hsourceObject
    targetWellFormed :=
      target.allocate_wellFormed targetObject htarget htargetObject
    heapCorrespondence :=
      hcorrespondence.allocateBoth hsourceBelow hsourceClosed
        htarget hobjects
    resultRelation := ?_
  }
  change
    ExplicitValueRelation byteOrder
      (target.allocate targetObject).1 embedding.extend targetType
      (.heap source.next) (.heap target.next)
  simpa using
    (ExplicitValueRelation.heap
      (byteOrder := byteOrder)
      (target := (target.allocate targetObject).1)
      (embedding := embedding.extend)
      (targetType := targetType)
      source.next)

/-- Corresponding fresh string objects are exhaustively related. -/
theorem ExplicitHeapObjectRelation.initialString
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    (text : String) :
    ExplicitHeapObjectRelation byteOrder
      (target.allocate (HeapObject.initialString text)).1 embedding.extend
      (HeapObject.initialString text)
      (HeapObject.initialString text) where
  header_eq := rfl
  payload := .string

/-- Corresponding fresh arbitrary-precision naturals are exhaustively related. -/
theorem ExplicitHeapObjectRelation.initialMPZ
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    (value : Nat) :
    ExplicitHeapObjectRelation byteOrder
      (target.allocate (HeapObject.initialMPZ value)).1 embedding.extend
      (HeapObject.initialMPZ value)
      (HeapObject.initialMPZ value) where
  header_eq := rfl
  payload := .mpz

/-- Every source value tracked by a context points below the source frontier. -/
def ExplicitValueContext.SourceBelow
    (source : State) (context : ExplicitValueContext) : Prop :=
  ∀ binding ∈ context,
    ∃ sourceValue,
      source.read binding.sourceId = some sourceValue ∧
        sourceValue.ReferencesBelow source.next

/--
Allocating a source object transports the frontier certificate for every
previously tracked local.
-/
theorem ExplicitValueContext.SourceBelow.allocate
    {source : State}
    {context : ExplicitValueContext}
    (hsourceValues :
      ExplicitValueContext.SourceBelow source context)
    (object : HeapObject) :
    ExplicitValueContext.SourceBelow
      (source.allocate object).1 context := by
  intro binding hmem
  obtain ⟨sourceValue, hsourceRead, hsourceBelow⟩ :=
    hsourceValues binding hmem
  exact
    ⟨sourceValue,
      by
        change source.read binding.sourceId = some sourceValue
        exact hsourceRead,
      Value.ReferencesBelow.mono hsourceBelow
        (Nat.le_succ source.next)⟩

/--
A fresh source-local write installs one bounded value and preserves every
older frontier certificate.
-/
theorem ExplicitValueContext.SourceBelow.write
    {source : State}
    {context : ExplicitValueContext}
    {sourceId targetId : FVarId}
    {sourceType targetType : Expr}
    {sourceValue : Value}
    (hsourceValues :
      ExplicitValueContext.SourceBelow source context)
    (hfresh :
      ExplicitValueContext.FreshFor context sourceId targetId)
    (hsourceValue :
      sourceValue.ReferencesBelow source.next) :
    ExplicitValueContext.SourceBelow
      (source.write sourceId sourceValue)
      ({
        sourceId := sourceId
        targetId := targetId
        targetType := targetType
        sourceType := sourceType
      } :: context) := by
  intro binding hmem
  rcases List.mem_cons.mp hmem with hbinding | hbinding
  · subst binding
    exact
      ⟨sourceValue,
        by simp [State.write, State.read],
        hsourceValue⟩
  · obtain ⟨oldValue, holdRead, holdBelow⟩ :=
      hsourceValues binding hbinding
    obtain ⟨hsourceFresh, _⟩ :=
      hfresh binding hbinding
    exact
      ⟨oldValue,
        (State.read_write_of_name_ne source sourceId
          binding.sourceId sourceValue hsourceFresh).trans holdRead,
        holdBelow⟩

/-- Invert a real reset evaluation. -/
theorem evalLet_reset_data
    (hevaluation :
      EvalLet runtime state resultType
        (.reset objectFields objectId) finalState result) :
    ∃ object,
      runtime.read state objectId = some object ∧
        runtime.reset objectFields object state finalState result := by
  cases hevaluation with
  | reset hobject hreset =>
      exact ⟨_, hobject, hreset⟩

/--
Ownership resources for the two concrete reset paths.

An exclusive reset retains one externally owned constructor pointer. A shared
reset consumes one pending reference on both sides of the simulation.
-/
inductive ExplicitResetOwnershipMode
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (sourceObject targetObject : Value)
    (sourceRoots targetRoots : List Value) : Prop where
  | exclusive
      (address : Address)
      (object : HeapObject)
      (hsourceObject : sourceObject = .heap address)
      (htargetObject :
        targetObject = .heap (embedding.toTarget address))
      (hsourceLookup : source.heap address = some object)
      (hsourceReferences :
        object.header.references = .singleThreaded 1)
      (hsourceOwnership :
        source.OwnershipBalanced sourceRoots [])
      (hsourceRootOwned :
        ownedAddressCount address sourceRoots = 1)
      (htargetOwnership :
        target.OwnershipBalanced targetRoots [])
      (htargetRootOwned :
        ownedAddressCount
          (embedding.toTarget address) targetRoots = 1) :
      ExplicitResetOwnershipMode source target embedding
        sourceObject targetObject sourceRoots targetRoots
  | shared
      (address : Address)
      (object : HeapObject)
      (hsourceObject : sourceObject = .heap address)
      (htargetObject :
        targetObject = .heap (embedding.toTarget address))
      (hsourceLookup : source.heap address = some object)
      (hsourceShared :
        object.header.references.isExclusive = false)
      (hsourceOwnership :
        source.OwnershipBalanced sourceRoots [.heap address])
      (htargetOwnership :
        target.OwnershipBalanced targetRoots
          [.heap (embedding.toTarget address)]) :
      ExplicitResetOwnershipMode source target embedding
        sourceObject targetObject sourceRoots targetRoots

/-- Runtime resources consumed by one paired reset simulation. -/
structure ExplicitResetResources
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (context : ExplicitValueContext)
    (sourceObject targetObject : Value) where
  sourceRoots : List Value
  targetRoots : List Value
  targetSynchronous : target.SynchronousHeap
  ownership :
    ExplicitResetOwnershipMode source target embedding
      sourceObject targetObject sourceRoots targetRoots
  contextFrame :
    ∀ {source' target' : State}
      {finalEmbedding :
        AddressEmbedding source'.next target'.next},
      source'.HeapBelowNext →
      ExplicitHeapCorrespondence byteOrder
        source' target' finalEmbedding →
      (∀ fvarId, source'.read fvarId = source.read fvarId) →
      (∀ fvarId, target'.read fvarId = target.read fvarId) →
      (∀ address,
        finalEmbedding.toTarget address =
          embedding.toTarget address) →
      ExplicitValueContext.SourceBelow source' context ∧
        source'.RelatedValues byteOrder
          target' finalEmbedding context

/--
Named refinement contract for the reset primitive.

The boxing pass retains the field count, source local, and result
type. The contract relates the two real primitive transitions and carries the
complete source-to-target invariant through their heap effects.
-/
structure ExplicitResetRefinement
    (primitives : Primitives) : Prop where
  simulate :
    ∀ {source target sourceResetState : State}
      {embedding : AddressEmbedding source.next target.next}
      {context : ExplicitValueContext}
      {objectFields : Nat}
      {sourceObject targetObject sourceResult : Value}
      {resultType : Expr},
      source.RelatedValues primitives.byteOrder target embedding context →
      source.HeapBelowNext →
      source.HeapClosed →
      target.WellFormed RuntimeLimits.lean64 →
      ExplicitValueContext.SourceBelow source context →
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding →
      sourceObject.ReferencesBelow source.next →
      ExplicitValueRelation primitives.byteOrder target embedding
        ImpureType.tobject sourceObject targetObject →
      (resources :
        ExplicitResetResources primitives.byteOrder
          source target embedding context sourceObject targetObject) →
      primitives.reset objectFields sourceObject
        source sourceResetState sourceResult →
      ∃ targetResetState targetResult,
        ∃ finalEmbedding :
            AddressEmbedding sourceResetState.next targetResetState.next,
          primitives.reset objectFields targetObject
              target targetResetState targetResult ∧
          sourceResetState.HeapBelowNext ∧
          sourceResetState.HeapClosed ∧
          targetResetState.WellFormed RuntimeLimits.lean64 ∧
          targetResetState.SynchronousHeap ∧
          sourceResetState.OwnershipBalanced
            resources.sourceRoots [] ∧
          targetResetState.OwnershipBalanced
            resources.targetRoots [] ∧
          ExplicitValueContext.SourceBelow sourceResetState context ∧
          sourceResetState.RelatedValues primitives.byteOrder
            targetResetState finalEmbedding context ∧
          ExplicitHeapCorrespondence primitives.byteOrder
            sourceResetState targetResetState finalEmbedding ∧
          sourceResult.ReferencesBelow sourceResetState.next ∧
          ExplicitValueRelation primitives.byteOrder
            targetResetState finalEmbedding resultType
            sourceResult targetResult

/-- The exact retained `visitLet` plan for a reset declaration. -/
def ExplicitLetPlan.resetDirect
    (objectFields : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (resultType : Expr) :
    ExplicitLetPlan
      {
        fvarId := resultId
        binderName := binderName
        type := resultType
        value := .reset objectFields objectId
      } where
  arguments := []
  targetDecl := {
    fvarId := resultId
    binderName := binderName
    type := resultType
    value := .reset objectFields objectId
  }
  result := .direct
  shape := .retained trivial

/-- Checked source-to-target simulation for one retained reset declaration. -/
structure ExplicitResetSimulation
    (primitives : Primitives)
    (source target sourceResetState targetResetState : State)
    (embedding : AddressEmbedding source.next target.next)
    (finalEmbedding :
      AddressEmbedding sourceResetState.next targetResetState.next)
    (objectFields : Nat)
    (objectId resultId : FVarId)
    (binderName : Name)
    (resultType : Expr)
    (sourceRoots targetRoots : List Value)
    (context : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop where
  sourceEvaluation :
    EvalLet (model primitives.withConcreteBoxing)
      source resultType (.reset objectFields objectId)
      sourceResetState sourceResult
  targetEvaluation :
    ExplicitLetPlan.Evaluation primitives
      (ExplicitLetPlan.resetDirect
        objectFields objectId resultId binderName resultType)
      target
      (targetResetState.write resultId targetResult)
      targetResult
  sourceHeapBelowNext :
    (sourceResetState.write resultId sourceResult).HeapBelowNext
  sourceHeapClosed :
    (sourceResetState.write resultId sourceResult).HeapClosed
  targetWellFormed :
    (targetResetState.write resultId targetResult).WellFormed
      RuntimeLimits.lean64
  targetSynchronous :
    (targetResetState.write resultId targetResult).SynchronousHeap
  sourceOwnership :
    (sourceResetState.write resultId sourceResult).OwnershipBalanced
      sourceRoots []
  targetOwnership :
    (targetResetState.write resultId targetResult).OwnershipBalanced
      targetRoots []
  sourceValuesBelow :
    ExplicitValueContext.SourceBelow
      (sourceResetState.write resultId sourceResult)
      ({
        sourceId := resultId
        targetId := resultId
        targetType := resultType
        sourceType := resultType
      } :: context)
  relatedValues :
    (sourceResetState.write resultId sourceResult).RelatedValues
      primitives.byteOrder
      (targetResetState.write resultId targetResult)
      finalEmbedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := resultType
        sourceType := resultType
      } :: context)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (sourceResetState.write resultId sourceResult)
      (targetResetState.write resultId targetResult)
      finalEmbedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (targetResetState.write resultId targetResult)
      finalEmbedding resultType sourceResult targetResult

/--
The named reset refinement simulates the real retained declaration.
-/
theorem resetSimulation_exists
    {primitives : Primitives}
    {source target sourceResetState : State}
    {embedding : AddressEmbedding source.next target.next}
    {objectFields : Nat}
    {objectId resultId : FVarId}
    {binderName : Name}
    {resultType : Expr}
    {context : ExplicitValueContext}
    {sourceResult : Value}
    (hsourceEvaluation :
      EvalLet (model primitives.withConcreteBoxing)
        source resultType (.reset objectFields objectId)
        sourceResetState sourceResult)
    (hobjectBinding :
      ({
        sourceId := objectId
        targetId := objectId
        targetType := ImpureType.tobject
      } : ExplicitValueBinding) ∈ context)
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hsourceValues :
      ExplicitValueContext.SourceBelow source context)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (hresources :
      ∀ {sourceObject targetObject},
        source.read objectId = some sourceObject →
        target.read objectId = some targetObject →
        ExplicitValueRelation primitives.byteOrder target embedding
          ImpureType.tobject sourceObject targetObject →
        ExplicitResetResources primitives.byteOrder
          source target embedding context sourceObject targetObject)
    (hrefinement :
      ExplicitResetRefinement primitives) :
    ∃ targetResetState targetResult sourceRoots targetRoots,
      ∃ finalEmbedding :
          AddressEmbedding sourceResetState.next targetResetState.next,
        ExplicitResetSimulation primitives
          source target sourceResetState targetResetState
          embedding finalEmbedding objectFields objectId resultId
          binderName resultType sourceRoots targetRoots context
          sourceResult targetResult := by
  obtain
      ⟨sourceObject, hsourceRead, hsourceReset⟩ :=
    evalLet_reset_data hsourceEvaluation
  obtain
      ⟨sourceObject', targetObject, hsourceRead',
        htargetRead, hobjectRelation⟩ :=
    hrelated _ hobjectBinding
  have hsourceObject : sourceObject' = sourceObject :=
    Option.some.inj (hsourceRead'.symm.trans hsourceRead)
  subst sourceObject'
  obtain
      ⟨boundedObject, hboundedRead, hobjectBelow⟩ :=
    hsourceValues _ hobjectBinding
  have hboundedObject : boundedObject = sourceObject :=
    Option.some.inj (hboundedRead.symm.trans hsourceRead)
  subst boundedObject
  let resources :=
    hresources hsourceRead htargetRead hobjectRelation
  obtain
      ⟨targetResetState, targetResult, finalEmbedding,
        htargetReset, hsourceResetBelow, hsourceResetClosed,
        htargetResetState, htargetSynchronous,
        hsourceOwnership, htargetOwnership,
        hsourceResetValues, hresetRelated,
        hresetCorrespondence, hsourceResultBelow, hresultRelation⟩ :=
    hrefinement.simulate (resultType := resultType)
      hrelated hsourceBelow hsourceClosed htarget hsourceValues
      hcorrespondence hobjectBelow hobjectRelation resources hsourceReset
  have htargetLet :
      EvalLet (model primitives.withConcreteBoxing)
        target resultType (.reset objectFields objectId)
        targetResetState targetResult :=
    .reset htargetRead htargetReset
  have htargetEvaluation :
      ExplicitLetPlan.Evaluation primitives
        (ExplicitLetPlan.resetDirect
          objectFields objectId resultId binderName resultType)
        target
        (targetResetState.write resultId targetResult)
        targetResult :=
    .intro target .nil (.direct htargetLet)
  have hrelatedAfter :=
    hresetRelated.writePair
      (sourceType := resultType) hfreshResult hresultRelation
  have hresultAfter :=
    hresultRelation.writeTarget resultId targetResult
  exact
    ⟨targetResetState, targetResult,
      resources.sourceRoots, resources.targetRoots, finalEmbedding, {
      sourceEvaluation := hsourceEvaluation
      targetEvaluation := htargetEvaluation
      sourceHeapBelowNext :=
        hsourceResetBelow.write resultId sourceResult
      sourceHeapClosed :=
        hsourceResetClosed.write resultId sourceResult
      targetWellFormed :=
        htargetResetState.write resultId targetResult
      targetSynchronous := by
        change targetResetState.SynchronousHeap
        exact htargetSynchronous
      sourceOwnership := by
        change sourceResetState.OwnershipBalanced
          resources.sourceRoots []
        exact hsourceOwnership
      targetOwnership := by
        change targetResetState.OwnershipBalanced
          resources.targetRoots []
        exact htargetOwnership
      sourceValuesBelow :=
        ExplicitValueContext.SourceBelow.write
          (sourceType := resultType)
          hsourceResetValues hfreshResult hsourceResultBelow
      relatedValues := hrelatedAfter
      heapCorrespondence :=
        hresetCorrespondence.writePair
          resultId resultId sourceResult targetResult
      resultRelation := hresultAfter
    }⟩

/--
Paired allocation transports every related local whose source value points
below the old frontier.
-/
theorem State.RelatedValues.allocateBoth
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {context : ExplicitValueContext}
    (hrelated :
      source.RelatedValues byteOrder target embedding context)
    (hsourceValues :
      ExplicitValueContext.SourceBelow source context)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (sourceObject targetObject : HeapObject) :
    (source.allocate sourceObject).1.RelatedValues byteOrder
      (target.allocate targetObject).1 embedding.extend context := by
  intro binding hmem
  obtain
      ⟨sourceValue, targetValue, hsourceRead,
        htargetRead, hvalue⟩ :=
    hrelated binding hmem
  obtain ⟨boundedValue, hboundedRead, hbounded⟩ :=
    hsourceValues binding hmem
  have hsourceValue : boundedValue = sourceValue :=
    Option.some.inj (hboundedRead.symm.trans hsourceRead)
  subst boundedValue
  exact
    ⟨sourceValue, targetValue,
      by
        change source.read binding.sourceId = some sourceValue
        exact hsourceRead,
      by
        change target.read binding.targetId = some targetValue
        exact htargetRead,
      hvalue.allocateBoth_old hbounded htarget targetObject⟩

/-- The exact retained plan for one literal declaration. -/
def ExplicitLetPlan.literalDirect
    (literal : LitValue)
    (resultId : FVarId)
    (binderName : Name)
    (sourceType targetType : Expr) :
    ExplicitLetPlan
      {
        fvarId := resultId
        binderName := binderName
        type := sourceType
        value := .lit literal
      } where
  arguments := []
  targetDecl := {
    fvarId := resultId
    binderName := binderName
    type := targetType
    value := .lit literal
  }
  result := .direct
  shape := .retained trivial

/--
Concrete 64-bit literal cases retained by `ExplicitBoxing.visitLet`.

The natural-number split uses the modeled runtime boundary. Relating that
boundary to Lean's opaque `maxSmallNat` remains a separate
contract.
-/
inductive ExplicitLiteralReady : LitValue → Expr → Expr → Prop where
  | natImmediate
      (hsmall :
        value < smallNatBound RuntimeLimits.lean64) :
      ExplicitLiteralReady (.nat value)
        sourceType ImpureType.tagged
  | natMPZ
      (hlarge :
        smallNatBound RuntimeLimits.lean64 ≤ value) :
      ExplicitLiteralReady (.nat value) sourceType sourceType
  | string :
      ExplicitLiteralReady (.str text)
        sourceType ImpureType.tobject
  | uint8 :
      ExplicitLiteralReady (.uint8 value)
        ImpureType.uint8 ImpureType.uint8
  | uint16 :
      ExplicitLiteralReady (.uint16 value)
        ImpureType.uint16 ImpureType.uint16
  | uint32 :
      ExplicitLiteralReady (.uint32 value)
        ImpureType.uint32 ImpureType.uint32
  | uint64 :
      ExplicitLiteralReady (.uint64 value)
        ImpureType.uint64 ImpureType.uint64
  | usize :
      ExplicitLiteralReady (.usize value)
        ImpureType.usize ImpureType.usize

/--
Source-side type contract for literals before explicit boxing.
-/
inductive ExplicitLiteralSourceReady : LitValue → Expr → Prop where
  | nat :
      ExplicitLiteralSourceReady (.nat value) sourceType
  | string :
      ExplicitLiteralSourceReady (.str text) sourceType
  | uint8 :
      ExplicitLiteralSourceReady (.uint8 value) ImpureType.uint8
  | uint16 :
      ExplicitLiteralSourceReady (.uint16 value) ImpureType.uint16
  | uint32 :
      ExplicitLiteralSourceReady (.uint32 value) ImpureType.uint32
  | uint64 :
      ExplicitLiteralSourceReady (.uint64 value) ImpureType.uint64
  | usize :
      ExplicitLiteralSourceReady (.usize value) ImpureType.usize

/--
Public specification of the literal branch of the private `tryCorrectLetDeclType` helper of
Lean's `explicitBoxing` pass. It follows Lean 4.35, which tags a natural number literal up to
`Lean.maxSmallNat`; Lean 4.37 instead keeps the source type of a natural number literal for which
`Nat.isPossibleRef` holds (above `2 ^ 31 - 1`) and tags the smaller ones. For a string literal it
gives `tobject`, where Lean gives `object`.
-/
def explicitLiteralTargetType
    (sourceType : Expr) : LitValue → Expr
  | .nat value =>
      if value ≤ Lean.maxSmallNat then
        ImpureType.tagged
      else
        sourceType
  | .str _ =>
      ImpureType.tobject
  | .uint8 _ | .uint16 _ | .uint32 _ | .uint64 _ | .usize _ =>
      sourceType

/--
The literal type-selection specification produces exactly one of
the concrete retained-literal cases.
-/
theorem ExplicitLiteralSourceReady.target_ready
    {literal : LitValue}
    {sourceType : Expr}
    (hsource :
      ExplicitLiteralSourceReady literal sourceType)
    (hruntime :
      Lean64ImmediateNatContract) :
    ExplicitLiteralReady literal sourceType
      (explicitLiteralTargetType sourceType literal) := by
  cases hsource with
  | @nat value sourceType =>
      by_cases hsmall :
          value < smallNatBound RuntimeLimits.lean64
      · have hlean : value ≤ Lean.maxSmallNat :=
          (hruntime.small_iff value).2 hsmall
        simpa [explicitLiteralTargetType, hlean] using
          (ExplicitLiteralReady.natImmediate
            (sourceType := sourceType) hsmall)
      · have hlarge :
          smallNatBound RuntimeLimits.lean64 ≤ value :=
        Nat.le_of_not_gt hsmall
        have hlean : ¬ value ≤ Lean.maxSmallNat := by
          intro hvalue
          exact hsmall ((hruntime.small_iff value).1 hvalue)
        simpa [explicitLiteralTargetType, hlean] using
          (ExplicitLiteralReady.natMPZ
            (sourceType := sourceType) hlarge)
  | @string text sourceType =>
      simpa [explicitLiteralTargetType] using
        (ExplicitLiteralReady.string
          (sourceType := sourceType) (text := text))
  | @uint8 value =>
      simpa [explicitLiteralTargetType] using
        (ExplicitLiteralReady.uint8 (value := value))
  | @uint16 value =>
      simpa [explicitLiteralTargetType] using
        (ExplicitLiteralReady.uint16 (value := value))
  | @uint32 value =>
      simpa [explicitLiteralTargetType] using
        (ExplicitLiteralReady.uint32 (value := value))
  | @uint64 value =>
      simpa [explicitLiteralTargetType] using
        (ExplicitLiteralReady.uint64 (value := value))
  | @usize value =>
      simpa [explicitLiteralTargetType] using
        (ExplicitLiteralReady.usize (value := value))

/--
Checked source-to-target simulation for one retained literal.

The final embedding is unchanged for immediate values and extends by one
paired address for strings and arbitrary-precision naturals.
-/
structure ExplicitLiteralSimulation
    (primitives : Primitives)
    (source target sourceLiteralState targetLiteralState : State)
    (embedding : AddressEmbedding source.next target.next)
    (finalEmbedding :
      AddressEmbedding sourceLiteralState.next targetLiteralState.next)
    (literal : LitValue)
    (sourceType targetType : Expr)
    (resultId : FVarId)
    (binderName : Name)
    (context : ExplicitValueContext)
    (sourceResult targetResult : Value) : Prop where
  sourceEvaluation :
    EvalLet
      (model
        ((primitives.withConcreteLiteral RuntimeLimits.lean64)
          |>.withConcreteBoxing))
      source sourceType (.lit literal)
      sourceLiteralState sourceResult
  targetEvaluation :
    ExplicitLetPlan.Evaluation
      (primitives.withConcreteLiteral RuntimeLimits.lean64)
      (ExplicitLetPlan.literalDirect
        literal resultId binderName sourceType targetType)
      target
      (targetLiteralState.write resultId targetResult)
      targetResult
  sourceHeapBelowNext :
    (sourceLiteralState.write resultId sourceResult).HeapBelowNext
  sourceHeapClosed :
    (sourceLiteralState.write resultId sourceResult).HeapClosed
  targetWellFormed :
    (targetLiteralState.write resultId targetResult).WellFormed
      RuntimeLimits.lean64
  sourceValuesBelow :
    ExplicitValueContext.SourceBelow
      (sourceLiteralState.write resultId sourceResult)
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: context)
  relatedValues :
    (sourceLiteralState.write resultId sourceResult).RelatedValues
      primitives.byteOrder
      (targetLiteralState.write resultId targetResult)
      finalEmbedding
      ({
        sourceId := resultId
        targetId := resultId
        targetType := targetType
        sourceType := sourceType
      } :: context)
  heapCorrespondence :
    ExplicitHeapCorrespondence primitives.byteOrder
      (sourceLiteralState.write resultId sourceResult)
      (targetLiteralState.write resultId targetResult)
      finalEmbedding
  resultRelation :
    ExplicitValueRelation primitives.byteOrder
      (targetLiteralState.write resultId targetResult)
      finalEmbedding targetType sourceResult targetResult

/--
Every ready retained literal has a concrete source-to-target execution.
-/
theorem explicitLiteralSimulation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {literal : LitValue}
    {sourceType targetType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {context : ExplicitValueContext}
    (hready :
      ExplicitLiteralReady literal sourceType targetType)
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hsourceValues :
      ExplicitValueContext.SourceBelow source context)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding) :
    ∃ sourceLiteralState targetLiteralState sourceResult targetResult,
      ∃ finalEmbedding :
          AddressEmbedding sourceLiteralState.next
            targetLiteralState.next,
        ExplicitLiteralSimulation primitives
          source target sourceLiteralState targetLiteralState
          embedding finalEmbedding literal sourceType targetType
          resultId binderName context sourceResult targetResult := by
  cases hready with
  | @natImmediate value sourceType hsmall =>
      let value := Value.tagged value
      have hvalue :
          ExplicitValueRelation primitives.byteOrder target embedding
            ImpureType.tagged value value :=
        .tagged _
      exact
        ⟨source, target, value, value, embedding, {
          sourceEvaluation := .literal (.natImmediate hsmall)
          targetEvaluation :=
            .intro target .nil
              (.direct (.literal (.natImmediate hsmall)))
          sourceHeapBelowNext :=
            hsourceBelow.write resultId value
          sourceHeapClosed :=
            hsourceClosed.write resultId value
          targetWellFormed :=
            htarget.write resultId value
          sourceValuesBelow :=
            ExplicitValueContext.SourceBelow.write
              (sourceType := sourceType)
              hsourceValues hfreshResult trivial
          relatedValues :=
            hrelated.writePair
              (sourceType := sourceType) hfreshResult hvalue
          heapCorrespondence :=
            hcorrespondence.writePair
              resultId resultId value value
          resultRelation :=
            hvalue.writeTarget resultId value
        }⟩
  | @natMPZ value sourceType hlarge =>
      let object := HeapObject.initialMPZ value
      have hsourceObject :
          object.ReferencesBelow (source.next + 1) := by
        trivial
      have hobjects :
          ExplicitHeapObjectRelation primitives.byteOrder
            (target.allocate object).1 embedding.extend
            object object := by
        exact ExplicitHeapObjectRelation.initialMPZ value
      have hallocation :
          ExplicitObjectAllocationSimulation primitives.byteOrder
            source target embedding object object sourceType :=
        hcorrespondence.allocateObjects
          hsourceBelow hsourceClosed htarget hsourceObject
          (HeapObject.initialMPZ_valid value) hobjects
      have hsourceValues' :
          ExplicitValueContext.SourceBelow
            (source.allocate object).1 context :=
        ExplicitValueContext.SourceBelow.allocate
          hsourceValues object
      have hresultBelow :
          (source.allocate object).2.ReferencesBelow
            (source.allocate object).1.next := by
        simp [State.allocate, Value.ReferencesBelow]
      exact
        ⟨(source.allocate object).1,
          (target.allocate object).1,
          (source.allocate object).2,
          (target.allocate object).2,
          embedding.extend, {
            sourceEvaluation := .literal (.natMPZ hlarge)
            targetEvaluation :=
              .intro target .nil
                (.direct (.literal (.natMPZ hlarge)))
            sourceHeapBelowNext :=
              hallocation.sourceHeapBelowNext.write
                resultId (source.allocate object).2
            sourceHeapClosed :=
              hallocation.sourceHeapClosed.write
                resultId (source.allocate object).2
            targetWellFormed :=
              hallocation.targetWellFormed.write
                resultId (target.allocate object).2
            sourceValuesBelow :=
              ExplicitValueContext.SourceBelow.write
                (sourceType := sourceType)
                hsourceValues' hfreshResult hresultBelow
            relatedValues :=
              (hrelated.allocateBoth hsourceValues htarget object object)
                |>.writePair
                  (sourceType := sourceType)
                  hfreshResult hallocation.resultRelation
            heapCorrespondence :=
              hallocation.heapCorrespondence.writePair
                resultId resultId
                (source.allocate object).2
                (target.allocate object).2
            resultRelation :=
              hallocation.resultRelation.writeTarget
                resultId (target.allocate object).2
          }⟩
  | @string text sourceType =>
      let object := HeapObject.initialString text
      have hsourceObject :
          object.ReferencesBelow (source.next + 1) := by
        trivial
      have hobjects :
          ExplicitHeapObjectRelation primitives.byteOrder
            (target.allocate object).1 embedding.extend
            object object := by
        exact ExplicitHeapObjectRelation.initialString text
      have hallocation :
          ExplicitObjectAllocationSimulation primitives.byteOrder
            source target embedding object object ImpureType.tobject :=
        hcorrespondence.allocateObjects
          hsourceBelow hsourceClosed htarget hsourceObject
          (HeapObject.initialString_valid text) hobjects
      have hsourceValues' :
          ExplicitValueContext.SourceBelow
            (source.allocate object).1 context :=
        ExplicitValueContext.SourceBelow.allocate
          hsourceValues object
      have hresultBelow :
          (source.allocate object).2.ReferencesBelow
            (source.allocate object).1.next := by
        simp [State.allocate, Value.ReferencesBelow]
      exact
        ⟨(source.allocate object).1,
          (target.allocate object).1,
          (source.allocate object).2,
          (target.allocate object).2,
          embedding.extend, {
            sourceEvaluation := .literal .string
            targetEvaluation :=
              .intro target .nil
                (.direct (.literal .string))
            sourceHeapBelowNext :=
              hallocation.sourceHeapBelowNext.write
                resultId (source.allocate object).2
            sourceHeapClosed :=
              hallocation.sourceHeapClosed.write
                resultId (source.allocate object).2
            targetWellFormed :=
              hallocation.targetWellFormed.write
                resultId (target.allocate object).2
            sourceValuesBelow :=
              ExplicitValueContext.SourceBelow.write
                (sourceType := sourceType)
                hsourceValues' hfreshResult hresultBelow
            relatedValues :=
              (hrelated.allocateBoth hsourceValues htarget object object)
                |>.writePair
                  (sourceType := sourceType)
                  hfreshResult hallocation.resultRelation
            heapCorrespondence :=
              hallocation.heapCorrespondence.writePair
                resultId resultId
                (source.allocate object).2
                (target.allocate object).2
            resultRelation :=
              hallocation.resultRelation.writeTarget
                resultId (target.allocate object).2
          }⟩
  | @uint8 value =>
      let sourceValue := Value.scalar (.uint8 value)
      have hvalue :
          ExplicitValueRelation primitives.byteOrder target embedding
            ImpureType.uint8 sourceValue sourceValue :=
        .scalar (.direct .impureType)
      exact
        ⟨source, target, sourceValue, sourceValue, embedding, {
          sourceEvaluation := .literal .uint8
          targetEvaluation :=
            .intro target .nil (.direct (.literal .uint8))
          sourceHeapBelowNext :=
            hsourceBelow.write resultId sourceValue
          sourceHeapClosed :=
            hsourceClosed.write resultId sourceValue
          targetWellFormed :=
            htarget.write resultId sourceValue
          sourceValuesBelow :=
            ExplicitValueContext.SourceBelow.write
              (sourceType := ImpureType.uint8)
              hsourceValues hfreshResult trivial
          relatedValues :=
            hrelated.writePair
              (sourceType := ImpureType.uint8) hfreshResult hvalue
          heapCorrespondence :=
            hcorrespondence.writePair
              resultId resultId sourceValue sourceValue
          resultRelation :=
            hvalue.writeTarget resultId sourceValue
        }⟩
  | @uint16 value =>
      let sourceValue := Value.scalar (.uint16 value)
      have hvalue :
          ExplicitValueRelation primitives.byteOrder target embedding
            ImpureType.uint16 sourceValue sourceValue :=
        .scalar (.direct .impureType)
      exact
        ⟨source, target, sourceValue, sourceValue, embedding, {
          sourceEvaluation := .literal .uint16
          targetEvaluation :=
            .intro target .nil (.direct (.literal .uint16))
          sourceHeapBelowNext :=
            hsourceBelow.write resultId sourceValue
          sourceHeapClosed :=
            hsourceClosed.write resultId sourceValue
          targetWellFormed :=
            htarget.write resultId sourceValue
          sourceValuesBelow :=
            ExplicitValueContext.SourceBelow.write
              (sourceType := ImpureType.uint16)
              hsourceValues hfreshResult trivial
          relatedValues :=
            hrelated.writePair
              (sourceType := ImpureType.uint16) hfreshResult hvalue
          heapCorrespondence :=
            hcorrespondence.writePair
              resultId resultId sourceValue sourceValue
          resultRelation :=
            hvalue.writeTarget resultId sourceValue
        }⟩
  | @uint32 value =>
      let sourceValue := Value.scalar (.uint32 value)
      have hvalue :
          ExplicitValueRelation primitives.byteOrder target embedding
            ImpureType.uint32 sourceValue sourceValue :=
        .scalar (.direct .impureType)
      exact
        ⟨source, target, sourceValue, sourceValue, embedding, {
          sourceEvaluation := .literal .uint32
          targetEvaluation :=
            .intro target .nil (.direct (.literal .uint32))
          sourceHeapBelowNext :=
            hsourceBelow.write resultId sourceValue
          sourceHeapClosed :=
            hsourceClosed.write resultId sourceValue
          targetWellFormed :=
            htarget.write resultId sourceValue
          sourceValuesBelow :=
            ExplicitValueContext.SourceBelow.write
              (sourceType := ImpureType.uint32)
              hsourceValues hfreshResult trivial
          relatedValues :=
            hrelated.writePair
              (sourceType := ImpureType.uint32) hfreshResult hvalue
          heapCorrespondence :=
            hcorrespondence.writePair
              resultId resultId sourceValue sourceValue
          resultRelation :=
            hvalue.writeTarget resultId sourceValue
        }⟩
  | @uint64 value =>
      let sourceValue := Value.scalar (.uint64 value)
      have hvalue :
          ExplicitValueRelation primitives.byteOrder target embedding
            ImpureType.uint64 sourceValue sourceValue :=
        .scalar (.direct .impureType)
      exact
        ⟨source, target, sourceValue, sourceValue, embedding, {
          sourceEvaluation := .literal .uint64
          targetEvaluation :=
            .intro target .nil (.direct (.literal .uint64))
          sourceHeapBelowNext :=
            hsourceBelow.write resultId sourceValue
          sourceHeapClosed :=
            hsourceClosed.write resultId sourceValue
          targetWellFormed :=
            htarget.write resultId sourceValue
          sourceValuesBelow :=
            ExplicitValueContext.SourceBelow.write
              (sourceType := ImpureType.uint64)
              hsourceValues hfreshResult trivial
          relatedValues :=
            hrelated.writePair
              (sourceType := ImpureType.uint64) hfreshResult hvalue
          heapCorrespondence :=
            hcorrespondence.writePair
              resultId resultId sourceValue sourceValue
          resultRelation :=
            hvalue.writeTarget resultId sourceValue
        }⟩
  | @usize value =>
      let sourceValue := Value.scalar (.usize value)
      have hvalue :
          ExplicitValueRelation primitives.byteOrder target embedding
            ImpureType.usize sourceValue sourceValue :=
        .scalar (.direct .impureType)
      exact
        ⟨source, target, sourceValue, sourceValue, embedding, {
          sourceEvaluation := .literal .usize
          targetEvaluation :=
            .intro target .nil (.direct (.literal .usize))
          sourceHeapBelowNext :=
            hsourceBelow.write resultId sourceValue
          sourceHeapClosed :=
            hsourceClosed.write resultId sourceValue
          targetWellFormed :=
            htarget.write resultId sourceValue
          sourceValuesBelow :=
            ExplicitValueContext.SourceBelow.write
              (sourceType := ImpureType.usize)
              hsourceValues hfreshResult trivial
          relatedValues :=
            hrelated.writePair
              (sourceType := ImpureType.usize) hfreshResult hvalue
          heapCorrespondence :=
            hcorrespondence.writePair
              resultId resultId sourceValue sourceValue
          resultRelation :=
            hvalue.writeTarget resultId sourceValue
        }⟩

/--
Source-ready literals simulate at the exact target type selected
by `explicitLiteralTargetType`, which follows Lean 4.35's literal branch
(Lean 4.37 tags only the natural number literals up to `2 ^ 31 - 1`).
Besides the source readiness of the literal, it assumes
`Lean64ImmediateNatContract` (`Lean.maxSmallNat + 1` is the 64-bit runtime's
small-natural bound), a result name fresh for `context`, a source state whose
objects lie below `next` and reference only addresses below it, a value of every
source local of `context` in that state referencing only addresses below `next`,
a target state well formed for `RuntimeLimits.lean64`, and the related values
and heap correspondence of the two states under `embedding`.
-/
theorem ExplicitLiteralSourceReady.simulation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {literal : LitValue}
    {sourceType : Expr}
    {resultId : FVarId}
    {binderName : Name}
    {context : ExplicitValueContext}
    (hsource :
      ExplicitLiteralSourceReady literal sourceType)
    (hruntime :
      Lean64ImmediateNatContract)
    (hfreshResult :
      ExplicitValueContext.FreshFor context resultId resultId)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hsourceValues :
      ExplicitValueContext.SourceBelow source context)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding) :
    ∃ sourceLiteralState targetLiteralState sourceResult targetResult,
      ∃ finalEmbedding :
          AddressEmbedding sourceLiteralState.next
            targetLiteralState.next,
        ExplicitLiteralSimulation primitives
          source target sourceLiteralState targetLiteralState
          embedding finalEmbedding literal sourceType
          (explicitLiteralTargetType sourceType literal)
          resultId binderName context sourceResult targetResult :=
  explicitLiteralSimulation_exists
    (hsource.target_ready hruntime)
    hfreshResult hsourceBelow hsourceClosed htarget
    hsourceValues hrelated hcorrespondence

end Runtime

end CertiLean
