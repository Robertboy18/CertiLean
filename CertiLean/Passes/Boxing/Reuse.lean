/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Reset

/-!
# Explicit boxing of constructor reuse

Simulation of `ReuseEvaluation` under the explicit-boxing heap relation. A tagged reset
value makes reuse allocate a fresh constructor; a heap reset value has its object fields
replaced in place. `HeapObject.withReuse_referencesBelow` and
`ReuseEvaluation.preserves_heapClosed` show that both keep the source heap closed when the
new fields point below `next`. `ExplicitHeapObjectRelation.withReuse` shows that two related
constructor objects with the same `USize` and scalar regions stay related after the same
in-place reuse, given related new fields in the updated target heap.

`concreteReuse_simulation` matches one source reuse with a target reuse on the boxed fields.
Allocation extends the address embedding; in-place reuse keeps it and uses the ownership
and frame premises of `ExplicitReuseResources`. Afterwards the source heap is closed and
below `next`, the target is well formed for `RuntimeLimits.lean64`, and the local context,
the heap correspondence and the two result values are related.
`withConcreteReuse_explicitReuseRefinement` uses it to discharge the
`ExplicitReuseRefinement` contract for `Primitives.withConcreteReuse`.
`Passes.Boxing.Fields` imports this module.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean
open Lean.Compiler.LCNF

/-- Replacing constructor fields during reuse preserves source pointer closure. -/
theorem HeapObject.withReuse_referencesBelow
    (object : HeapObject) (info : CtorInfo) (updateHeader : Bool)
    (objectFields previousFields : List Value)
    (usizeFields : List UInt64) (scalarBytes : List UInt8)
    (hpayload :
      object.payload =
        .constructor previousFields usizeFields scalarBytes)
    (hfields : ValuesReferenceBelow next objectFields) :
    (object.withReuse info updateHeader objectFields).ReferencesBelow next := by
  cases updateHeader <;>
    simpa [HeapObject.withReuse, hpayload, HeapObject.ReferencesBelow,
      Payload.ReferencesBelow] using hfields

/-- Concrete reuse preserves source heap closure. -/
theorem ReuseEvaluation.preserves_heapClosed
    (hevaluation :
      ReuseEvaluation resetValue info updateHeader objectFields
        state state' result)
    (hstate : state.HeapClosed)
    (hfields : ValuesReferenceBelow state.next objectFields) :
    state'.HeapClosed := by
  cases hevaluation with
  | allocate =>
      apply State.HeapClosed.allocate hstate
      simpa [HeapObject.initialConstructor, HeapObject.ReferencesBelow,
        Payload.ReferencesBelow] using
        ValuesReferenceBelow.mono hfields (Nat.le_succ state.next)
  | inplace hlookup hpayload =>
      apply State.HeapClosed.replaceObject
        state _ _ hstate
      exact
        HeapObject.withReuse_referencesBelow
          _ _ _ _ _ _ _ hpayload hfields

/--
Matched in-place reuse preserves the exhaustive relation on the reused object.

The replacement field relation is stated in the post-target heap because
boxed scalar witnesses may depend on unrelated target allocations.
-/
theorem ExplicitHeapObjectRelation.withReuse
    (hobjects :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hsourcePayload :
      sourceObject.payload =
        .constructor sourcePrevious usizeFields scalarBytes)
    (htargetPayload :
      targetObject.payload =
        .constructor targetPrevious usizeFields scalarBytes)
    (hfields :
      ExplicitObjectValuesRelation byteOrder
        (target.replaceObject targetAddress <|
          targetObject.withReuse info updateHeader targetFields)
        embedding sourceFields targetFields) :
    ExplicitHeapObjectRelation byteOrder
      (target.replaceObject targetAddress <|
        targetObject.withReuse info updateHeader targetFields)
      embedding
      (sourceObject.withReuse info updateHeader sourceFields)
      (targetObject.withReuse info updateHeader targetFields) := by
  constructor
  · cases updateHeader with
    | false =>
        simpa [HeapObject.withReuse, hsourcePayload, htargetPayload] using
          hobjects.header_eq
    | true =>
        simp only [HeapObject.withReuse, hsourcePayload, htargetPayload,
          ↓reduceIte, Header.mk.injEq]
        exact
          ⟨congrArg Header.references hobjects.header_eq,
            trivial,
            congrArg Header.other hobjects.header_eq⟩
  · simpa [HeapObject.withReuse, hsourcePayload, htargetPayload] using
      (ExplicitPayloadRelation.constructor hfields)

/--
The concrete reuse transition simulates corresponding source and target
constructor fields.

Allocation extends the address embedding. In-place reuse keeps the embedding
fixed and consumes the explicit ownership/frame conditions above.
-/
theorem concreteReuse_simulation
    {byteOrder : ByteOrder}
    {source target sourceReuseState : State}
    {embedding : AddressEmbedding source.next target.next}
    {context : ExplicitValueContext}
    {sourceReset targetReset sourceResult : Value}
    {sourceFields targetFields : List Value}
    {info : CtorInfo}
    {updateHeader : Bool}
    {targetResultType : Expr}
    (hrelated :
      source.RelatedValues byteOrder target embedding context)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget : target.WellFormed RuntimeLimits.lean64)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hreset :
      ExplicitValueRelation byteOrder target embedding
        ImpureType.tobject sourceReset targetReset)
    (hsourceFields :
      ValuesReferenceBelow source.next sourceFields)
    (hfields :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceFields targetFields)
    (resources :
      ExplicitReuseResources byteOrder source target embedding context
        sourceReset targetReset targetFields info)
    (hevaluation :
      ReuseEvaluation sourceReset info updateHeader sourceFields
        source sourceReuseState sourceResult) :
    ∃ targetReuseState targetResult,
      ∃ finalEmbedding :
          AddressEmbedding sourceReuseState.next targetReuseState.next,
        ReuseEvaluation targetReset info updateHeader targetFields
            target targetReuseState targetResult ∧
        sourceReuseState.HeapBelowNext ∧
        sourceReuseState.HeapClosed ∧
        targetReuseState.WellFormed RuntimeLimits.lean64 ∧
        ExplicitValueContext.SourceBelow sourceReuseState context ∧
        sourceReuseState.RelatedValues byteOrder
          targetReuseState finalEmbedding context ∧
        ExplicitHeapCorrespondence byteOrder
          sourceReuseState targetReuseState finalEmbedding ∧
        ExplicitValueRelation byteOrder
          targetReuseState finalEmbedding targetResultType
          sourceResult targetResult := by
  cases hevaluation with
  | allocate hsize =>
      cases hreset with
      | tagged =>
          have hsimulation :=
            hcorrespondence.allocateConstructors
              hsourceBelow hsourceClosed htarget resources.ready
              hsize hsourceFields hfields
          have htargetSize :
              targetFields.length = info.size :=
            hfields.length_eq.symm.trans hsize
          exact
            ⟨(target.allocateConstructor info targetFields).1,
              (target.allocateConstructor info targetFields).2,
              embedding.extend, .allocate htargetSize,
              hsimulation.sourceHeapBelowNext,
              hsimulation.sourceHeapClosed,
              hsimulation.targetWellFormed,
              by
                apply ExplicitValueContext.SourceBelow.allocate
                  (source := source)
                  (context := context)
                exact resources.sourceValuesBelow,
              by
                simpa [State.allocateConstructor, State.allocate] using
                  hrelated.allocateBoth
                    resources.sourceValuesBelow htarget
                    (HeapObject.initialConstructor info sourceFields)
                    (HeapObject.initialConstructor info targetFields),
              hsimulation.heapCorrespondence,
              by
                change
                  ExplicitValueRelation byteOrder
                    (target.allocateConstructor info targetFields).1
                    embedding.extend targetResultType
                    (.heap source.next) (.heap target.next)
                simpa using
                  (ExplicitValueRelation.heap
                    (byteOrder := byteOrder)
                    (target :=
                      (target.allocateConstructor info targetFields).1)
                    (embedding := embedding.extend)
                    (targetType := targetResultType)
                    source.next)⟩
  | @inplace object address info' updateHeader' objectFields' state'
      previousFields usizeFields scalarBytes
      hlookup hpayload hpreviousSize hsize husize hscalar =>
      cases hreset with
      | heap =>
          obtain ⟨targetObject, htargetLookup, hobjects⟩ :=
            hcorrespondence.relates address object hlookup
          obtain ⟨targetPrevious, htargetPayload, hpreviousFields⟩ :=
            hobjects.constructor_data hpayload
          have htargetPreviousSize :
              targetPrevious.length = info.size :=
            hpreviousFields.length_eq.symm.trans hpreviousSize
          have htargetSize :
              targetFields.length = info.size :=
            hfields.length_eq.symm.trans hsize
          have htargetFields :
              ExplicitObjectValuesRelation byteOrder
                (target.replaceObject (embedding.toTarget address) <|
                  targetObject.withReuse info updateHeader targetFields)
                embedding sourceFields targetFields :=
            hfields.replaceTargetObject
              (embedding.toTarget address)
              (targetObject.withReuse info updateHeader targetFields)
              (resources.targetFieldsUnowned address rfl rfl)
          have hreplacement :
              ExplicitHeapObjectRelation byteOrder
                (target.replaceObject (embedding.toTarget address) <|
                  targetObject.withReuse info updateHeader targetFields)
                embedding
                (object.withReuse info updateHeader sourceFields)
                (targetObject.withReuse info updateHeader targetFields) :=
            hobjects.withReuse hpayload htargetPayload htargetFields
          have htargetEvaluation :
              ReuseEvaluation
                (.heap (embedding.toTarget address))
                info updateHeader targetFields target
                (target.replaceObject (embedding.toTarget address) <|
                  targetObject.withReuse info updateHeader targetFields)
                (.heap (embedding.toTarget address)) :=
            .inplace htargetLookup htargetPayload
              htargetPreviousSize htargetSize husize hscalar
          have hsourceReuseBelow :
              (source.replaceObject address <|
                object.withReuse info updateHeader sourceFields).HeapBelowNext :=
            ReuseEvaluation.preserves_heapBelowNext
              (.inplace hlookup hpayload hpreviousSize hsize husize hscalar)
              hsourceBelow
          have hsourceReuseClosed :
              (source.replaceObject address <|
                object.withReuse info updateHeader sourceFields).HeapClosed :=
            ReuseEvaluation.preserves_heapClosed
              (.inplace hlookup hpayload hpreviousSize hsize husize hscalar)
              hsourceClosed hsourceFields
          have htargetReuseState :
              (target.replaceObject (embedding.toTarget address) <|
                targetObject.withReuse info updateHeader targetFields).WellFormed
                  RuntimeLimits.lean64 :=
            ReuseEvaluation.preserves_wellFormed
              htargetEvaluation htarget resources.ready
              hfields.target_allObjectValues
          have hreuseCorrespondence :
              ExplicitHeapCorrespondence byteOrder
                (source.replaceObject address <|
                  object.withReuse info updateHeader sourceFields)
                (target.replaceObject (embedding.toTarget address) <|
                  targetObject.withReuse info updateHeader targetFields)
                embedding :=
            hcorrespondence.replaceMapped hsourceBelow
              htarget.heapBelowNext resources.targetSynchronous hlookup
              (resources.targetHeapUnowned address rfl rfl)
              (object.withReuse info updateHeader sourceFields)
              (targetObject.withReuse info updateHeader targetFields)
              hreplacement
          obtain ⟨hsourceValues, hreuseRelated⟩ :=
            resources.contextFrame hsourceReuseBelow hreuseCorrespondence
              (fun fvarId =>
                ReuseEvaluation.preserves_read
                  (.inplace hlookup hpayload hpreviousSize hsize
                    husize hscalar) fvarId)
              (fun fvarId =>
                ReuseEvaluation.preserves_read htargetEvaluation fvarId)
              (fun _ => rfl)
          exact
            ⟨(target.replaceObject (embedding.toTarget address) <|
                targetObject.withReuse info updateHeader targetFields),
              .heap (embedding.toTarget address),
              embedding, htargetEvaluation,
              hsourceReuseBelow, hsourceReuseClosed,
              htargetReuseState, hsourceValues, hreuseRelated,
              hreuseCorrespondence,
              ExplicitValueRelation.heap address⟩

/--
The concrete reuse relation discharges the pass refinement
contract when supplied with the site-specific layout, ownership, and
liveness resources carried by `ExplicitReuseResources`.
-/
theorem withConcreteReuse_explicitReuseRefinement
    (primitives : Primitives) :
    ExplicitReuseRefinement primitives.withConcreteReuse := by
  constructor
  intro source target sourceReuseState embedding context
    sourceReset targetReset sourceFields targetFields sourceResult
    targetResultType info updateHeader
    hrelated hsourceBelow hsourceClosed htarget hcorrespondence
    _ hreset hsourceFields hfields resources hevaluation
  change
    ReuseEvaluation sourceReset info updateHeader sourceFields
      source sourceReuseState sourceResult at hevaluation
  change
    ∃ targetReuseState targetResult,
      ∃ finalEmbedding :
          AddressEmbedding sourceReuseState.next targetReuseState.next,
        ReuseEvaluation targetReset info updateHeader targetFields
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
  obtain
      ⟨targetReuseState, targetResult, finalEmbedding,
        htargetEvaluation, hsourceReuseBelow, hsourceReuseClosed,
        htargetReuseState, _, hreuseRelated, hreuseCorrespondence,
        hresultRelation⟩ :=
    concreteReuse_simulation
      (targetResultType := targetResultType)
      hrelated hsourceBelow hsourceClosed
      htarget hcorrespondence hreset hsourceFields hfields
      resources hevaluation
  exact
    ⟨targetReuseState, targetResult, finalEmbedding,
      htargetEvaluation, hsourceReuseBelow, hsourceReuseClosed,
      htargetReuseState, hreuseRelated, hreuseCorrespondence,
      hresultRelation⟩

end CertiLean.Runtime
