/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Reuse

/-!
# Explicit boxing of `USize` and scalar field writes

Simulation of the in-place writes `USizeSet` and `ScalarSet` under the explicit-boxing heap
relation. `ExplicitMutationResources` holds what one write to a mapped constructor object
needs: a synchronous target heap, no owning references to the target object inside the
target heap, and a frame condition that re-establishes the local context after the write.

For each kind of write the module shows that local reads are unchanged and the source heap
stays closed (`USizeSet.preserves_read`, `USizeSet.preserves_heapClosed`,
`ScalarSet.preserves_read`, `ScalarSet.preserves_heapClosed`), and that related constructor
objects stay related after the same write (`ExplicitHeapObjectRelation.withUSizeField`,
`ExplicitHeapObjectRelation.withScalarBytes`). `concreteUSizeSet_simulation` and
`concreteScalarSet_simulation` match one source write with the same write on the mapped
target object. The source value is a scalar of the field type, which rules out the boxed
case of the value relation, so the target writes the same scalar. Afterwards the source heap
is closed and below `next`, the target is well formed for `RuntimeLimits.lean64`, and the
local context and the heap correspondence are related. `Passes.Boxing.Preservation` applies
both theorems through `ExplicitCastPlan.Simulation.afterWrite_nonempty` in the write cases.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean
open Lean.Compiler.LCNF

/--
Site-specific resources for mutating one mapped constructor object.

The ownership premise protects boxed scalar witnesses elsewhere in the
target heap. The frame premise protects the flow-sensitive local context.
-/
structure ExplicitMutationResources
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (context : ExplicitValueContext)
    (sourceObject targetObject : Value) : Prop where
  targetSynchronous : target.SynchronousHeap
  targetHeapUnowned :
    ∀ address,
      sourceObject = .heap address →
      targetObject = .heap (embedding.toTarget address) →
      target.heapOwnedCount (embedding.toTarget address) = 0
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

/-- Replacing a machine-word field leaves local reads unchanged. -/
theorem USizeSet.preserves_read
    (hset : USizeSet object index value state state')
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hset
  rfl

/-- Replacing a machine-word field preserves source pointer closure. -/
theorem USizeSet.preserves_heapClosed
    (hset : USizeSet object index value state state')
    (hstate : state.HeapClosed) :
    state'.HeapClosed := by
  cases hset with
  | constructor hlookup hpayload =>
      apply State.HeapClosed.replaceObject
        state _ _ hstate
      simpa [HeapObject.ReferencesBelow,
        HeapObject.withUSizeField, Payload.ReferencesBelow,
        hpayload] using
        hstate _ _ hlookup

/-- Related constructor objects remain related after the same USize write. -/
theorem ExplicitHeapObjectRelation.withUSizeField
    (hobjects :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hsourcePayload :
      sourceObject.payload =
        .constructor sourceFields usizeFields scalarBytes)
    (htargetPayload :
      targetObject.payload =
        .constructor targetFields usizeFields scalarBytes)
    (hfields :
      ExplicitObjectValuesRelation byteOrder
        (target.replaceObject targetAddress <|
          targetObject.withUSizeField fieldIndex value)
        embedding sourceFields targetFields) :
    ExplicitHeapObjectRelation byteOrder
      (target.replaceObject targetAddress <|
        targetObject.withUSizeField fieldIndex value)
      embedding
      (sourceObject.withUSizeField fieldIndex value)
      (targetObject.withUSizeField fieldIndex value) where
  header_eq := by
    simpa [HeapObject.withUSizeField,
      hsourcePayload, htargetPayload] using hobjects.header_eq
  payload := by
    simpa [HeapObject.withUSizeField,
      hsourcePayload, htargetPayload] using
      (ExplicitPayloadRelation.constructor hfields)

/--
One concrete USize write is simulated on the mapped target object.

The returned target transition and invariants are sufficient to construct
the recursive `ExplicitCodePlan.Simulation.usizeSet` branch.
-/
theorem concreteUSizeSet_simulation
    {byteOrder : ByteOrder}
    {source target sourceSetState : State}
    {embedding : AddressEmbedding source.next target.next}
    {context : ExplicitValueContext}
    {sourceObject targetObject sourceValue targetValue : Value}
    {index : Nat}
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget : target.WellFormed RuntimeLimits.lean64)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hobject :
      ExplicitValueRelation byteOrder target embedding
        ImpureType.tobject sourceObject targetObject)
    (hvalue :
      ExplicitValueRelation byteOrder target embedding
        ImpureType.usize sourceValue targetValue)
    (resources :
      ExplicitMutationResources byteOrder source target embedding
        context sourceObject targetObject)
    (hsourceSet :
      USizeSet sourceObject index sourceValue
        source sourceSetState) :
    ∃ targetSetState,
      ∃ finalEmbedding :
          AddressEmbedding sourceSetState.next targetSetState.next,
        USizeSet targetObject index targetValue target targetSetState ∧
        sourceSetState.HeapBelowNext ∧
        sourceSetState.HeapClosed ∧
        targetSetState.WellFormed RuntimeLimits.lean64 ∧
        ExplicitValueContext.SourceBelow sourceSetState context ∧
        sourceSetState.RelatedValues byteOrder
          targetSetState finalEmbedding context ∧
        ExplicitHeapCorrespondence byteOrder
          sourceSetState targetSetState finalEmbedding := by
  cases hsourceSet with
  | constructor hlookup hpayload hbase hindex =>
      rename_i object address value objectFields usizeFields scalarBytes
      cases hobject with
      | heap =>
          obtain ⟨targetHeapObject, htargetLookup, hobjects⟩ :=
            hcorrespondence.relates address object hlookup
          obtain ⟨targetFields, htargetPayload, hfields⟩ :=
            hobjects.constructor_data hpayload
          cases hvalue with
          | scalar hrepresentation =>
              cases hrepresentation with
              | direct htype =>
                  have htargetBase :
                      targetFields.length ≤ index := by
                    simpa [hfields.length_eq] using hbase
                  have htargetIndex :
                      index - targetFields.length < usizeFields.length := by
                    simpa [hfields.length_eq] using hindex
                  have hfieldIndex :
                      index - targetFields.length =
                        index - objectFields.length := by
                    simp [hfields.length_eq]
                  let targetSetState :=
                    target.replaceObject
                      (embedding.toTarget address) <|
                        targetHeapObject.withUSizeField
                          (index - objectFields.length) value
                  have htargetSet :
                      USizeSet
                        (.heap (embedding.toTarget address))
                        index (.scalar (.usize value))
                        target targetSetState :=
                    by
                      simpa [targetSetState, hfieldIndex] using
                        (USizeSet.constructor htargetLookup
                          htargetPayload htargetBase htargetIndex)
                  have htargetFields :
                      ExplicitObjectValuesRelation byteOrder
                        targetSetState embedding
                        objectFields targetFields := by
                    apply hfields.replaceTargetObject
                    have hchildren :
                        targetHeapObject.payload.synchronousChildren? =
                          some targetFields := by
                      simp [htargetPayload,
                        Payload.synchronousChildren?]
                    exact target.ownedAddressCount_children_eq_zero
                      htarget.heapBelowNext htargetLookup hchildren
                      (resources.targetHeapUnowned address rfl rfl)
                  have hreplacement :
                      ExplicitHeapObjectRelation byteOrder
                        targetSetState embedding
                        (object.withUSizeField
                          (index - objectFields.length) value)
                        (targetHeapObject.withUSizeField
                          (index - objectFields.length) value) := by
                    simpa [targetSetState, hfieldIndex] using
                      hobjects.withUSizeField
                        hpayload htargetPayload htargetFields
                  let sourceSetState' :=
                    source.replaceObject address <|
                      object.withUSizeField
                        (index - objectFields.length) value
                  have hsourceSetBelow :
                      sourceSetState'.HeapBelowNext :=
                    State.replaceObject_heapBelowNext
                      source address object
                        (object.withUSizeField
                          (index - objectFields.length) value)
                      hsourceBelow hlookup
                  have hsourceSetClosed :
                      sourceSetState'.HeapClosed :=
                    USizeSet.preserves_heapClosed
                      (.constructor hlookup hpayload hbase hindex)
                      hsourceClosed
                  have htargetSetWellFormed :
                      targetSetState.WellFormed
                        RuntimeLimits.lean64 :=
                    htargetSet.preserves_wellFormed htarget
                  have hsetCorrespondence :
                      ExplicitHeapCorrespondence byteOrder
                        sourceSetState' targetSetState embedding :=
                    hcorrespondence.replaceMapped hsourceBelow
                      htarget.heapBelowNext
                      resources.targetSynchronous hlookup
                      (resources.targetHeapUnowned address rfl rfl)
                      (object.withUSizeField
                        (index - objectFields.length) value)
                      (targetHeapObject.withUSizeField
                        (index - objectFields.length) value)
                      hreplacement
                  obtain ⟨hsourceValues', hrelated'⟩ :=
                    resources.contextFrame
                      hsourceSetBelow hsetCorrespondence
                      (fun _ => rfl) (fun _ => rfl)
                      (fun _ => rfl)
                  exact
                    ⟨targetSetState, embedding, htargetSet,
                      hsourceSetBelow, hsourceSetClosed,
                      htargetSetWellFormed,
                      hsourceValues', hrelated',
                      hsetCorrespondence⟩
              | boxed hscalar _ =>
                  have hscalarType :
                      isScalarForExplicitBoxing
                        ImpureType.usize = true := rfl
                  rw [hscalar] at hscalarType
                  contradiction

/-- Replacing scalar bytes leaves local reads unchanged. -/
theorem ScalarSet.preserves_read
    (hset :
      ScalarSet byteOrder object wordIndex offset value type state state')
    (fvarId : FVarId) :
    state'.read fvarId = state.read fvarId := by
  cases hset
  rfl

/-- Replacing scalar bytes preserves source pointer closure. -/
theorem ScalarSet.preserves_heapClosed
    (hset :
      ScalarSet byteOrder object wordIndex offset value type state state')
    (hstate : state.HeapClosed) :
    state'.HeapClosed := by
  cases hset with
  | constructor hlookup hpayload =>
      apply State.HeapClosed.replaceObject
        state _ _ hstate
      simpa [HeapObject.ReferencesBelow,
        HeapObject.withScalarBytes, Payload.ReferencesBelow,
        hpayload] using
        hstate _ _ hlookup

/-- Related constructor objects remain related after the same scalar write. -/
theorem ExplicitHeapObjectRelation.withScalarBytes
    (hobjects :
      ExplicitHeapObjectRelation byteOrder target embedding
        sourceObject targetObject)
    (hsourcePayload :
      sourceObject.payload =
        .constructor sourceFields usizeFields scalarBytes)
    (htargetPayload :
      targetObject.payload =
        .constructor targetFields usizeFields scalarBytes)
    (hfields :
      ExplicitObjectValuesRelation byteOrder
        (target.replaceObject targetAddress <|
          targetObject.withScalarBytes offset bytes)
        embedding sourceFields targetFields) :
    ExplicitHeapObjectRelation byteOrder
      (target.replaceObject targetAddress <|
        targetObject.withScalarBytes offset bytes)
      embedding
      (sourceObject.withScalarBytes offset bytes)
      (targetObject.withScalarBytes offset bytes) where
  header_eq := by
    simpa [HeapObject.withScalarBytes,
      hsourcePayload, htargetPayload] using hobjects.header_eq
  payload := by
    simpa [HeapObject.withScalarBytes,
      hsourcePayload, htargetPayload] using
      (ExplicitPayloadRelation.constructor hfields)

/--
One concrete scalar write is simulated on the mapped target
constructor object.

The scalar type and encoded bytes are fixed by the source transition. The
returned target transition is therefore the exact native-order write selected
by the emitter.
-/
theorem concreteScalarSet_simulation
    {byteOrder : ByteOrder}
    {source target sourceSetState : State}
    {embedding : AddressEmbedding source.next target.next}
    {context : ExplicitValueContext}
    {sourceObject targetObject sourceValue targetValue : Value}
    {wordIndex offset : Nat}
    {type : Expr}
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htarget : target.WellFormed RuntimeLimits.lean64)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hobject :
      ExplicitValueRelation byteOrder target embedding
        ImpureType.tobject sourceObject targetObject)
    (hvalue :
      ExplicitValueRelation byteOrder target embedding
        type sourceValue targetValue)
    (resources :
      ExplicitMutationResources byteOrder source target embedding
        context sourceObject targetObject)
    (hsourceSet :
      ScalarSet byteOrder sourceObject wordIndex offset sourceValue type
        source sourceSetState) :
    ∃ targetSetState,
      ∃ finalEmbedding :
          AddressEmbedding sourceSetState.next targetSetState.next,
        ScalarSet byteOrder targetObject wordIndex offset targetValue type
          target targetSetState ∧
        sourceSetState.HeapBelowNext ∧
        sourceSetState.HeapClosed ∧
        targetSetState.WellFormed RuntimeLimits.lean64 ∧
        ExplicitValueContext.SourceBelow sourceSetState context ∧
        sourceSetState.RelatedValues byteOrder
          targetSetState finalEmbedding context ∧
        ExplicitHeapCorrespondence byteOrder
          sourceSetState targetSetState finalEmbedding := by
  cases hsourceSet with
  | constructor hlookup hpayload hindex htype hbytes hbound =>
      rename_i object bytes address scalar objectFields usizeFields
        scalarBytes
      cases hobject with
      | heap =>
          obtain ⟨targetHeapObject, htargetLookup, hobjects⟩ :=
            hcorrespondence.relates address object hlookup
          obtain ⟨targetFields, htargetPayload, hfields⟩ :=
            hobjects.constructor_data hpayload
          cases hvalue with
          | scalar hrepresentation =>
              cases hrepresentation with
              | direct _ =>
                  have htargetIndex :
                      wordIndex =
                        targetFields.length + usizeFields.length := by
                    simpa [hfields.length_eq] using hindex
                  let targetSetState :=
                    target.replaceObject
                      (embedding.toTarget address) <|
                        targetHeapObject.withScalarBytes offset bytes
                  have htargetSet :
                      ScalarSet byteOrder
                        (.heap (embedding.toTarget address))
                        wordIndex offset (.scalar scalar) type
                        target targetSetState := by
                    exact
                      ScalarSet.constructor htargetLookup
                        htargetPayload htargetIndex htype hbytes hbound
                  have htargetFields :
                      ExplicitObjectValuesRelation byteOrder
                        targetSetState embedding
                        objectFields targetFields := by
                    apply hfields.replaceTargetObject
                    have hchildren :
                        targetHeapObject.payload.synchronousChildren? =
                          some targetFields := by
                      simp [htargetPayload,
                        Payload.synchronousChildren?]
                    exact target.ownedAddressCount_children_eq_zero
                      htarget.heapBelowNext htargetLookup hchildren
                      (resources.targetHeapUnowned address rfl rfl)
                  have hreplacement :
                      ExplicitHeapObjectRelation byteOrder
                        targetSetState embedding
                        (object.withScalarBytes offset bytes)
                        (targetHeapObject.withScalarBytes offset bytes) := by
                    exact hobjects.withScalarBytes
                      hpayload htargetPayload htargetFields
                  let sourceSetState' :=
                    source.replaceObject address <|
                      object.withScalarBytes offset bytes
                  have hsourceSetBelow :
                      sourceSetState'.HeapBelowNext :=
                    State.replaceObject_heapBelowNext
                      source address object
                        (object.withScalarBytes offset bytes)
                      hsourceBelow hlookup
                  have hsourceSetClosed :
                      sourceSetState'.HeapClosed :=
                    ScalarSet.preserves_heapClosed
                      (.constructor hlookup hpayload hindex
                        htype hbytes hbound)
                      hsourceClosed
                  have htargetSetWellFormed :
                      targetSetState.WellFormed
                        RuntimeLimits.lean64 :=
                    htargetSet.preserves_wellFormed htarget
                  have hsetCorrespondence :
                      ExplicitHeapCorrespondence byteOrder
                        sourceSetState' targetSetState embedding :=
                    hcorrespondence.replaceMapped hsourceBelow
                      htarget.heapBelowNext
                      resources.targetSynchronous hlookup
                      (resources.targetHeapUnowned address rfl rfl)
                      (object.withScalarBytes offset bytes)
                      (targetHeapObject.withScalarBytes offset bytes)
                      hreplacement
                  obtain ⟨hsourceValues', hrelated'⟩ :=
                    resources.contextFrame
                      hsourceSetBelow hsetCorrespondence
                      (fun _ => rfl) (fun _ => rfl)
                      (fun _ => rfl)
                  exact
                    ⟨targetSetState, embedding, htargetSet,
                      hsourceSetBelow, hsourceSetClosed,
                      htargetSetWellFormed,
                      hsourceValues', hrelated',
                      hsetCorrespondence⟩
              | boxed hboxed _ =>
                  have hscalarType :=
                    Scalar.impureType_isScalar scalar
                  rw [htype, hboxed] at hscalarType
                  contradiction

end CertiLean.Runtime
