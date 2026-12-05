/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Heap
import LeanCodegen.Passes.Boxing.Lets

/-!
# Explicit boxing of reference-count release and reset

Lockstep simulation of releases and resets under the explicit-boxing heap relation. A
non-final decrement or an uncounted release at a mapped address takes the same step in
the target (`ExplicitNonfinalReleaseSimulation`, `ExplicitUncountedReleaseSimulation`).
Worklist lemmas relate the synchronous children of related payloads and match tagged,
uncounted, non-final and final release steps, which yields
`ExplicitObjectValuesRelation.simulateRelease` for a complete synchronous release.
Further lemmas show that object replacement, erasure, field clearing, release and
`ResetEvaluation` keep the source heap closed.

Constructor-field release is then simulated for one field and for a consecutive field
prefix, each with arbitrary external roots. These results
give matching target resets for exclusive objects
(`ExplicitHeapCorrespondence.simulateExclusiveReset_withRoots`) and shared objects
(`ExplicitHeapCorrespondence.simulateSharedReset`).
`withConcreteReset_explicitResetRefinement` uses them to discharge the reset refinement
contract for the concrete runtime.
-/

namespace LeanCodegen.Runtime

open Lean

open Lean.Compiler.LCNF

/-- Checked lockstep result for one non-final mapped decrement. -/
inductive ExplicitNonfinalReleaseSimulation
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (address : Address)
    (sourceObject : HeapObject)
    (references : RefCount) : Prop where
  | intro
      (targetObject : HeapObject)
      (targetLookup :
        target.heap (embedding.toTarget address) = some targetObject)
      (targetDecrement :
        targetObject.header.references.decrementNonfinal =
          some references)
      (targetStep :
        SynchronousReleaseStep
          [.heap (embedding.toTarget address)] target []
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withReferences references))
      (heapCorrespondence :
        ExplicitHeapCorrespondence byteOrder
          (source.replaceObject address <|
            sourceObject.withReferences references)
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withReferences references)
          embedding)

/--
A non-final source decrement has the same concrete target step at the mapped
address and preserves the complete heap correspondence.
-/
theorem ExplicitHeapCorrespondence.decrementNonfinal
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsource :
      source.heap address = some sourceObject)
    (hdecrement :
      sourceObject.header.references.decrementNonfinal =
        some references) :
    ExplicitNonfinalReleaseSimulation byteOrder
      source target embedding address sourceObject references := by
  obtain ⟨targetObject, htarget, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsource
  have htargetDecrement :
      targetObject.header.references.decrementNonfinal =
        some references := by
    rw [hobjects.decrementNonfinal_eq]
    exact hdecrement
  exact .intro targetObject htarget htargetDecrement
    (.nonfinal htarget htargetDecrement)
    (hcorrespondence.replaceReferences
      hsourceBelow hsource htarget hobjects references)

/-- Checked lockstep result for one uncounted mapped release. -/
inductive ExplicitUncountedReleaseSimulation
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (address : Address)
    (sourceObject : HeapObject) : Prop where
  | intro
      (targetObject : HeapObject)
      (targetLookup :
        target.heap (embedding.toTarget address) = some targetObject)
      (targetReferences :
        targetObject.header.references = .uncounted)
      (targetStep :
        SynchronousReleaseStep
          [.heap (embedding.toTarget address)] target [] target)
      (heapCorrespondence :
        ExplicitHeapCorrespondence byteOrder source target embedding)

/--
An uncounted source release has the same state-neutral target step at the
mapped address.
-/
theorem ExplicitHeapCorrespondence.releaseUncounted
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsource :
      source.heap address = some sourceObject)
    (hreferences :
      sourceObject.header.references = .uncounted) :
    ExplicitUncountedReleaseSimulation byteOrder
      source target embedding address sourceObject := by
  obtain ⟨targetObject, htarget, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsource
  have htargetReferences :
      targetObject.header.references = .uncounted := by
    rw [hobjects.references_eq]
    exact hreferences
  exact .intro targetObject htarget htargetReferences
    (.uncounted htarget htargetReferences) hcorrespondence

/-- Related object-value lists compose under concatenation. -/
theorem ExplicitObjectValuesRelation.append
    (hleft :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceLeft targetLeft)
    (hright :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceRight targetRight) :
    ExplicitObjectValuesRelation byteOrder target embedding
      (sourceLeft ++ sourceRight) (targetLeft ++ targetRight) := by
  induction hleft with
  | nil =>
      exact hright
  | cons hhead _ ih =>
      exact .cons hhead ih

/-- Optional related object values remain related after conversion to lists. -/
theorem ExplicitOptionalValueRelation.toList
    (hvalue :
      ExplicitOptionalValueRelation byteOrder target embedding
        sourceValue targetValue) :
    ExplicitObjectValuesRelation byteOrder target embedding
      sourceValue.toList targetValue.toList := by
  cases hvalue with
  | none =>
      exact .nil
  | some hrelated =>
      exact .cons hrelated .nil

/-- Invert a related worklist whose source head is tagged. -/
theorem ExplicitObjectValuesRelation.tagged_cons_data
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.tagged payload :: sourceRest) targetValues) :
    ∃ targetRest,
      targetValues = .tagged payload :: targetRest ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceRest targetRest := by
  cases hvalues with
  | cons hhead htail =>
      cases hhead with
      | tagged =>
          exact ⟨_, rfl, htail⟩

/-- Invert a related worklist whose source head is a heap address. -/
theorem ExplicitObjectValuesRelation.heap_cons_data
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.heap address :: sourceRest) targetValues) :
    ∃ targetRest,
      targetValues =
          .heap (embedding.toTarget address) :: targetRest ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceRest targetRest := by
  cases hvalues with
  | cons hhead htail =>
      cases hhead with
      | heap =>
          exact ⟨_, rfl, htail⟩

/--
Synchronous children of related payloads are pointwise related in the same
worklist order.
-/
theorem ExplicitPayloadRelation.synchronousChildren
    (hpayload :
      ExplicitPayloadRelation byteOrder target embedding
        sourcePayload targetPayload)
    (hchildren :
      sourcePayload.synchronousChildren? = some sourceChildren) :
    ∃ targetChildren,
      targetPayload.synchronousChildren? = some targetChildren ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceChildren targetChildren := by
  cases hpayload with
  | constructor hfields =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨_, rfl, hfields⟩
  | promise =>
      simp [Payload.synchronousChildren?] at hchildren
  | closure hfixed =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨_, rfl, hfixed⟩
  | array helements =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨_, rfl, helements⟩
  | structArray =>
      simp [Payload.synchronousChildren?] at hchildren
  | scalarArray =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨[], rfl, .nil⟩
  | string =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨[], rfl, .nil⟩
  | mpz =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨[], rfl, .nil⟩
  | thunk hvalue hclosure =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact
        ⟨_, rfl, hvalue.toList.append hclosure.toList⟩
  | task =>
      simp [Payload.synchronousChildren?] at hchildren
  | ref hvalue =>
      simp [Payload.synchronousChildren?] at hchildren
      subst sourceChildren
      exact ⟨_, rfl, .cons hvalue .nil⟩
  | external =>
      simp [Payload.synchronousChildren?] at hchildren
  | reserved =>
      simp [Payload.synchronousChildren?] at hchildren

/-- Related tagged worklist heads take the same state-neutral release step. -/
theorem ExplicitObjectValuesRelation.releaseTagged
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.tagged payload :: sourceRest) targetValues) :
    ∃ targetRest,
      targetValues = .tagged payload :: targetRest ∧
        SynchronousReleaseStep targetValues target targetRest target ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceRest targetRest := by
  obtain ⟨targetRest, rfl, hrest⟩ :=
    hvalues.tagged_cons_data
  exact ⟨targetRest, rfl, .tagged _ _ _, hrest⟩

/--
Related uncounted worklist heads take matching state-neutral release steps.
-/
theorem ExplicitObjectValuesRelation.releaseUncounted
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.heap address :: sourceRest) targetValues)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsource :
      source.heap address = some sourceObject)
    (hreferences :
      sourceObject.header.references = .uncounted) :
    ∃ targetRest,
      targetValues =
          .heap (embedding.toTarget address) :: targetRest ∧
        SynchronousReleaseStep targetValues target targetRest target ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          sourceRest targetRest := by
  obtain ⟨targetRest, rfl, hrest⟩ :=
    hvalues.heap_cons_data
  cases hcorrespondence.releaseUncounted hsource hreferences with
  | intro _ htarget htargetReferences _ _ =>
      exact
        ⟨targetRest, rfl,
          .uncounted htarget htargetReferences, hrest⟩

/--
Related non-final worklist heads take matching decrements and preserve both
the remaining worklist relation and heap correspondence.
-/
theorem ExplicitObjectValuesRelation.releaseNonfinal
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.heap address :: sourceRest) targetValues)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsource :
      source.heap address = some sourceObject)
    (hdecrement :
      sourceObject.header.references.decrementNonfinal =
        some references) :
    ∃ targetRest targetObject,
      targetValues =
          .heap (embedding.toTarget address) :: targetRest ∧
        target.heap (embedding.toTarget address) = some targetObject ∧
        SynchronousReleaseStep targetValues target targetRest
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withReferences references) ∧
        ExplicitObjectValuesRelation byteOrder
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withReferences references)
          embedding sourceRest targetRest ∧
        ExplicitHeapCorrespondence byteOrder
          (source.replaceObject address <|
            sourceObject.withReferences references)
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withReferences references)
          embedding := by
  obtain ⟨targetRest, rfl, hrest⟩ :=
    hvalues.heap_cons_data
  cases hcorrespondence.decrementNonfinal
      hsourceBelow hsource hdecrement with
  | intro targetObject htarget htargetDecrement _ hpost =>
      exact
        ⟨targetRest, targetObject, rfl, htarget,
          .nonfinal htarget htargetDecrement,
          hrest.replaceTargetReferences htarget references,
          hpost⟩

/--
The final source release determines the same final target object and a
pointwise-related child worklist before either object is erased.
-/
theorem ExplicitObjectValuesRelation.releaseFinalCore
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.heap address :: sourceRest) targetValues)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsource :
      source.heap address = some sourceObject)
    (hfinal : sourceObject.header.references.Final)
    (hchildren :
      sourceObject.payload.synchronousChildren? =
        some sourceChildren) :
    ∃ targetRest targetObject targetChildren,
      targetValues =
          .heap (embedding.toTarget address) :: targetRest ∧
        target.heap (embedding.toTarget address) = some targetObject ∧
        targetObject.header.references.Final ∧
        targetObject.payload.synchronousChildren? =
          some targetChildren ∧
        SynchronousReleaseStep targetValues target
          (targetChildren ++ targetRest)
          (target.eraseObject (embedding.toTarget address)) ∧
        ExplicitObjectValuesRelation byteOrder target embedding
          (sourceChildren ++ sourceRest)
          (targetChildren ++ targetRest) := by
  obtain ⟨targetRest, rfl, hrest⟩ :=
    hvalues.heap_cons_data
  obtain ⟨targetObject, htarget, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsource
  have htargetFinal :
      targetObject.header.references.Final := by
    rw [hobjects.references_eq]
    exact hfinal
  obtain ⟨targetChildren, htargetChildren, hchildrenRelation⟩ :=
    hobjects.payload.synchronousChildren hchildren
  exact
    ⟨targetRest, targetObject, targetChildren, rfl,
      htarget, htargetFinal, htargetChildren,
      .final htarget htargetFinal htargetChildren,
      hchildrenRelation.append hrest⟩

/--
Under target ownership balance, a final mapped release preserves both the
post-erasure worklist relation and the complete heap correspondence.
-/
theorem ExplicitObjectValuesRelation.releaseFinal
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        (.heap address :: sourceRest) targetValues)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (htargetBelow : target.HeapBelowNext)
    (htargetSynchronous : target.SynchronousHeap)
    (hsource :
      source.heap address = some sourceObject)
    (hfinal : sourceObject.header.references.Final)
    (hchildren :
      sourceObject.payload.synchronousChildren? =
        some sourceChildren)
    (hbalanced :
      target.OwnershipBalanced targetRoots targetValues) :
    ∃ targetRest targetObject targetChildren,
      targetValues =
          .heap (embedding.toTarget address) :: targetRest ∧
        target.heap (embedding.toTarget address) = some targetObject ∧
        targetObject.header.references.Final ∧
        targetObject.payload.synchronousChildren? =
          some targetChildren ∧
        SynchronousReleaseStep targetValues target
          (targetChildren ++ targetRest)
          (target.eraseObject (embedding.toTarget address)) ∧
        ExplicitObjectValuesRelation byteOrder
          (target.eraseObject (embedding.toTarget address))
          embedding
          (sourceChildren ++ sourceRest)
          (targetChildren ++ targetRest) ∧
        ExplicitHeapCorrespondence byteOrder
          (source.eraseObject address)
          (target.eraseObject (embedding.toTarget address))
          embedding := by
  obtain
      ⟨targetRest, targetObject, targetChildren,
        htargetValues, htarget, htargetFinal,
        htargetChildren, htargetStep, hpostValues⟩ :=
    hvalues.releaseFinalCore
      hcorrespondence hsource hfinal hchildren
  subst targetValues
  have howners :=
    SynchronousReleaseStep.final_has_no_other_owners
      targetRoots targetRest target
      (embedding.toTarget address) targetObject
      hbalanced htarget htargetFinal
  have htargetHeapOwned :
      target.heapOwnedCount
        (embedding.toTarget address) = 0 :=
    howners.2.1
  have htargetChildrenOwned :
      ownedAddressCount (embedding.toTarget address)
        targetChildren = 0 :=
    target.ownedAddressCount_children_eq_zero
      htargetBelow htarget htargetChildren htargetHeapOwned
  have htargetWorklistOwned :
      ownedAddressCount (embedding.toTarget address)
        (targetChildren ++ targetRest) = 0 := by
    rw [ownedAddressCount_append,
      htargetChildrenOwned, howners.2.2]
  exact
    ⟨targetRest, targetObject, targetChildren, rfl,
      htarget, htargetFinal, htargetChildren, htargetStep,
      hpostValues.eraseTargetObject
        (embedding.toTarget address) htargetWorklistOwned,
      hcorrespondence.eraseMapped
        hsourceBelow htargetBelow htargetSynchronous
        hsource htargetHeapOwned⟩

/--
One synchronous source release step has a matching target step that preserves
the complete value, heap, ownership, and runtime invariants.
-/
theorem ExplicitObjectValuesRelation.simulateReleaseStep
    {source target source' : State}
    {embedding : AddressEmbedding source.next target.next}
    (hstep :
      SynchronousReleaseStep sourceValues source sourceValues' source')
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (htargetWellFormed :
      target.WellFormed RuntimeLimits.lean64)
    (htargetSynchronous : target.SynchronousHeap)
    (hbalanced :
      target.OwnershipBalanced targetRoots targetValues) :
    ∃ targetValues' target',
      ∃ embedding' : AddressEmbedding source'.next target'.next,
      SynchronousReleaseStep targetValues target targetValues' target' ∧
        ExplicitObjectValuesRelation byteOrder target' embedding'
          sourceValues' targetValues' ∧
        ExplicitHeapCorrespondence byteOrder
          source' target' embedding' ∧
        source'.HeapBelowNext ∧
        target'.WellFormed RuntimeLimits.lean64 ∧
        target'.SynchronousHeap ∧
        target'.OwnershipBalanced targetRoots targetValues' ∧
        ∀ address,
          embedding'.toTarget address = embedding.toTarget address := by
  cases hstep with
  | tagged =>
      obtain ⟨targetRest, rfl, htargetStep, htargetValues⟩ :=
        hvalues.releaseTagged
      exact
        ⟨targetRest, target, embedding, htargetStep, htargetValues,
          hcorrespondence, hsourceBelow, htargetWellFormed,
          htargetSynchronous,
          htargetStep.preserves_ownershipBalanced
            targetRoots _ _ _ _ htargetWellFormed hbalanced,
          by intro; rfl⟩
  | uncounted hsource hreferences =>
      obtain ⟨targetRest, rfl, htargetStep, htargetValues⟩ :=
        hvalues.releaseUncounted
          hcorrespondence hsource hreferences
      exact
        ⟨targetRest, target, embedding, htargetStep, htargetValues,
          hcorrespondence, hsourceBelow, htargetWellFormed,
          htargetSynchronous,
          htargetStep.preserves_ownershipBalanced
            targetRoots _ _ _ _ htargetWellFormed hbalanced,
          by intro; rfl⟩
  | nonfinal hsource hdecrement =>
      obtain
          ⟨targetRest, targetObject, rfl, htarget, htargetStep,
            htargetValues, htargetCorrespondence⟩ :=
        hvalues.releaseNonfinal
          hcorrespondence hsourceBelow hsource hdecrement
      have htargetWellFormed' :=
        htargetStep.preserves_wellFormed
          _ _ _ _ htargetWellFormed
      exact
        ⟨targetRest,
          target.replaceObject
            (embedding.toTarget _) <|
              targetObject.withReferences _,
          embedding, htargetStep, htargetValues,
          htargetCorrespondence,
          State.replaceObject_heapBelowNext
            source _ _ _ hsourceBelow hsource,
          htargetWellFormed',
          htargetStep.preserves_synchronousHeap htargetSynchronous,
          htargetStep.preserves_ownershipBalanced
            targetRoots _ _ _ _ htargetWellFormed hbalanced,
          by intro; rfl⟩
  | final hsource hfinal hchildren =>
      obtain
          ⟨targetRest, targetObject, targetChildren, rfl,
            htarget, htargetFinal, htargetChildren,
            htargetStep, htargetValues, htargetCorrespondence⟩ :=
        hvalues.releaseFinal
          hcorrespondence hsourceBelow
          htargetWellFormed.heapBelowNext htargetSynchronous
          hsource hfinal hchildren hbalanced
      have htargetWellFormed' :=
        htargetStep.preserves_wellFormed
          _ _ _ _ htargetWellFormed
      exact
        ⟨targetChildren ++ targetRest,
          target.eraseObject (embedding.toTarget _),
          embedding, htargetStep, htargetValues,
          htargetCorrespondence,
          State.eraseObject_heapBelowNext source _ hsourceBelow,
          htargetWellFormed',
          htargetStep.preserves_synchronousHeap htargetSynchronous,
          htargetStep.preserves_ownershipBalanced
            targetRoots _ _ _ _ htargetWellFormed hbalanced,
          by intro; rfl⟩

/--
A complete synchronous source release has a matching target release and
preserves the full explicit-boxing simulation invariant.
-/
theorem ExplicitObjectValuesRelation.simulateRelease
    {source target source' : State}
    {embedding : AddressEmbedding source.next target.next}
    (hrelease :
      SynchronousRelease sourceValues source sourceValues' source')
    (hvalues :
      ExplicitObjectValuesRelation byteOrder target embedding
        sourceValues targetValues)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (htargetWellFormed :
      target.WellFormed RuntimeLimits.lean64)
    (htargetSynchronous : target.SynchronousHeap)
    (hbalanced :
      target.OwnershipBalanced targetRoots targetValues) :
    ∃ targetValues' target',
      ∃ embedding' : AddressEmbedding source'.next target'.next,
        SynchronousRelease targetValues target targetValues' target' ∧
          ExplicitObjectValuesRelation byteOrder target' embedding'
            sourceValues' targetValues' ∧
          ExplicitHeapCorrespondence byteOrder
            source' target' embedding' ∧
          source'.HeapBelowNext ∧
          target'.WellFormed RuntimeLimits.lean64 ∧
          target'.SynchronousHeap ∧
          target'.OwnershipBalanced targetRoots targetValues' ∧
          ∀ address,
            embedding'.toTarget address = embedding.toTarget address := by
  induction hrelease generalizing target targetValues with
  | refl =>
      exact
        ⟨targetValues, target, embedding, .refl _ _,
          hvalues, hcorrespondence, hsourceBelow,
          htargetWellFormed, htargetSynchronous, hbalanced,
          by intro; rfl⟩
  | tail hstep hrest ih =>
      obtain
          ⟨targetValues', target', embedding',
            htargetStep, htargetValues',
            htargetCorrespondence', hsourceBelow',
            htargetWellFormed', htargetSynchronous',
            htargetBalanced', hembedding'⟩ :=
        hvalues.simulateReleaseStep
          hstep hcorrespondence hsourceBelow
          htargetWellFormed htargetSynchronous hbalanced
      obtain
          ⟨targetValues'', target'', embedding'',
            htargetRest, htargetValues'',
            htargetCorrespondence'', hsourceBelow'',
            htargetWellFormed'', htargetSynchronous'',
            htargetBalanced'', hembedding''⟩ :=
        ih htargetValues' htargetCorrespondence'
          hsourceBelow' htargetWellFormed'
          htargetSynchronous' htargetBalanced'
      exact
        ⟨targetValues'', target'', embedding'',
          .tail htargetStep htargetRest,
          htargetValues'', htargetCorrespondence'',
          hsourceBelow'', htargetWellFormed'',
          htargetSynchronous'', htargetBalanced'',
          by
            intro address
            exact
              (hembedding'' address).trans
                (hembedding' address)⟩

/-- Replacing one object by another closed object preserves heap closure. -/
theorem State.HeapClosed.replaceObject
    (state : State) (changedAddress : Address)
    (replacement : HeapObject)
    (hclosed : state.HeapClosed)
    (hreplacement :
      replacement.ReferencesBelow state.next) :
    (state.replaceObject changedAddress replacement).HeapClosed := by
  intro address object hobject
  by_cases haddress : address = changedAddress
  · subst address
    have heq : object = replacement := by
      apply Option.some.inj
      simpa [State.replaceObject] using hobject.symm
    subst object
    exact hreplacement
  · apply hclosed address object
    simpa [State.replaceObject, Heap.insert, haddress] using hobject

/-- Replacing only a reference-count header preserves source heap closure. -/
theorem State.HeapClosed.replaceReferences
    (state : State) (changedAddress : Address)
    (changedObject : HeapObject)
    (hclosed : state.HeapClosed)
    (hlookup :
      state.heap changedAddress = some changedObject)
    (references : RefCount) :
    (state.replaceObject changedAddress <|
      changedObject.withReferences references).HeapClosed := by
  apply State.HeapClosed.replaceObject
    state changedAddress
      (changedObject.withReferences references) hclosed
  simpa [HeapObject.ReferencesBelow,
    HeapObject.withReferences] using
    hclosed changedAddress changedObject hlookup

/-- Erasing an allocated object preserves source heap closure. -/
theorem State.HeapClosed.eraseObject
    (state : State)
    (hclosed : state.HeapClosed)
    (address : Address) :
    (state.eraseObject address).HeapClosed := by
  intro candidate object hobject
  have hne : candidate ≠ address := by
    intro heq
    subst candidate
    simp [State.eraseObject] at hobject
  apply hclosed candidate object
  simpa [State.eraseObject, Heap.erase, hne] using hobject

/-- Replacing one list element by tagged zero preserves pointer bounds. -/
theorem ValuesReferenceBelow.set_erased
    (hvalues : ValuesReferenceBelow next values)
    (index : Nat) :
    ValuesReferenceBelow next
      (values.set index Value.erased) := by
  intro value hvalue
  cases List.mem_or_eq_of_mem_set hvalue with
  | inl hmember =>
      exact hvalues value hmember
  | inr heq =>
      subst value
      trivial

/-- Clearing one constructor object field preserves pointer bounds. -/
theorem HeapObject.ReferencesBelow.withObjectField_erased
    (object : HeapObject) (next : Address)
    (hobject : object.ReferencesBelow next)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (index : Nat) :
    (object.withObjectField index Value.erased).ReferencesBelow next := by
  simpa [HeapObject.ReferencesBelow, HeapObject.withObjectField,
    hpayload, Payload.ReferencesBelow] using
    (show ValuesReferenceBelow next
        (objectFields.set index Value.erased) from
      (by
        apply ValuesReferenceBelow.set_erased
        simpa [HeapObject.ReferencesBelow, hpayload,
          Payload.ReferencesBelow] using hobject))

/-- One synchronous child-release step preserves source heap closure. -/
theorem SynchronousReleaseStep.preserves_heapClosed
    (hstep :
      SynchronousReleaseStep worklist state worklist' state')
    (hclosed : state.HeapClosed) :
    state'.HeapClosed := by
  cases hstep with
  | tagged | uncounted =>
      exact hclosed
  | nonfinal hlookup hdecrement =>
      exact State.HeapClosed.replaceReferences
        _ _ _ hclosed hlookup _
  | final =>
      exact State.HeapClosed.eraseObject _ hclosed _

/-- A complete synchronous child release preserves source heap closure. -/
theorem SynchronousRelease.preserves_heapClosed
    (hrelease :
      SynchronousRelease worklist state worklist' state')
    (hclosed : state.HeapClosed) :
    state'.HeapClosed := by
  induction hrelease with
  | refl =>
      exact hclosed
  | tail hstep _ ih =>
      exact ih <| hstep.preserves_heapClosed hclosed

/-- Releasing and clearing one constructor field preserves heap closure. -/
theorem ConstructorReleaseField.preserves_heapClosed
    (hfield :
      ConstructorReleaseField address index state state')
    (hclosed : state.HeapClosed) :
    state'.HeapClosed := by
  cases hfield with
  | @intro object objectFields _ child _ released _
      releasedObject releasedFields releasedUSize releasedScalar
      usizeFields scalarBytes hlookup hpayload hfield hrelease
      hlookupReleased hpayloadReleased hfieldReleased =>
      have hreleased :=
        hrelease.preserves_heapClosed hclosed
      apply State.HeapClosed.replaceObject
        released address
          (releasedObject.withObjectField index Value.erased)
          hreleased
      exact
        HeapObject.ReferencesBelow.withObjectField_erased
          releasedObject released.next
          (hreleased address releasedObject hlookupReleased)
          hpayloadReleased index

/--
Checked source-to-target simulation for one exclusive constructor-field
release.
-/
structure ExplicitConstructorReleaseFieldSimulationWithRoots
    (byteOrder : ByteOrder)
    (sourceRoots targetRoots : List Value)
    (address index : Nat)
    (source source' target target' : State)
    (embedding : AddressEmbedding source.next target.next)
    (finalEmbedding : AddressEmbedding source'.next target'.next) : Prop where
  targetRelease :
    ConstructorReleaseField
      (embedding.toTarget address) index target target'
  sourceHeapBelowNext : source'.HeapBelowNext
  sourceHeapClosed : source'.HeapClosed
  sourceOwnership :
    source'.OwnershipBalanced sourceRoots []
  targetWellFormed :
    target'.WellFormed RuntimeLimits.lean64
  targetSynchronous : target'.SynchronousHeap
  targetOwnership :
    target'.OwnershipBalanced targetRoots []
  sourceRoot :
    ∃ object,
      source'.heap address = some object ∧
        object.header.references = .singleThreaded 1
  targetRoot :
    ∃ object,
      target'.heap (embedding.toTarget address) = some object ∧
        object.header.references = .singleThreaded 1
  heapCorrespondence :
    ExplicitHeapCorrespondence byteOrder
      source' target' finalEmbedding
  embedding_eq :
    ∀ candidate,
      finalEmbedding.toTarget candidate =
        embedding.toTarget candidate

/--
Heap and ownership facts on both sides of the explicit-boxing heap relation at a
root `address` that the external root lists `sourceRoots` and `targetRoots` own:
both heaps are well formed, both are ownership balanced against their root lists
with an empty worklist, and each root list owns its copy of the root exactly
once (the source copy at `address`, the target copy at
`embedding.toTarget address`).

These are the shared premises of the constructor-field release and exclusive
reset simulations with roots. The release or reset itself, the source root
object and its single-threaded count stay separate premises of each lemma. The
singleton-root forms build it with `sourceRoots = [.heap address]`, and
`withConcreteReset_explicitResetRefinement` reaches it for the concrete runtime
through `ExplicitResetResources`.
-/
structure ExplicitRootOwnership
    (source target : State)
    (embedding : AddressEmbedding source.next target.next)
    (address : Address)
    (sourceRoots targetRoots : List Value) : Prop where
  /-- Every allocated source object lies below the source allocation frontier. -/
  sourceBelow : source.HeapBelowNext
  /-- Every pointer stored in an allocated source object targets an older cell. -/
  sourceClosed : source.HeapClosed
  /-- Source reference counts are the owners in `sourceRoots` and in the heap. -/
  sourceBalanced : source.OwnershipBalanced sourceRoots []
  /-- `sourceRoots` owns the source root exactly once. -/
  sourceRootOwned : ownedAddressCount address sourceRoots = 1
  /-- The target state is well formed for the 64-bit runtime limits. -/
  targetWellFormed : target.WellFormed RuntimeLimits.lean64
  /-- Every allocated target object exposes its complete owned-child list. -/
  targetSynchronous : target.SynchronousHeap
  /-- Target reference counts are the owners in `targetRoots` and in the heap. -/
  targetBalanced : target.OwnershipBalanced targetRoots []
  /-- `targetRoots` owns the target root exactly once. -/
  targetRootOwned :
    ownedAddressCount (embedding.toTarget address) targetRoots = 1

/--
One physical decrement-before-clear source field release determines a matching
target field release under the explicit-boxing heap relation.
-/
theorem ExplicitHeapCorrespondence.simulateConstructorReleaseField_withRoots
    {source target source' : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hreleaseField :
      ConstructorReleaseField address index source source')
    (sourceRoot : HeapObject)
    (hsourceRoot :
      source.heap address = some sourceRoot)
    (hsourceReferences :
      sourceRoot.header.references = .singleThreaded 1)
    (sourceRoots targetRoots : List Value)
    (ownership :
      ExplicitRootOwnership source target embedding address
        sourceRoots targetRoots) :
    ∃ target',
      ∃ finalEmbedding :
        AddressEmbedding source'.next target'.next,
        ExplicitConstructorReleaseFieldSimulationWithRoots
          byteOrder sourceRoots targetRoots address index
          source source' target target'
          embedding finalEmbedding := by
  obtain
      ⟨hsourceBelow, hsourceClosed, hsourceBalanced, hsourceRootOwned,
        htargetWellFormed, htargetSynchronous, htargetBalanced,
        htargetRootOwned⟩ :=
    ownership
  have hsourceBelow' :=
    hreleaseField.preserves_heapBelowNext hsourceBelow
  have hsourceClosed' :=
    hreleaseField.preserves_heapClosed hsourceClosed
  obtain
      ⟨hsourceBalanced', sourceFinalObject,
        hsourceFinalLookup, hsourceFinalReferences⟩ :=
    hreleaseField.preserves_ownershipBalanced_of_heapBelowNext_withRoots
      sourceRoots sourceRoot hsourceBelow hsourceBalanced
      hsourceRootOwned hsourceRoot hsourceReferences
  cases hreleaseField with
  | @intro sourceObject sourceFields _ sourceChild _ released _
      releasedObject releasedFields releasedUSize releasedScalar
      usizeFields scalarBytes hsource hsourcePayload hsourceField
      hsourceRelease hreleased hreleasedPayload hreleasedField =>
      have hsourceObject : sourceRoot = sourceObject :=
        Option.some.inj <| hsourceRoot.symm.trans hsource
      subst sourceRoot
      have hsourceTransferred :=
        hsourceBalanced.transferConstructorField
          source sourceRoots address sourceObject sourceFields
          usizeFields scalarBytes index sourceChild
          hsource hsourcePayload hsourceField
          (hsourceBelow address sourceObject hsource)
      obtain ⟨hsourceLogicalRelease, hsourceSurvives⟩ :=
        hsourceRelease.clearConstructorField_of_heapBelowNext_withRoots
          sourceRoots address sourceObject sourceFields
          usizeFields scalarBytes index hsourceBelow hsource
          hsourcePayload hsourceReferences hsourceTransferred
          hsourceRootOwned
      have hreleasedObject : releasedObject = sourceObject :=
        Option.some.inj <| hreleased.symm.trans hsourceSurvives
      subst releasedObject
      obtain
          ⟨targetObject, targetFields, targetChild,
            htarget, htargetPayload, htargetField,
            htargetReferences, htargetChild,
            hclearedCorrespondence⟩ :=
        hcorrespondence.clearMappedConstructorField_withRoots
          hsourceBelow htargetWellFormed htargetSynchronous
          hsource hsourcePayload hsourceField
          hsourceReferences targetRoots htargetBalanced
          htargetRootOwned
      have htargetTransferred :=
        htargetBalanced.transferConstructorField
          target targetRoots
          (embedding.toTarget address) targetObject targetFields
          usizeFields scalarBytes index targetChild
          htarget htargetPayload htargetField
          (htargetWellFormed.heapBelowNext
            (embedding.toTarget address) targetObject htarget)
      have htargetClearedWellFormed :
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withObjectField index Value.erased).WellFormed
              RuntimeLimits.lean64 := by
        apply State.replaceObject_wellFormed
          target (embedding.toTarget address) targetObject
            (targetObject.withObjectField index Value.erased)
          htargetWellFormed htarget
        exact HeapObject.withObjectField_valid
          targetObject index Value.erased
          (htargetWellFormed.validObjects
            (embedding.toTarget address) targetObject htarget)
          htargetPayload (by trivial)
      have htargetClearedSynchronous :
          (target.replaceObject (embedding.toTarget address) <|
            targetObject.withObjectField index Value.erased).SynchronousHeap :=
        htargetSynchronous.clearConstructorField
          target (embedding.toTarget address) targetObject
          targetFields usizeFields scalarBytes htargetPayload index
      have hworklists :
          ExplicitObjectValuesRelation byteOrder
            (target.replaceObject (embedding.toTarget address) <|
              targetObject.withObjectField index Value.erased)
            embedding [sourceChild] [targetChild] :=
        .cons htargetChild .nil
      obtain
          ⟨targetValues', target', finalEmbedding,
            htargetLogicalRelease, htargetValues',
            hfinalCorrespondence, hsourceBelowFinal,
            htargetWellFormedFinal, htargetSynchronousFinal,
            htargetBalancedFinal, hembedding⟩ :=
        hworklists.simulateRelease
          hsourceLogicalRelease hclearedCorrespondence
          (State.replaceObject_heapBelowNext
            source address sourceObject
              (sourceObject.withObjectField index Value.erased)
            hsourceBelow hsource)
          htargetClearedWellFormed htargetClearedSynchronous
          htargetTransferred
      have htargetValuesNil : targetValues' = [] := by
        cases htargetValues'
        rfl
      subst targetValues'
      obtain
          ⟨targetReleased, htargetPhysicalRelease,
            htargetFinal, htargetSurvives⟩ :=
        htargetLogicalRelease.restoreConstructorField_withRoots
          targetRoots (embedding.toTarget address) targetObject targetFields
          usizeFields scalarBytes index
          htargetWellFormed htarget htargetPayload
          htargetReferences htargetTransferred htargetRootOwned
      have htargetReleaseField :
          ConstructorReleaseField
            (embedding.toTarget address) index target target' := by
        rw [htargetFinal]
        exact .intro htarget htargetPayload htargetField
          htargetPhysicalRelease htargetSurvives
          htargetPayload htargetField
      obtain
        ⟨htargetBalancedCheck, targetFinalObject,
          htargetFinalLookup, htargetFinalReferences⟩ :=
        htargetReleaseField.preserves_ownershipBalanced_withRoots
          targetRoots targetObject htargetWellFormed htargetBalanced
          htargetRootOwned htarget htargetReferences
      exact
        ⟨target', finalEmbedding, {
          targetRelease := htargetReleaseField
          sourceHeapBelowNext := hsourceBelow'
          sourceHeapClosed := hsourceClosed'
          sourceOwnership := hsourceBalanced'
          targetWellFormed := htargetWellFormedFinal
          targetSynchronous := htargetSynchronousFinal
          targetOwnership := htargetBalancedFinal
          sourceRoot :=
            ⟨sourceFinalObject, hsourceFinalLookup,
              hsourceFinalReferences⟩
          targetRoot :=
            ⟨targetFinalObject, htargetFinalLookup,
              htargetFinalReferences⟩
          heapCorrespondence := hfinalCorrespondence
          embedding_eq := hembedding
        }⟩

/--
Checked source-to-target simulation for a consecutive exclusive constructor
field prefix under arbitrary external roots.
-/
structure ExplicitConstructorReleaseFieldsSimulationWithRoots
    (byteOrder : ByteOrder)
    (sourceRoots targetRoots : List Value)
    (address start count : Nat)
    (source source' target target' : State)
    (embedding : AddressEmbedding source.next target.next)
    (finalEmbedding : AddressEmbedding source'.next target'.next) : Prop where
  targetRelease :
    ConstructorReleaseFields
      (embedding.toTarget address) start count target target'
  sourceHeapBelowNext : source'.HeapBelowNext
  sourceHeapClosed : source'.HeapClosed
  sourceOwnership :
    source'.OwnershipBalanced sourceRoots []
  targetWellFormed :
    target'.WellFormed RuntimeLimits.lean64
  targetSynchronous : target'.SynchronousHeap
  targetOwnership :
    target'.OwnershipBalanced targetRoots []
  sourceRoot :
    ∃ object,
      source'.heap address = some object ∧
        object.header.references = .singleThreaded 1
  targetRoot :
    ∃ object,
      target'.heap (embedding.toTarget address) = some object ∧
        object.header.references = .singleThreaded 1
  heapCorrespondence :
    ExplicitHeapCorrespondence byteOrder
      source' target' finalEmbedding
  embedding_eq :
    ∀ candidate,
      finalEmbedding.toTarget candidate =
        embedding.toTarget candidate

/--
A physical source field-prefix release determines the complete matching target
prefix release under arbitrary external roots.
-/
theorem ExplicitHeapCorrespondence.simulateConstructorReleaseFields_withRoots
    {source target source' : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hreleaseFields :
      ConstructorReleaseFields address start count source source')
    (sourceRoot : HeapObject)
    (hsourceRoot :
      source.heap address = some sourceRoot)
    (hsourceReferences :
      sourceRoot.header.references = .singleThreaded 1)
    (sourceRoots targetRoots : List Value)
    (ownership :
      ExplicitRootOwnership source target embedding address
        sourceRoots targetRoots) :
    ∃ target',
      ∃ finalEmbedding :
        AddressEmbedding source'.next target'.next,
        ExplicitConstructorReleaseFieldsSimulationWithRoots
          byteOrder sourceRoots targetRoots address start count
          source source' target target' embedding finalEmbedding := by
  induction hreleaseFields generalizing target sourceRoot with
  | zero =>
      obtain
          ⟨hsourceBelow, hsourceClosed, hsourceBalanced, -,
            htargetWellFormed, htargetSynchronous, htargetBalanced, -⟩ :=
        ownership
      obtain ⟨targetRoot, htargetRoot, hobjects⟩ :=
        hcorrespondence.relates address sourceRoot hsourceRoot
      have htargetReferences :
          targetRoot.header.references = .singleThreaded 1 := by
        rw [hobjects.references_eq]
        exact hsourceReferences
      exact
        ⟨target, embedding, {
          targetRelease := by
            exact ConstructorReleaseFields.zero
              (embedding.toTarget address) _ target
          sourceHeapBelowNext := hsourceBelow
          sourceHeapClosed := hsourceClosed
          sourceOwnership := hsourceBalanced
          targetWellFormed := htargetWellFormed
          targetSynchronous := htargetSynchronous
          targetOwnership := htargetBalanced
          sourceRoot :=
            ⟨sourceRoot, hsourceRoot, hsourceReferences⟩
          targetRoot :=
            ⟨targetRoot, htargetRoot, htargetReferences⟩
          heapCorrespondence := hcorrespondence
          embedding_eq := by intro; rfl
        }⟩
  | succ hfield hrest ih =>
      obtain
          ⟨targetMiddle, middleEmbedding, hmiddle⟩ :=
        hcorrespondence.simulateConstructorReleaseField_withRoots
          hfield sourceRoot hsourceRoot hsourceReferences
          sourceRoots targetRoots ownership
      obtain
          ⟨sourceMiddleRoot, hsourceMiddleRoot,
            hsourceMiddleReferences⟩ :=
        hmiddle.sourceRoot
      have htargetRootOwnedMiddle :
          ownedAddressCount
            (middleEmbedding.toTarget address) targetRoots = 1 := by
        simpa [hmiddle.embedding_eq address] using
          ownership.targetRootOwned
      obtain
          ⟨targetFinal, finalEmbedding, hfinal⟩ :=
        ih hmiddle.heapCorrespondence
          sourceMiddleRoot hsourceMiddleRoot
          hsourceMiddleReferences {
            sourceBelow := hmiddle.sourceHeapBelowNext
            sourceClosed := hmiddle.sourceHeapClosed
            sourceBalanced := hmiddle.sourceOwnership
            sourceRootOwned := ownership.sourceRootOwned
            targetWellFormed := hmiddle.targetWellFormed
            targetSynchronous := hmiddle.targetSynchronous
            targetBalanced := hmiddle.targetOwnership
            targetRootOwned := htargetRootOwnedMiddle
          }
      have htargetRelease :=
        ConstructorReleaseFields.succ hmiddle.targetRelease <| by
          simpa [hmiddle.embedding_eq address] using
            hfinal.targetRelease
      exact
        ⟨targetFinal, finalEmbedding, {
          targetRelease := htargetRelease
          sourceHeapBelowNext := hfinal.sourceHeapBelowNext
          sourceHeapClosed := hfinal.sourceHeapClosed
          sourceOwnership := hfinal.sourceOwnership
          targetWellFormed := hfinal.targetWellFormed
          targetSynchronous := hfinal.targetSynchronous
          targetOwnership := hfinal.targetOwnership
          sourceRoot := hfinal.sourceRoot
          targetRoot := by
            simpa [hmiddle.embedding_eq address] using
              hfinal.targetRoot
          heapCorrespondence := hfinal.heapCorrespondence
          embedding_eq := by
            intro candidate
            exact
              (hfinal.embedding_eq candidate).trans
                (hmiddle.embedding_eq candidate)
        }⟩

/--
A concrete exclusive reset has a matching mapped target reset under synchronous
ownership balance with arbitrary external roots.
-/
theorem ExplicitHeapCorrespondence.simulateExclusiveReset_withRoots
    {source target source' : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsource :
      source.heap address = some sourceObject)
    (hsourcePayload :
      sourceObject.payload =
        .constructor sourceFields usizeFields scalarBytes)
    (hsourceReferences :
      sourceObject.header.references = .singleThreaded 1)
    (hcount : fieldCount ≤ sourceFields.length)
    (hrelease :
      ConstructorReleaseFields address 0 fieldCount source source')
    (sourceRoots targetRoots : List Value)
    (ownership :
      ExplicitRootOwnership source target embedding address
        sourceRoots targetRoots) :
    ∃ target' targetObject targetFields,
      ∃ finalEmbedding :
          AddressEmbedding source'.next target'.next,
        target.heap (embedding.toTarget address) =
            some targetObject ∧
        targetObject.payload =
            .constructor targetFields usizeFields scalarBytes ∧
        ResetEvaluation fieldCount
            (.heap (embedding.toTarget address))
            target target' (.heap (embedding.toTarget address)) ∧
        source'.HeapBelowNext ∧
        source'.HeapClosed ∧
        source'.OwnershipBalanced sourceRoots [] ∧
        target'.WellFormed RuntimeLimits.lean64 ∧
        target'.SynchronousHeap ∧
        target'.OwnershipBalanced targetRoots [] ∧
        ExplicitHeapCorrespondence byteOrder
          source' target' finalEmbedding ∧
        ExplicitValueRelation byteOrder target' finalEmbedding
          resultType (.heap address)
          (.heap (embedding.toTarget address)) ∧
        ∀ candidate,
          finalEmbedding.toTarget candidate =
            embedding.toTarget candidate := by
  obtain ⟨targetObject, htarget, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsource
  obtain ⟨targetFields, htargetPayload, hfields⟩ :=
    hobjects.constructor_data hsourcePayload
  have htargetReferences :
      targetObject.header.references = .singleThreaded 1 := by
    rw [hobjects.references_eq]
    exact hsourceReferences
  have htargetCount : fieldCount ≤ targetFields.length := by
    rw [← hfields.length_eq]
    exact hcount
  obtain ⟨target', finalEmbedding, hsimulation⟩ :=
    hcorrespondence.simulateConstructorReleaseFields_withRoots
      hrelease sourceObject hsource hsourceReferences
      sourceRoots targetRoots ownership
  have htargetReset :
      ResetEvaluation fieldCount
        (.heap (embedding.toTarget address))
        target target' (.heap (embedding.toTarget address)) :=
    .exclusive htarget htargetPayload htargetReferences
      htargetCount hsimulation.targetRelease
  have hresult :
      ExplicitValueRelation byteOrder target' finalEmbedding
        resultType (.heap address)
        (.heap (embedding.toTarget address)) := by
    simpa [hsimulation.embedding_eq address] using
      (ExplicitValueRelation.heap
        (byteOrder := byteOrder)
        (target := target')
        (embedding := finalEmbedding)
        (targetType := resultType)
        address)
  exact
    ⟨target', targetObject, targetFields, finalEmbedding,
      htarget, htargetPayload, htargetReset,
      hsimulation.sourceHeapBelowNext,
      hsimulation.sourceHeapClosed,
      hsimulation.sourceOwnership,
      hsimulation.targetWellFormed,
      hsimulation.targetSynchronous,
      hsimulation.targetOwnership,
      hsimulation.heapCorrespondence,
      hresult, hsimulation.embedding_eq⟩

/--
A concrete shared reset has a matching mapped target reset under synchronous
ownership balance.
-/
theorem ExplicitHeapCorrespondence.simulateSharedReset
    {source target source' : State}
    {embedding : AddressEmbedding source.next target.next}
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceBelow : source.HeapBelowNext)
    (hsourceClosed : source.HeapClosed)
    (htargetWellFormed :
      target.WellFormed RuntimeLimits.lean64)
    (htargetSynchronous : target.SynchronousHeap)
    (hsource :
      source.heap address = some sourceObject)
    (hshared :
      sourceObject.header.references.isExclusive = false)
    (hrelease :
      SynchronousRelease [.heap address] source [] source')
    (hbalanced :
      target.OwnershipBalanced targetRoots
        [.heap (embedding.toTarget address)]) :
    ∃ target' targetObject,
      ∃ embedding' : AddressEmbedding source'.next target'.next,
        target.heap (embedding.toTarget address) =
          some targetObject ∧
        ResetEvaluation fieldCount
          (.heap (embedding.toTarget address))
          target target' Value.erased ∧
        source'.HeapBelowNext ∧
        source'.HeapClosed ∧
        target'.WellFormed RuntimeLimits.lean64 ∧
        target'.SynchronousHeap ∧
        target'.OwnershipBalanced targetRoots [] ∧
        ExplicitHeapCorrespondence byteOrder
          source' target' embedding' ∧
        ExplicitValueRelation byteOrder target' embedding'
          resultType Value.erased Value.erased ∧
        ∀ candidate,
          embedding'.toTarget candidate =
            embedding.toTarget candidate := by
  obtain ⟨targetObject, htarget, hobjects⟩ :=
    hcorrespondence.relates address sourceObject hsource
  have htargetShared :
      targetObject.header.references.isExclusive = false := by
    rw [hobjects.isExclusive_eq]
    exact hshared
  have hworklists :
      ExplicitObjectValuesRelation byteOrder target embedding
        [.heap address] [.heap (embedding.toTarget address)] :=
    .cons (.heap address) .nil
  obtain
      ⟨targetValues', target', embedding',
        htargetRelease, htargetValues',
        htargetCorrespondence, hsourceBelow',
        htargetWellFormed', htargetSynchronous',
        htargetBalanced', hembedding⟩ :=
    hworklists.simulateRelease
      hrelease hcorrespondence hsourceBelow
      htargetWellFormed htargetSynchronous hbalanced
  have htargetValuesNil : targetValues' = [] := by
    cases htargetValues'
    rfl
  subst targetValues'
  exact
    ⟨target', targetObject, embedding', htarget,
      .shared htarget htargetShared htargetRelease,
      hsourceBelow', hrelease.preserves_heapClosed hsourceClosed,
      htargetWellFormed', htargetSynchronous',
      htargetBalanced', htargetCorrespondence,
      .tagged 0, hembedding⟩

/--
The concrete synchronous reset relation discharges the reset
refinement contract when supplied with the branch-specific ownership and
liveness resources carried by `ExplicitResetResources`.
-/
theorem withConcreteReset_explicitResetRefinement
    (primitives : Primitives) :
    ExplicitResetRefinement primitives.withConcreteReset := by
  constructor
  intro source target sourceResetState embedding context objectFields
    sourceObject targetObject sourceResult resultType
    hrelated hsourceBelow hsourceClosed htarget hsourceValues
    hcorrespondence hsourceObjectBelow hobjectRelation resources
    hsourceReset
  change
    ResetEvaluation objectFields sourceObject
      source sourceResetState sourceResult at hsourceReset
  cases hsourceReset with
  | exclusive hsourceLookup hsourcePayload hsourceReferences
      hcount hrelease =>
      rename_i object address sourceFields usizeFields scalarBytes
      cases resources.ownership with
      | @exclusive resourceAddress resourceObject
          hsourceObject htargetObject hresourceLookup hresourceReferences
          hsourceOwnership hsourceRootOwned
          htargetOwnership htargetRootOwned =>
          have haddress : resourceAddress = address :=
            Value.heap.inj hsourceObject.symm
          subst resourceAddress
          subst targetObject
          have hobject : resourceObject = object :=
            Option.some.inj
              (hresourceLookup.symm.trans hsourceLookup)
          subst resourceObject
          obtain
              ⟨targetResetState, targetHeapObject, targetFields,
                finalEmbedding, htargetLookup, htargetPayload,
                htargetReset, hsourceResetBelow, hsourceResetClosed,
                hsourceOwnership', htargetResetWellFormed,
                htargetResetSynchronous, htargetOwnership',
                hresetCorrespondence, hresultRelation, hembedding⟩ :=
            hcorrespondence.simulateExclusiveReset_withRoots
              hsourceLookup hsourcePayload hsourceReferences
              hcount hrelease
              resources.sourceRoots resources.targetRoots {
                sourceBelow := hsourceBelow
                sourceClosed := hsourceClosed
                sourceBalanced := hsourceOwnership
                sourceRootOwned := hsourceRootOwned
                targetWellFormed := htarget
                targetSynchronous := resources.targetSynchronous
                targetBalanced := htargetOwnership
                targetRootOwned := htargetRootOwned
              }
          have hsourceEvaluation :
              ResetEvaluation objectFields (.heap address)
                source sourceResetState (.heap address) :=
            .exclusive hsourceLookup hsourcePayload hsourceReferences
              hcount hrelease
          obtain ⟨hcontextBelow, hcontextRelated⟩ :=
            resources.contextFrame
              hsourceResetBelow hresetCorrespondence
              (fun fvarId =>
                hsourceEvaluation.preserves_read fvarId)
              (fun fvarId => htargetReset.preserves_read fvarId)
              hembedding
          have hresultBelow :
              (Value.heap address).ReferencesBelow
                sourceResetState.next := by
            change address < sourceResetState.next
            rw [hsourceEvaluation.preserves_next]
            exact hsourceBelow address object hsourceLookup
          exact
            ⟨targetResetState, .heap (embedding.toTarget address),
              finalEmbedding, htargetReset,
              hsourceResetBelow, hsourceResetClosed,
              htargetResetWellFormed, htargetResetSynchronous,
              hsourceOwnership', htargetOwnership',
              hcontextBelow, hcontextRelated,
              hresetCorrespondence, hresultBelow, hresultRelation⟩
      | @shared resourceAddress resourceObject
          hsourceObject _ hresourceLookup hresourceShared _ _ =>
          have haddress : resourceAddress = address :=
            Value.heap.inj hsourceObject.symm
          subst resourceAddress
          subst targetObject
          have hobject : resourceObject = object :=
            Option.some.inj
              (hresourceLookup.symm.trans hsourceLookup)
          subst resourceObject
          rw [hsourceReferences] at hresourceShared
          simp [RefCount.isExclusive] at hresourceShared
  | shared hsourceLookup hsourceShared hrelease =>
      rename_i object address
      cases resources.ownership with
      | @exclusive resourceAddress resourceObject
          hsourceObject _ hresourceLookup hresourceReferences _ _ _ _ =>
          have haddress : resourceAddress = address :=
            Value.heap.inj hsourceObject.symm
          subst resourceAddress
          subst targetObject
          have hobject : resourceObject = object :=
            Option.some.inj
              (hresourceLookup.symm.trans hsourceLookup)
          subst resourceObject
          rw [hresourceReferences] at hsourceShared
          simp [RefCount.isExclusive] at hsourceShared
      | @shared resourceAddress resourceObject
          hsourceObject htargetObject hresourceLookup hresourceShared
          hsourceOwnership htargetOwnership =>
          have haddress : resourceAddress = address :=
            Value.heap.inj hsourceObject.symm
          subst resourceAddress
          subst targetObject
          have hobject : resourceObject = object :=
            Option.some.inj
              (hresourceLookup.symm.trans hsourceLookup)
          subst resourceObject
          obtain
              ⟨targetResetState, targetHeapObject, finalEmbedding,
                htargetLookup, htargetReset, hsourceResetBelow,
                hsourceResetClosed, htargetResetWellFormed,
                htargetResetSynchronous, htargetOwnership',
                hresetCorrespondence, hresultRelation, hembedding⟩ :=
            hcorrespondence.simulateSharedReset
              hsourceBelow hsourceClosed htarget
              resources.targetSynchronous
              hsourceLookup hsourceShared hrelease htargetOwnership
          have hsourceOwnership' :
              sourceResetState.OwnershipBalanced
                resources.sourceRoots [] :=
            hrelease.preserves_ownershipBalanced_of_heapBelowNext
              resources.sourceRoots [.heap address] []
              source sourceResetState hsourceBelow hsourceOwnership
          have hsourceEvaluation :
              ResetEvaluation objectFields (.heap address)
                source sourceResetState Value.erased :=
            .shared hsourceLookup hsourceShared hrelease
          obtain ⟨hcontextBelow, hcontextRelated⟩ :=
            resources.contextFrame
              hsourceResetBelow hresetCorrespondence
              (fun fvarId =>
                hsourceEvaluation.preserves_read fvarId)
              (fun fvarId => htargetReset.preserves_read fvarId)
              hembedding
          exact
            ⟨targetResetState, Value.erased, finalEmbedding,
              htargetReset, hsourceResetBelow, hsourceResetClosed,
              htargetResetWellFormed, htargetResetSynchronous,
              hsourceOwnership', htargetOwnership',
              hcontextBelow, hcontextRelated,
              hresetCorrespondence, trivial, hresultRelation⟩

end LeanCodegen.Runtime
