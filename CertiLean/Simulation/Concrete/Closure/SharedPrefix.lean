/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.ClosureApplication.SharedPrefix
public import CertiLean.Simulation.Concrete.Closure.Interleave
public import CertiLean.Simulation.Concrete.Closure.UnderApplication
import CertiLean.Simulation.Concrete.Call.Callee
import all CertiLean.Simulation.Concrete.Closure.Application

/-! # Counted simulation of partial application of a shared closure

The world first extends by one closure. All original arguments are
represented in the old world, so none of their increments writes to the
new block. This justifies interleaving the writes with the increments.
The final decrement reads the actual count after all those increments.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC
open ClosureApplicationRuntimeLayer

variable {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {a : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}

/-- Each pointer in a related argument list names an older block. -/
theorem BlockAllocation.ArgumentsRelation.ne_frontier
    {xs : List SourceValue} {vs : List Value} (related : a.ArgumentsRelation xs vs) :
    ∀ b, Value.pointer b Offset.zero ∈ vs → b ≠ a.targetNext := by
  induction related with
  | nil => intro b member; cases member
  | cons head _ ih =>
    intro b member
    rcases List.mem_cons.mp member with eq | later
    · cases eq
      obtain ⟨rep, below⟩ := head
      cases rep with
      | heap address =>
        intro h
        have lt := a.embedding.maps_below (address := address) below
        rw [h] at lt
        exact Nat.lt_irrefl _ lt
    · exact ih _ later

/-- The input closure's fixed words correspond to the original argument
list, with the same arity and code pointer as the copy will use. -/
theorem readSharedPrefix {address : SourceAddress} {old : CertiLean.Runtime.HeapObject}
    {f : Name} {n : Nat} {saved : List SourceValue}
    (wellFormed : s.WellFormed RuntimeLimits.lean64)
    (closures : EmbeddedClosureHeapRelation a.embedding code s.heap m)
    (lookup : s.heap address = some old)
    (shared : old.header.references ≠ .singleThreaded 1)
    (payload : old.payload = .closure f n saved)
    (short : saved.length < n) (direct : n ≤ 16) :
    ∃ targets, SharedPrefix m (a.embedding address) (code f) n targets ∧
      a.ArgumentsRelation saved targets := by
  have block := closures address old f n saved lookup payload
  obtain ⟨targets, loads, len, represented⟩ :=
    block.exists_closureArgumentLoads saved.length 0 (by omega)
  obtain ⟨rc, read, encodes⟩ := block.rcRead
  refine ⟨targets, ⟨by rwa [len], direct, ⟨_, read, countWord_ne_one encodes shared⟩,
    block.closureTagRead (closureTag_of_wellFormed wellFormed lookup payload), block.arityRead,
    by rw [len]; exact block.fixedCountRead, block.functionRead, by rwa [len]⟩,
    argumentsRelation_of_getElem? len ?_⟩
  intro i x y left right
  exact represented i x y (by simpa using left) right

/-- The operational shared branch of `fix_args` preserves all the
counted caller facts and returns a represented closure. -/
theorem countedSharedUnderApplicationsWith {base : Runtime.Interface}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (pointers : ∀ f, ∃ b o, code f = .pointer b o)
    (allocations : ∀ premise ∈ extra, KeepsPrefixAllocation code premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise) :
    CountedApplicationsRefineWith (withSharedPrefixes base) ids code
      CertiLean.Runtime.sharedUnderApply 0 extra := by
  intro closure args s t result step
  refine ⟨step.read, ?_⟩
  intro arity size reserved a m closureValue vs rel counts closures initial valid related
  obtain ⟨address, old, f, n, saved, allocated, retained, current, rfl, lookup, shared, payload,
    positive, short, direct, make, retain, present, nonfinal, drop⟩ := step
  cases related with
  | cons head tail =>
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain ⟨targets, prefixRead, savedRel⟩ :=
    readSharedPrefix rel.sourceWellFormed closures lookup shared payload (by omega) direct
  obtain ⟨_, _, pointer⟩ := pointers f
  obtain ⟨created, full, alloc, stores, preserve, next, nextCounts, nextClosures, value⟩ :=
    allocateCountedClosure (n := n) pointer rel counts closures valid
      (argumentsRelation_append savedRel tail) (by rw [List.length_append]; exact short)
      make.argumentsObjectValues
  rw [make.state_eq] at retain
  obtain ⟨held, inc, heldRel, heldCounts, kept, retainKeeps⟩ :=
    exists_fixedIncrements next nextCounts retain
      (BlockAllocation.ArgumentsRelation.transport a.extend_extends savedRel)
  have heldClosures := retainKeeps _ (EmbeddedClosureHeapRelation.keepsIncrementZero code)
    nextClosures
  obtain ⟨done, release, final, finalCounts, framed, releaseKeeps⟩ :=
    exists_nonfinalRelease heldRel heldCounts present nonfinal drop
  have finalClosures := releaseKeeps _ (EmbeddedClosureHeapRelation.keepsDecrement code)
    heldClosures
  have earlier : ∀ b, Value.pointer b Offset.zero ∈ targets → b ≠ m.nextBlock := by
    rw [rel.targetNext_eq]
    exact savedRel.ne_frontier
  obtain ⟨copied, copy, after⟩ := CopyShared.of_stores earlier stores inc
  have other : a.extend.embedding address ≠ m.nextBlock := by
    rw [a.extend_extends.toBlock_eq (rel.heapAddressBelow lookup)]
    intro eq
    have h := rel.heapBlockValid lookup
    rw [eq] at h
    exact Nat.lt_irrefl _ h
  obtain ⟨⟨rc, read, encodes⟩, _, writable⟩ := heldCounts address current present
  rcases encodes.decRef with ⟨_, last⟩ | ⟨_, rc', dropped, decremented, nextEncodes⟩
  · exact absurd last nonfinal
  have can : rc' ≠ rc →
      held.validAccess .int32 (a.extend.embedding address) 0 .writable = true :=
    fun different => writable fun uncounted => different (by
      rw [uncounted] at encodes decremented
      obtain rfl := Option.some.inj decremented
      exact (nextEncodes : rc' = 0).trans (encodes : rc = 0).symm)
  obtain ⟨released, dec, suffix⟩ := release_beforeStores other after read dropped can release
  rw [a.extend_extends.toBlock_eq (rel.heapAddressBelow lookup)] at dec
  have oldLen := argumentsRelation_length savedRel
  have newLen := argumentsRelation_length tail
  have run : FixSharedArgs m (.pointer (a.embedding address) Offset.zero) vs
      (.pointer m.nextBlock Offset.zero) done :=
    ⟨_, _, _, _, created, copied, released, rfl, prefixRead, by omega, by omega,
      by rw [oldLen, newLen, ← List.length_append]; exact alloc, copy, dec,
      by simpa using suffix, rfl⟩
  have before : m.PreservesReservedBlocks reserved full :=
    { frontierMonotone := preserve.frontierMonotone
      agrees := fun b h => preserve.agrees b (valid b h) }
  rw [make.result_eq]
  refine ⟨_, done, a.extend, Or.inr ⟨arity, _, _, rfl, rfl, newLen.trans size.symm, run, rfl⟩,
    a.extend_extends, (before.trans kept).trans framed, final, finalCounts, finalClosures,
    ?_, value⟩
  intro premise member
  exact releaseKeeps _ (decrements _ member) (retainKeeps _ (increments _ member)
    (allocations _ member rel preserve nextClosures
      (by rw [List.length_append]; omega) (initial _ member)))

/-- The shared case with no extra caller predicates. -/
theorem countedSharedUnderApplications {base : Runtime.Interface}
    (pointers : ∀ f, ∃ b o, code f = .pointer b o) :
    CountedApplicationsRefine (withSharedPrefixes base) ids code
      CertiLean.Runtime.sharedUnderApply 0 :=
  countedSharedUnderApplicationsWith pointers (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h)

/-- Add shared proper prefixes to any counted application runtime. -/
theorem CountedApplicationsRefine.withSharedPrefixes {base : Runtime.Interface} {apply}
    (prior : CountedApplicationsRefine base ids code apply 0)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o) :
    CountedApplicationsRefine (withSharedPrefixes base) ids code
      (fun c xs s t v => apply c xs s t v ∨ CertiLean.Runtime.sharedUnderApply c xs s t v) 0 :=
  CountedApplicationsRefineWith.union (added := SharedPrefixCall base) prior
    (countedSharedUnderApplications pointers)

end CertiLean.CompCert.V318.Concrete.Runtime
