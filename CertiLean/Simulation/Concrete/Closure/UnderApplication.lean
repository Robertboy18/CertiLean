/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.ClosureApplication.Under
public import CertiLean.Simulation.Concrete.Closure.AllocatePrefix
import all CertiLean.Simulation.Concrete.Closure.Application

/-! # Counted simulation of a partial closure application

An exclusive closure receiving fewer arguments than it needs can be
extended without running its callee. All old blocks except the consumed
closure remain represented. In particular the result has a readable
closure block for another application in the extended world.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC
open ClosureApplicationRuntimeLayer

variable {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}

/-- Release a direct exclusive closure from a counted state. The precise
block and address are retained for use after intervening allocations. -/
theorem releaseExclusiveClosure {reserved : Block → Prop} {a : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State}
    {address : SourceAddress} {old : CertiLean.Runtime.HeapObject}
    {f : Name} {n : Nat} {saved : List SourceValue}
    (rel : AllocationStateRelation ids reserved a s m)
    (counts : CountsReady 0 a s m)
    (closures : EmbeddedClosureHeapRelation a.embedding code s.heap m)
    (lookup : s.heap address = some old)
    (exclusive : old.header.references = .singleThreaded 1)
    (payload : old.payload = .closure f n saved)
    (small : saved.length < 16) :
    ∃ done, m.mallocFree (a.embedding address) = some done ∧
      m.PreservesReservedBlocks reserved done ∧
      AllocationStateRelation ids reserved a (s.eraseObject address) done ∧
      CountsReady 0 a (s.eraseObject address) done ∧
      EmbeddedClosureHeapRelation a.embedding code (s.eraseObject address).heap done := by
  have block := closures address old f n saved lookup payload
  have fits : closureAllocationBytes saved.length < 2 ^ 64 := by
    simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
    omega
  obtain ⟨done, release⟩ := block.exists_applyOneExclusiveRelease
    (by rw [exclusive]; nofun) fits (.refl m _)
  obtain ⟨next, kept⟩ := ApplyOneExclusiveRelease.release rel lookup release
  obtain ⟨_, eq, freed⟩ := release
  cases eq
  obtain ⟨_, _, effect⟩ := Memory.State.mallocFree_eq_some freed
  have reservedBlocks : m.PreservesReservedBlocks reserved done :=
    { frontierMonotone := by rw [Memory.State.nextBlock_free effect]; exact Nat.le_refl _
      agrees := fun b h => Memory.State.free_agreesAt_of_ne
        (fun e : b = a.embedding address => rel.heapBlock_not_reserved lookup (e ▸ h)) effect }
  exact ⟨done, freed, reservedBlocks, next, CountsReady.release counts rel lookup effect,
    kept _ (EmbeddedClosureHeapRelation.keepsRelease code) closures⟩

variable {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}

/-- A caller predicate survives extension by a fresh closure. The
allocation preserves every existing block, including any caller frame
that is separate from the heap. -/
def KeepsPrefixAllocation (code : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃a : BlockAllocation⦄ ⦃s : CertiLean.Runtime.State⦄ ⦃m full : Memory.State⦄
    ⦃f : Name⦄ ⦃n : Nat⦄ ⦃xs : List SourceValue⦄,
    AllocationStateRelation ids reserved a s m →
    m.PreservesExistingBlocks full →
    EmbeddedClosureHeapRelation a.extend.embedding code (s.allocateClosure f n xs).1.heap full →
    xs.length < 16 → good a s m → good a.extend (s.allocateClosure f n xs).1 full

/-- Combining two source relations adds the second set of calls without
changing the premises or the postconditions of the first. -/
theorem CountedApplicationsRefineWith.union {base : Runtime.Interface}
    {added left right} {headroom : Nat}
    (prior : CountedApplicationsRefineWith base ids code left headroom extra)
    (more : CountedApplicationsRefineWith (externalUnion base added) ids code
      right headroom extra) :
    CountedApplicationsRefineWith (externalUnion base added) ids code
      (fun c xs s t v => left c xs s t v ∨ right c xs s t v) headroom extra := by
  intro c xs s t v step
  rcases step with old | new
  · obtain ⟨read, run⟩ := prior _ _ _ _ _ old
    refine ⟨read, ?_⟩
    intro arity n reserved a m ptr vs rel counts closures held valid args
    obtain ⟨w, done, world, call, post⟩ :=
      run arity n reserved a m ptr vs rel counts closures held valid args
    exact ⟨w, done, world, Or.inl call, post⟩
  · exact more _ _ _ _ _ new

/-- The counted application contract for the exclusive proper-prefix case.
The code map supplies function pointers, but no callee execution is needed. -/
theorem countedUnderApplicationsWith {base : Runtime.Interface}
    (pointers : ∀ f, ∃ b o, code f = .pointer b o)
    (allocations : ∀ premise ∈ extra, KeepsPrefixAllocation code premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise) :
    CountedApplicationsRefineWith (withPrefixes base) ids code
      CertiLean.Runtime.exclusiveUnderApply 0 extra := by
  intro closure args s t result step
  refine ⟨step.read, ?_⟩
  intro arity size reserved a m closureValue vs rel counts closures held valid related
  obtain ⟨address, old, f, n, saved, allocated, rfl, lookup, exclusive, payload, positive,
    short, direct, make, rfl⟩ := step
  cases related with
  | cons head tail =>
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  obtain ⟨targets, prefixRead, savedRel⟩ := readExclusivePrefix (allocation := a)
    rel.sourceWellFormed closures lookup exclusive payload (by omega) direct
  obtain ⟨_, _, pointer⟩ := pointers f
  obtain ⟨created, full, alloc, stores, preserve, next, nextCounts, nextClosures, value⟩ :=
    allocateCountedClosure (n := n) pointer rel counts closures valid
      (argumentsRelation_append savedRel tail) (by rw [List.length_append]; exact short)
      make.argumentsObjectValues
  have oldLookup : (s.allocateClosure f n (saved ++ args)).1.heap address = some old :=
    (s.allocate_preserves_lookup _ _ (Nat.ne_of_lt
      (rel.sourceWellFormed.heapBelowNext _ _ lookup))).trans lookup
  obtain ⟨done, free, kept, final, finalCounts, finalClosures⟩ :=
    releaseExclusiveClosure next nextCounts nextClosures oldLookup exclusive payload (by omega)
  obtain ⟨_, _, effect⟩ := Memory.State.mallocFree_eq_some free
  rw [a.extend_extends.toBlock_eq (rel.heapAddressBelow lookup)] at free
  have distinct : m.nextBlock ≠ a.embedding address := by
    intro eq
    have h := rel.heapBlockValid lookup
    rw [← eq] at h
    exact Nat.lt_irrefl _ h
  obtain ⟨copied, first, rest⟩ := closureSetMemory_append stores
  obtain ⟨released, release, last⟩ := closureSetMemory_mallocFree distinct rest free
  have oldLen := argumentsRelation_length savedRel
  have newLen := argumentsRelation_length tail
  have run : FixArgs m (.pointer (a.embedding address) Offset.zero) vs
      (.pointer m.nextBlock Offset.zero) done :=
    ⟨_, _, _, _, created, copied, released, rfl, prefixRead, by omega, by omega,
      by rw [oldLen, newLen, ← List.length_append]; exact alloc, first, release,
      by simpa using last, rfl⟩
  have before : m.PreservesReservedBlocks reserved full :=
    { frontierMonotone := preserve.frontierMonotone
      agrees := fun b h => preserve.agrees b (valid b h) }
  rw [make.state_eq, make.result_eq]
  refine ⟨_, done, a.extend, prefix_external (newLen.trans size.symm) run, a.extend_extends,
    before.trans kept, final, finalCounts, finalClosures, ?_, value⟩
  intro premise member
  exact releases _ member next oldLookup effect
    (allocations _ member rel preserve nextClosures
      (by rw [List.length_append]; omega) (held _ member))

/-- The exclusive case with no extra caller predicates. -/
theorem countedUnderApplications {base : Runtime.Interface}
    (pointers : ∀ f, ∃ b o, code f = .pointer b o) :
    CountedApplicationsRefine (withPrefixes base) ids code
      CertiLean.Runtime.exclusiveUnderApply 0 :=
  countedUnderApplicationsWith pointers (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- Add proper-prefix applications to any already proved application
contract. Previously supported executions use the same rules as before. -/
theorem CountedApplicationsRefine.withPrefixes {base : Runtime.Interface} {apply}
    (prior : CountedApplicationsRefine base ids code apply 0)
    (pointers : ∀ f, ∃ b o, code f = .pointer b o) :
    CountedApplicationsRefine (ClosureApplicationRuntimeLayer.withPrefixes base) ids code
      (fun c xs s t v => apply c xs s t v ∨ CertiLean.Runtime.exclusiveUnderApply c xs s t v) 0 :=
  CountedApplicationsRefineWith.union (added := PrefixCall base) prior
    (countedUnderApplications pointers)

end CertiLean.CompCert.V318.Concrete.Runtime
