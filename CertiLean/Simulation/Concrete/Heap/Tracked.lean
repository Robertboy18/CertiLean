/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counts

/-!
# Count words without increment room

`CountsReady 0 allocation source memory`: for every object of the source heap, of any kind, the
`m_rc` word at byte 0 of its block encodes its count and is a writable 32-bit location. Its room
clause `IncrementFits 0` holds of every encoded count (`RefCount.Encodes.incrementFits_zero`), so it
asks nothing beyond the pinned word, and it accepts stuck counts (`RefCount.stuck`). It is the count
premise of the counted simulations at headroom 0 (`CountedFramedLocatedRecursive … 0 fact`): the
non-final decrement steps `countedDecRecursive` and `countedCheckedDecRecursive`
(`Heap/Counted.lean`) hold at that headroom, and the increment step there is `framedIncRecursive_zero`.

* `CountsReady.of_zero` adds room for increments by `headroom` that every object has.
* `CountsReady.increment_zero` keeps the premise across the pair of a source increment by
  `n ≤ LEAN_RC_INC_MAX` and its count write, for every count: on a count without room the source
  increment gives `RefCount.stuck` and the word enters the drop band, which encodes `stuck`
  (`RefCount.Encodes.incRefN`). It accepts stuck objects before and after.
* `CountsReady.increment` keeps `CountsReady` at `headroom - n` across the same pair when
  `n ≤ headroom`: `CountsReady.increment_zero` gives the words and `CountsReady.of_zero` the room.
* `KeepsIncrementZero premise`: a further entry premise kept by the same pair, from the premises
  of `CountsReady.increment_zero` other than `CountsReady 0`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`CountsReady 0` and room for increments by `headroom` in total for every object of the source heap
give `CountsReady headroom`.
-/
theorem CountsReady.of_zero {headroom : Nat} {allocation : BlockAllocation}
    {source : Runtime.State} {memory : Memory.State}
    (counts : CountsReady 0 allocation source memory)
    (fits :
      ∀ address object,
        source.heap address = some object → object.header.references.IncrementFits headroom) :
    CountsReady headroom allocation source memory := fun address object lookup =>
  let ⟨count, _, writable⟩ := counts address object lookup
  ⟨count, fits address object lookup, writable⟩

/--
`CountsReady 0` after the pair of a source increment by `n ≤ LEAN_RC_INC_MAX` and its target effect
`IncrementTarget`, for every count: the word of the incremented object encodes the incremented
count (`RefCount.Encodes.incRefN`; a count without room becomes `RefCount.stuck` and the word enters
the drop band), every other object keeps its word, since its block differs from the written one
(the embedding is injective below the source frontier), every encoded count has room for no
increment (`RefCount.Encodes.incrementFits_zero`), and the count write keeps every writable
location. It accepts stuck objects before and after.
-/
theorem CountsReady.increment_zero {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source later : Runtime.State} {memory laterMemory : Memory.State}
    {sourceValue : Runtime.Value} {n : USize} {check : Bool}
    (counts : CountsReady 0 allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (step : CertiLean.Runtime.Increment sourceValue n.toNat check false source later)
    (effect : IncrementTarget allocation sourceValue n memory laterMemory) :
    CountsReady 0 allocation later laterMemory := by
  cases step with
  | taggedChecked payload =>
      have memory_eq : laterMemory = memory := effect
      subst memory_eq
      exact counts
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      intro candidate candidateObject candidateLookup
      rw [effect.validAccess_eq]
      obtain ⟨rc, countAt, write⟩ := effect
      by_cases same : candidate = address
      · subst candidate
        simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, ↓reduceIte,
          Option.some.injEq] at candidateLookup
        subst candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, _, writable⟩ := counts address object lookup
        have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
        subst rc_eq
        have incremented := encodes.incRefN small
        refine ⟨?_, incremented.incrementFits_zero, fun counted => writable fun uncounted =>
          counted (by simp only [uncounted] <;> rfl)⟩
        rcases write with stored | ⟨unchanged, memory_eq⟩
        · exact ⟨_, DecRef.CountAt.of_store (offset := Offset.zero) stored, incremented⟩
        · subst memory_eq
          rw [unchanged] at incremented
          exact ⟨rc, read, incremented⟩
      · simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
          at candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, fits, writable⟩ :=
          counts candidate candidateObject candidateLookup
        refine ⟨⟨oldRc, ?_, encodes⟩, fits, writable⟩
        rcases write with stored | ⟨_, memory_eq⟩
        · exact
            read.of_store_ne
              (fun equal =>
                same
                  (allocation.embedding.injective_below
                    (relation.heapAddressBelow candidateLookup)
                    (relation.heapAddressBelow lookup) equal))
              stored
        · subst memory_eq
          exact read

/--
`CountsReady` after the pair of a source increment by `n ≤ LEAN_RC_INC_MAX`
with `n ≤ headroom` and its target effect: the incremented object's word
encodes the incremented count (`RefCount.Encodes.incRefN_of_incrementFits`),
which has room for `headroom - n` more; every other object keeps its word,
since its block differs from the written one (the embedding is injective below
the source frontier), and its room; and the count write keeps every writable
location.  Consecutive increments can therefore run one after another.  The words are those of
`CountsReady.increment_zero`; the room is added back by `CountsReady.of_zero`.
-/
theorem CountsReady.increment
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {sourceValue : CertiLean.Runtime.Value}
    {n : USize}
    {check : Bool}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (room : n.toNat ≤ headroom)
    (step :
      CertiLean.Runtime.Increment sourceValue n.toNat check false source
        later)
    (effect : IncrementTarget allocation sourceValue n memory laterMemory) :
    CountsReady (headroom - n.toNat) allocation later laterMemory := by
  refine CountsReady.of_zero
    (CountsReady.increment_zero (CountsReady.mono counts (Nat.zero_le _)) relation small step effect)
    ?_
  cases step with
  | taggedChecked payload =>
      intro address object lookup
      exact (counts address object lookup).2.1.mono (Nat.sub_le _ _)
  | @heap object address _ _ _ lookup =>
      intro candidate candidateObject candidateLookup
      by_cases same : candidate = address
      · subst candidate
        simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, ↓reduceIte,
          Option.some.injEq] at candidateLookup
        subst candidateLookup
        show
          (object.header.references.increment n.toNat).IncrementFits
            (headroom - n.toNat)
        apply CertiLean.Runtime.RefCount.IncrementFits.increment
        rw [Nat.add_sub_cancel' room]
        exact (counts address object lookup).2.1
      · simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
          at candidateLookup
        exact (counts candidate candidateObject candidateLookup).2.1.mono (Nat.sub_le _ _)

/--
`KeepsIncrementZero premise`: the entry premise `premise` (on a world, a source state and a
target memory) is kept by the pair of a source increment by `n ≤ LEAN_RC_INC_MAX` and its target
effect `IncrementTarget`, from a state with the allocation state relation (the premises of
`CountsReady.increment_zero` other than `CountsReady 0` itself, which that lemma keeps across the
same pair).
-/
def KeepsIncrementZero
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {sourceValue : CertiLean.Runtime.Value} {n : USize}
    {check : Bool},
    AllocationStateRelation ids reserved allocation source memory →
    n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX →
    CertiLean.Runtime.Increment sourceValue n.toNat check false source later →
    IncrementTarget allocation sourceValue n memory laterMemory →
    premise allocation source memory → premise allocation later laterMemory

end CertiLean.CompCert.V318.Concrete.Runtime
