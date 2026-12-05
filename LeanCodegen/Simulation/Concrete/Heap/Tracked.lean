/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Counts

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
* `KeepsIncrementZero premise`: a further entry premise kept by the same pair, from the premises
  of `CountsReady.increment_zero` other than `CountsReady 0`.
-/


namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.OwnershipIncrement
open LeanCodegen.EmitC.OwnershipIncrementExecution
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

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
    (small : n ≤ LeanCodegen.Runtime.RcModel.LEAN_RC_INC_MAX)
    (step : LeanCodegen.Runtime.Increment sourceValue n.toNat check false source later)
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
        simp only [LeanCodegen.Runtime.State.replaceObject,
          LeanCodegen.Runtime.Heap.insert, ↓reduceIte,
          Option.some.injEq] at candidateLookup
        subst candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, _, writable⟩ := counts address object lookup
        have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
        subst rc_eq
        have incremented := encodes.incRefN small
        refine ⟨?_, incremented.incrementFits_zero, writable⟩
        rcases write with stored | ⟨unchanged, memory_eq⟩
        · exact ⟨_, DecRef.CountAt.of_store (offset := Offset.zero) stored, incremented⟩
        · subst memory_eq
          rw [unchanged] at incremented
          exact ⟨rc, read, incremented⟩
      · simp only [LeanCodegen.Runtime.State.replaceObject,
          LeanCodegen.Runtime.Heap.insert, same, ↓reduceIte]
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
`KeepsIncrementZero premise`: the entry premise `premise` (on a world, a source state and a
target memory) is kept by the pair of a source increment by `n ≤ LEAN_RC_INC_MAX` and its target
effect `IncrementTarget`, from a state with the allocation state relation (the premises of
`CountsReady.increment_zero` other than `CountsReady 0` itself, which that lemma keeps across the
same pair).
-/
def KeepsIncrementZero
    (premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source later : LeanCodegen.Runtime.State}
    {memory laterMemory : Memory.State} {sourceValue : LeanCodegen.Runtime.Value} {n : USize}
    {check : Bool},
    AllocationStateRelation ids reserved allocation source memory →
    n ≤ LeanCodegen.Runtime.RcModel.LEAN_RC_INC_MAX →
    LeanCodegen.Runtime.Increment sourceValue n.toNat check false source later →
    IncrementTarget allocation sourceValue n memory laterMemory →
    premise allocation source memory → premise allocation later laterMemory

end LeanCodegen.CompCert.V318.Concrete.Runtime
