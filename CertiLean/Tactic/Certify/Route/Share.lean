/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.SharedFields
public import CertiLean.Tactic.Certify.Route.Mark

/-!
# Sharing values with other threads under the tie of a counted body

A call that starts a task or resolves a promise first gives every object of one thread that its
arguments reach through objects of one thread a thread-shared count (`lean_mark_mt`, Lean 4.37.0
object.cpp:680-742). `SharesObjects good`: every run of this loop on the source heap (`ShareRun`) has a
run on the memory (`MarkRun`), which leads to the final state of the source run and keeps the tie `good`.

`RouteTie.sharesObjects` proves it for the tie of a counted body, by `RouteTie.shareRun`. Both loops visit
the objects in the same order, so the proof is an induction over the source run with one store of a count
word for each object that is marked (`RouteTie.recount`).

The result holds for every program and code map, for every tie with `drops` and `tasks`, and for every
list of values. It says nothing about a run that shares an object whose count overflowed: `ShareRun`
has no step there.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean (Name)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC

/-- **The runtime shares every list of values at the tie `good`.** At every related world, state and memory
with the tie, each run of the loop of `lean_mark_mt` on the source heap has a run on the memory from the
related words, which leads to the final state of the source run. -/
def SharesObjects (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄
    ⦃values : List SourceValue⦄ ⦃words : List Value⦄,
    AllocationStateRelation ids reserved allocation state memory →
    good allocation state memory →
    allocation.ArgumentsRelation values words →
    CertiLean.Runtime.ShareRun state values later →
    ∃ marked, MarkRun words memory marked ∧
      StepsTo good ids reserved allocation memory allocation later marked

/-- Related arguments are related one by one, as values of the heap. -/
theorem BlockAllocation.ArgumentsRelation.forall₂ {allocation : BlockAllocation}
    {values : List SourceValue} {words : List Value}
    (related : allocation.ArgumentsRelation values words) :
    List.Forall₂ (Runtime.ValueRelation allocation.embedding.toBlock) values words := by
  induction related with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.representation ih

namespace RouteTie

variable {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- **The loop of `lean_mark_mt` on the memory follows the loop on the source heap**, from every list
of values and the list of their words. The counts keep no room for further references: the largest
count that is not frozen is smaller for a thread-shared object than for one of one thread. -/
theorem shareRun (framed : ghost.Framed) (drops : need.drops = true) (tasks : need.tasks = true)
    {values : List SourceValue} {words : List Value}
    (held : TieHeld projectionIds reserved 0 (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (related : List.Forall₂ (ValueRelation allocation.embedding.toBlock) values words)
    (run : CertiLean.Runtime.ShareRun state values later) :
    ∃ marked, MarkRun words memory marked ∧
      TieHeld projectionIds reserved 0 (RouteTie need code strings ghost.headed entry) allocation
        later marked ∧ memory.PreservesReservedBlocks reserved marked := by
  induction run generalizing memory words with
  | done => cases related; exact ⟨memory, .done, held, .refl _ _⟩
  | tagged _ ih =>
      obtain _ | ⟨head, rest⟩ := related
      cases head with
      | tagged =>
          obtain ⟨marked, walk, kept⟩ := ih held rest
          exact ⟨marked, .tagged (taggedWord_mod_two _) walk, kept⟩
  | skip found shared _ ih =>
      obtain _ | ⟨head, rest⟩ := related
      cases head with
      | heap address =>
          obtain ⟨marked, walk, kept⟩ := ih held rest
          obtain ⟨⟨rc, read, encodes⟩, -⟩ := held.counts _ _ found
          refine ⟨marked, .skip read ?_ walk, kept⟩
          rcases shared with zero | ⟨n, many⟩
          · rw [zero] at encodes
            obtain rfl : rc = 0 := encodes
            decide
          · rw [many] at encodes
            obtain ⟨_, below, count⟩ := encodes
            have drop : CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP.toInt = -0x60000000 := by decide
            exact ⟨by omega, by rw [Int32.lt_iff_toInt_lt, count, drop]; omega⟩
  | @mark state later address object n children sources found single pushed _ ih =>
      obtain _ | ⟨head, rest⟩ := related
      cases head with
      | heap address =>
          obtain ⟨⟨rc, read, encodes⟩, -, writable⟩ := held.counts _ _ found
          have number : object.header.references.count? = some n := by rw [single]; rfl
          rw [single] at encodes
          obtain ⟨stored, store⟩ := memory.store_exists_of_validAccess _ _ _
            (.int (markedCount rc).toUInt32) (writable (by rw [single]; exact nofun))
          obtain ⟨fields, reads, all⟩ := exists_markFields held.relation
            (fun children pushed => (held.tied.released drops).1 _ _ found n children number pushed)
            (held.tied.released drops).2
            ⟨code, held.tied.closureHeap (Bool.or_eq_true_iff.mpr (.inl drops))⟩
            held.tied.mpzHeaders (held.tied.scalarHeaders drops) (held.tied.tasks tasks) found single
            pushed
          have again := recount framed.headed held found
            (references := object.header.references.share) (rc := markedCount rc)
            (.inr (.inl ⟨n, number⟩)) (by rw [single]; exact encodes_markedCount encodes) (by
              rw [single, CertiLean.Runtime.RefCount.share]
              split
              · assumption
              · trivial) store
          obtain ⟨marked, walk, kept, frame⟩ := ih again (all.reverse.append rest)
          refine ⟨marked, .mark read (show 0 < rc.toInt by have := encodes.1; have := encodes.2; omega)
            store (reads.storeCount store) walk, kept,
            Memory.State.PreservesReservedBlocks.trans ⟨?_, fun block blockReserved => ?_⟩ frame⟩
          · rw [Memory.State.nextBlock_store store]
            exact Nat.le_refl _
          · refine Memory.State.store_agreesAt_of_ne (fun same => ?_) store
            exact held.relation.heapBlock_not_reserved found (by rw [← same]; exact blockReserved)

/-- **The tie of a counted body shares every list of values**, when it has the parts of the releases and of
the tasks. -/
theorem sharesObjects (framed : ghost.Framed) (drops : need.drops = true) (tasks : need.tasks = true) :
    SharesObjects (WithCounts 0 (RouteTie need code strings ghost.headed entry)) := by
  intro ids reserved allocation state later memory values words relation held related run
  obtain ⟨marked, walk, kept, frame⟩ :=
    shareRun framed drops tasks ⟨relation, held.1, held.2⟩ related.forall₂ run
  exact ⟨marked, walk, .refl _, frame, kept.relation, kept.counts, kept.tied⟩

end RouteTie

end CertiLean.CompCert.V318.Concrete.Runtime
