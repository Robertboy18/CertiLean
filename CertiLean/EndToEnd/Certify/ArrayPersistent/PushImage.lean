/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushMark

/-! # Reusing a published array as the input to another copying push -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

variable {w : BlockAllocation} {s : CertiLean.Runtime.State} {m n : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {a : SourceAddress} {cap : Nat} {vs : List SourceValue} {v : SourceValue} {x : Value}

/-- A persistent source object maps to an odd tag or a valid zero-count pointer. -/
theorem wordOfPersistent (relation : AllocationStateRelation ids reserved w s m)
    (counts : CountsReady 0 w s m) (live : s.Persistent v)
    (object : CertiLean.Runtime.Value.IsObject v) (related : w.ValueRelation v x) :
    Word m x := by
  cases related.representation with
  | heap a =>
    obtain ⟨o, found, zero⟩ := live _ rfl
    obtain ⟨rc, load, encoded⟩ := (counts _ _ found).1
    rw [zero] at encoded
    change rc = 0 at encoded
    subst rc
    exact .inr ⟨_, rfl, relation.heapBlockValid found, load⟩
  | tagged n =>
    refine .inl ⟨_, rfl, ?_⟩
    exact IsScalarRuntimeLayer.taggedWord_odd _
  | _ => cases object

/-- The walk stores only count words, so every load from byte 4 of a block is unchanged. -/
theorem walkKeepsAbove {program : Clight.ProgramInput} (effect : MarkPersistentMemory program m n)
    (b : Block) (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset) :
    n.load chunk b offset = m.load chunk b offset := by
  induction effect with
  | done => rfl
  | mark _ store _ ih => rw [ih]; exact Memory.State.load_store_count store _ _ above

/-- Count stores leave the array header fields and occupied slots intact. -/
private theorem acrossWalk {program : Clight.ProgramInput} {b : Block}
    {count : CertiLean.Runtime.RefCount} {size : Nat} {xs : List Value}
    (array : ArrayBlock m b count size cap xs)
    (effect : MarkPersistentMemory program m n) : ArrayBlock n b .uncounted size cap xs := by
  induction effect generalizing count with
  | done =>
    exact array.count (fun _ _ _ => rfl) (fun _ _ => rfl) False.elim (fun h => nomatch h)
  | mark _ store _ ih =>
    apply ih (count := .uncounted)
    exact array.count (fun _ _ h => Memory.State.load_store_count store _ _ h)
      (fun _ _ => Memory.State.validAccess_store store _ _ _ _) False.elim
      (fun h => nomatch h)

/-- Publication only writes reserved globals and count words. Thus the new image can be
recovered from the array tie immediately before publication and the relation after it. -/
theorem afterPublication {program : Clight.ProgramInput} {stored walked published : Memory.State}
    {slot cell : Block} {target : Value}
    (start : MarkState ids reserved w 0 (pushed s cap vs v) m)
    (rs : reserved slot) (rc : reserved cell)
    (store : m.store .int64 slot 0 target = some stored)
    (walk : MarkPersistentMemoryRun program [target] stored [] walked)
    (publish : walked.store .int32 cell 0 (.int 1) = some published)
    (release : published.store .int32 cell 4 (.int 0) = some n)
    (finish : MarkState ids reserved w 0 (marked s cap vs v) n)
    (children : ∀ y ∈ vs ++ [v], (marked s cap vs v).Persistent y) :
    Image w (marked s cap vs v) n s.next (Contract.pushCapacity vs.length cap)
      (vs ++ [v]) := by
  have found : (pushed s cap vs v).heap s.next = some (result cap vs v) :=
    CertiLean.Runtime.State.allocate_lookup _ _
  have final : (marked s cap vs v).heap s.next = some ((result cap vs v).withReferences .uncounted) :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  have outside := start.relation.heapBlock_not_reserved found
  have first : m.AgreesAt stored (w.embedding s.next) :=
    Memory.State.store_agreesAt_of_ne (fun eq => outside (eq ▸ rs)) store
  have apart : w.embedding s.next ≠ cell := fun eq => outside (eq ▸ rc)
  have last := (Memory.State.store_agreesAt_of_ne apart publish).trans
    (Memory.State.store_agreesAt_of_ne apart release)
  obtain ⟨_, _, _, _, eq⟩ := start.relation.sourceWellFormed.validObjects _ _ found |>.2
  obtain ⟨rc', load, encoded⟩ := (finish.counts _ _ final).1
  change rc' = 0 at encoded
  subst rc'
  rcases start.kinds _ _ found (fun h => nomatch h) with
    ⟨_, _, _, impossible⟩ | ⟨size, c, values, xs, payload, block, slots⟩ | ⟨impossible, _⟩
  · cases impossible
  · cases payload
    have after := (acrossWalk (block.ofAgreesAt first) walk.markPersistentMemory).ofAgreesAt last
    have len := after.2.1
    refine ⟨final, children, xs, ⟨finish.relation.heapBlockValid final, load, ?_, after.2.2.1, ?_⟩,
      len.symm, slots⟩
    · rw [len]; exact after.1
    · intro x mem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
      have he := len ▸ hi
      exact wordOfPersistent finish.relation finish.counts (children _ (List.getElem_mem he))
        (eq _ (List.getElem_mem he)) (slots i he hi)
  · change some (vs ++ [v]) = some [] at impossible
    simp at impossible

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
