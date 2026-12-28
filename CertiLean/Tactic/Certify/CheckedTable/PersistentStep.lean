/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.PersistentHeap

/-!
# Local invariants of persistent blocks across interleavings

All seven changes available to another thread keep old zero-count blocks
intact. The two simulation directions can therefore both carry the same
extra predicate, including the block's payload and access permissions.
-/
@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer Change CellKind)
namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks
open Contract

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w next : BlockAllocation}
  {s t : CertiLean.Runtime.State} {m out : Memory.State} {names : SourceAddress → Block}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ghost : MpzGhost}
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {b : Block} {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {c : Change}

/-- The count remains zero if the whole block is unchanged. -/
theorem zero_after (before : DecRef.CountAt m b .zero 0) (eq : m.AgreesAt out b) :
    DecRef.CountAt out b .zero 0 := by
  unfold DecRef.CountAt
  rw [← eq.load]
  exact before

/-- Marking changes only counts belonging to one thread. -/
theorem mark_keeps {words : List Value} (mark : MarkRun words m out)
    (zero : DecRef.CountAt m b .zero 0) : m.AgreesAt out b := by
  induction mark with
  | done => exact .refl _ _
  | tagged _ _ ih | skip _ _ _ ih => exact ih zero
  | mark read positive store _ _ ih =>
    have keeps := Memory.State.store_agreesAt_of_ne (observedBlock := b) (fun eq => by
      subst b
      rw [DecRef.CountAt.unique read zero] at positive
      exact absurd positive (by unfold OneThread; decide +kernel)) store
    exact keeps.trans (ih (zero_after zero keeps))

/-- A shared count points to a different block from a persistent count. -/
private theorem other {p : Block} (zero : DecRef.CountAt m b .zero 0) (shared : SharedAt m p) :
    b ≠ p := by
  rintro rfl
  obtain ⟨_, read, negative, _⟩ := shared
  rw [DecRef.CountAt.unique read zero] at negative
  exact absurd negative (by decide +kernel)

/-- Initializing a new one- or two-word cell touches no old blocks. -/
theorem cell_keeps {k : CellKind} {args : List Value} {r : Value}
    (made : RefCell.Make k args m r out) : m.PreservesExistingBlocks out := by
  obtain ⟨_, _, _, _, _, _, _, malloc, s₁, s₂, s₃, tail⟩ := made
  have fresh : ¬ m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have kept := (((Memory.State.malloc_preservesExistingBlocks malloc).store fresh s₁).store
    fresh s₂).store fresh s₃
  split at tail
  · exact tail.symm ▸ kept
  · exact kept.store fresh tail

/-- Each allowed C change preserves every persistent block. This argument
uses the actual target reads and stores and does not assume a source alias
condition for any of the other threads. -/
theorem move_keeps (move : Moves ghost names c m out) (live : m.validBlock b)
    (zero : DecRef.CountAt m b .zero 0) : m.AgreesAt out b := by
  cases move with
  | count read negative _ _ _ store =>
    refine Memory.State.store_agreesAt_of_ne ?_ store
    intro eq
    subst b
    rw [DecRef.CountAt.unique read zero] at negative
    exact absurd negative (by decide +kernel)
  | free shared freed => exact Memory.State.mallocFree_agreesAt_of_ne (other zero shared) freed
  | make _ _ kept _ _ _ mark =>
    have eq := kept.agrees b live
    exact eq.trans (mark_keeps mark (zero_after zero eq))
  | cell _ _ _ made mark =>
    have eq := (cell_keeps made).agrees b live
    exact eq.trans (mark_keeps mark (zero_after zero eq))
  | finish _ shared _ _ _ _ stores | force _ shared _ _ _ stores =>
    obtain ⟨_, first, second⟩ := stores
    have ne := other zero shared
    exact (Memory.State.store_agreesAt_of_ne ne first).trans
      (Memory.State.store_agreesAt_of_ne ne second)
  | write _ shared _ _ store =>
    exact Memory.State.store_agreesAt_of_ne (other zero shared) store

/-- A local block invariant required at persistent objects only. -/
structure OnPersistent (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State →
    Block → Prop) : Prop where
  fact : BlockFact held
  counted : ∀ ⦃w o m b⦄, o.header.references ≠ .uncounted → held w o m b

/-- Retain the block fact across corresponding changes of memory and heap.
Embedding extensions cover newly allocated, counted objects as well. -/
theorem OnPersistent.preserve (facts : OnPersistent held)
    (relation : AllocationStateRelation ids reserved w s m)
    (counts : CountsReady 0 w s m) (prior : AtBlocks held w s m)
    (ext : w.Extends next) (old : OldPersistent s t)
    (keep : ∀ ⦃b⦄, m.validBlock b → DecRef.CountAt m b .zero 0 → m.AgreesAt out b) :
    AtBlocks held next t out := by
  intro a o found
  by_cases fixed : o.header.references = .uncounted
  · have lookup := old found fixed
    have below := relation.heapAddressBelow lookup
    have valid : m.validBlock (w.embedding a) := by
      rw [Memory.State.validBlock, relation.targetNext_eq]
      exact w.embedding.maps_below below
    obtain ⟨⟨rc, read, encodes⟩, _⟩ := counts a o lookup
    rw [fixed] at encodes
    obtain rfl : rc = 0 := encodes
    rw [ext.toBlock_eq below]
    exact facts.fact.transport ext (keep valid read) (prior _ _ lookup)
  · exact facts.counted fixed

/-- The ordinary sharing law carries a persistent predicate. -/
theorem OnPersistent.share (facts : OnPersistent held)
    (shares : SharesObjects (WithCounts 0 good)) :
    SharesObjects (WithCounts 0 (Along held good)) := by
  intro ids reserved w s t m vs words rel tied related run
  obtain ⟨marked, mark, steps⟩ := shares rel ⟨tied.1, tied.2.1⟩ related run
  exact ⟨_, mark, steps.extension, steps.frame, steps.relation, steps.tied.1, steps.tied.2,
    facts.preserve rel tied.1 tied.2.2 steps.extension (.share run)
      (fun _ _ zero => mark_keeps mark zero)⟩

/-- Restore the extra invariant after one matching source and C change. -/
private theorem OnPersistent.step (facts : OnPersistent held)
    (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 (Along held good) w s m)
    (step : c.Step s t) (move : Moves ghost names c m out)
    (steps : StepsTo (WithCounts 0 good) ids reserved w m next t out) :
    StepsTo (WithCounts 0 (Along held good)) ids reserved w m next t out :=
  ⟨steps.extension, steps.frame, steps.relation, steps.tied.1, steps.tied.2,
    facts.preserve relation tied.1 tied.2.2 steps.extension (.change step)
      (fun _ live zero => move_keeps move live zero)⟩

/-- The strengthened route both admits and tracks all scheduled changes.
The calling thread may use the additional block facts on either side. -/
theorem OnPersistent.survives {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {base : BlockAllocation} (facts : OnPersistent held) (framed : ghost.Framed)
    [ghost.headed.Route base] (on : need.survives = true) :
    Survives ghost.headed (WithCounts 0 (Along held (RouteTie need code strings ghost.headed base))) ∧
      Tracks ghost.headed (WithCounts 0 (Along held (RouteTie need code strings ghost.headed base))) := by
  obtain ⟨drops, tasks, cells⟩ := RouteNeeds.survives_iff.mp on
  constructor
  · apply Survives.of_step
    intro ids reserved w s t m c relation tied live step
    obtain ⟨later, out, steps, moves⟩ := RouteTie.survivesStep framed drops tasks cells
      relation ⟨tied.1, tied.2.1⟩ live step
    exact ⟨_, _, facts.step relation tied step (moves _ fun _ _ => rfl) steps, moves⟩
  · apply Tracks.of_step
    intro ids reserved w s t m out c names relation tied live step agree move
    obtain ⟨later, steps, agree'⟩ := RouteTie.tracksStep framed drops tasks cells
      relation ⟨tied.1, tied.2.1⟩ live step agree move
    exact ⟨_, facts.step relation tied step move steps, agree'⟩

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks
