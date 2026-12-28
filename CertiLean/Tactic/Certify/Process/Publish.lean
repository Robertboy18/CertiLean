/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Registered
public import CertiLean.Tactic.Certify.CheckedTable.Persistent

/-!
# Constructing the starting block of a persistent pure task

The no-input writer keeps a completed task over an existing static
Except.ok (). A caller can use any persistent result instead.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.FixedTask

variable {codes : Name → Value} {reserved : Block → Prop} {w : BlockAllocation}
  {s : CertiLean.Runtime.State} {m : Memory.State} {v : SourceValue}

/-- A task from lean_task_pure starts with exactly one reference. -/
def pureTask (v : SourceValue) :=
  Source.Model.CellKind.finished.object v

/-- At publication the task has become persistent. Its child was
already persistent or immediate, so its count need not change. -/
def publish (s : CertiLean.Runtime.State) (v : SourceValue) :=
  (s.allocate (pureTask v)).1.replaceObject s.next ((pureTask v).withReferences .uncounted)

/-- Registration of this single result, at the actual fresh address. -/
def one (address : SourceAddress) (v : SourceValue) : Slots :=
  fun a => if a = address then some v else none

/-- The fresh count store leaves any old result object in place. -/
theorem at_published (held : HeapHeld .all codes True reserved w s m) (fixed : FixedValue s v) :
    At (publish s v) s.next v := by
  refine ⟨⟨_, CertiLean.Runtime.Heap.insert_self _ _ _, rfl, rfl, rfl⟩, ?_⟩
  cases fixed with
  | tagged n => exact .tagged n
  | heap found rc =>
    have other := Nat.ne_of_lt (held.wellFormed.heapBelowNext _ _ found)
    exact .heap ((CertiLean.Runtime.Heap.insert_other _ _ _ _ other).trans
      ((s.allocate_preserves_lookup _ _ other).trans found)) rc

/-- The ordinary Task.pure row produces exactly the fresh state.
The once-cell marking loop visits the already persistent child. -/
theorem published_cell (held : HeapHeld .all codes True reserved w s m) (fixed : FixedValue s v)
    (ty : SourceValue) :
    Source.Model.RefOp.Step (.make .finished) [ty, v] s
      (s.allocate (pureTask v)).1 (.heap s.next) ∧
    CertiLean.Runtime.MarkCell (.heap s.next) (s.allocate (pureTask v)).1 (publish s v) := by
  refine ⟨Source.Model.RefOp.make_step .finished ⟨ty, rfl⟩ fixed.object s, ?_⟩
  change CertiLean.Runtime.MarkPersistent (.heap s.next) _ _
  refine .tail (.mark (children := [v]) (s.allocate_lookup (pureTask v)) nofun rfl) ?_
  have after := (at_published held fixed).value
  cases after with
  | tagged n => exact .tail (.tagged n [] _) (.refl _ _)
  | heap found rc => exact .tail (.persistent found rc) (.refl _ _)

/-- A count store alone preserves all the payload words of an opaque task.
The live-task invariant is only needed before the store. -/
theorem mark {a : SourceAddress} {later : Memory.State}
    (block : TaskBlock w (.task (.finished v)) m (w.embedding a))
    (store : m.store .int32 (w.embedding a) 0 (.int 0) = some later) :
    TaskBlock w (.task (.finished v)) later (w.embedding a) :=
  TaskBlock.of_load (.refl _) (fun _ h => (SpecialHeader.iff_of_storeCount store).mpr h)
    (fun _ => Memory.State.load_store_other_same_block store
      (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)))
    (fun _ => Memory.State.validAccess_store store _ _ _ _)
    (mallocFree_isSome_store store (Int.le_refl _)) block

/-- Construct a physical registration, including the cleared manager and
the result at byte eight. This is a placement theorem over any caller
world. It does not assume an address or a memory for the task. -/
theorem construct (held : HeapHeld .all codes True reserved w s m)
    (value : GraphValue s v) (fixed : FixedValue s v) :
    ∃ later, m.PreservesExistingBlocks later ∧
      HeapHeld .all codes True reserved w.extend (publish s v) later ∧
      Physical (one s.next v) w.extend (publish s v) later ∧
      (ByteStorage w s m → ByteStorage w.extend (publish s v) later) := by
  obtain ⟨obj, word, related⟩ := value.word held
  obtain ⟨_, keep, fresh, _⟩ := held.exists_opaque (.finished obj related)
    (rc := .singleThreaded 1) ⟨Nat.one_pos, (show 1 + 0 < 2 ^ 31 by decide)⟩
  have found := s.allocate_lookup (pureTask v)
  have block : TaskBlock w.extend (.task (.finished v)) _ (w.extend.embedding s.next) :=
    (fresh.objects _ _ found).tasks rfl (by exact nofun)
  obtain ⟨later, store, _, final, carry⟩ := fresh.makePersistent found rfl
  have task := mark block store
  refine ⟨later, keep.store ?_ store, final, ?_, fun bytes => ⟨?_, ?_⟩⟩
  · rw [held.nextBlock]
    exact Nat.lt_irrefl _
  · intro a result chosen
    unfold one at chosen
    split at chosen
    · rename_i same
      subst a
      cases chosen
      exact ⟨at_published held fixed, task⟩
    · cases chosen
  · exact carry byteSpace_fact
      (byteSpace_fact.allocate bytes.1 held w.extend_extends keep
        (byteSpace_fact.allocated fun _ _ _ _ => nofun))
  · exact carry byteOwner_fact
      (byteOwner_fact.allocate bytes.2 held w.extend_extends keep
        (byteOwner_fact.allocated fun _ _ _ _ => nofun))

/-- A finished task survives an extension when its memory block agrees. -/
theorem blockLater {later : BlockAllocation} {after : Memory.State} {b : Block}
    (ext : w.Extends later) (agreement : m.AgreesAt after b)
    (block : TaskBlock w (.task (.finished v)) m b) :
    TaskBlock later (.task (.finished v)) after b :=
  TaskBlock.of_load ext (fun _ h => (SpecialHeader.iff_of_agreesAt agreement).mpr h)
    (fun _ => (agreement.load _ _).symm) (fun _ => (agreement.validAccess _ _ _).symm)
    (mallocFree_isSome_agreesAt agreement) block

/-- Each registered task and any heap result remain physically present in
a graph built over a warm state. This covers reference-count stores too. -/
theorem Physical.laterOn {need : RouteNeeds} {strings : Prop}
    {t : CertiLean.Runtime.State} {slots : Slots}
    {initial : BlockAllocation} {snapshot : Memory.State}
    (physical : Physical slots initial s snapshot)
    (held : HeapHeld need codes strings reserved initial s snapshot) (ext : initial.Extends w)
    (kept : PreservesPersistent initial s snapshot t m) : Physical slots w t m := by
  intro a v chosen
  obtain ⟨⟨⟨_, found, rc, tag, payload⟩, value⟩, block⟩ := physical _ _ chosen
  refine ⟨⟨⟨_, kept.lookup found rc, rc, tag, payload⟩, ?_⟩, ?_⟩
  · cases value with
    | tagged n => exact .tagged n
    | heap child fixed => exact .heap (kept.lookup child fixed) fixed
  · rw [ext.toBlock_eq ((held.relation dispatcherIds).heapAddressBelow found)]
    have agreement := kept.stable found rc
    exact blockLater ext agreement block

/-- The full graph profile is one instance of this transport. -/
theorem Physical.later {t : CertiLean.Runtime.State} {slots : Slots}
    {initial : BlockAllocation} {snapshot : Memory.State}
    (physical : Physical slots initial s snapshot)
    (held : HeapHeld .all codes True reserved initial s snapshot) (ext : initial.Extends w)
    (kept : PreservesPersistent initial s snapshot t m) : Physical slots w t m :=
  physical.laterOn held ext kept

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
