/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Built.Objects

/-! # Fixed-size caller objects outside the release cascade

Lean 4.37's lean_task_object, lean_promise_object and lean_external_object
have a header and two, one and two pointer-sized fields respectively.
Here the caller supplies a snapshot. There is no scheduler or finalizer step.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (HeapObject SpecialTag RefCount Payload)

/-- The owned closure in a snapshot of a task which has yet to finish. -/
def taskClosure : CertiLean.Runtime.TaskState → Option SourceValue
  | .queued v | .waiting _ v => some v
  | _ => none

/-- Storage of the four 64-bit slots of lean_task_imp on LP64. The last
slot comprises priority, cancellation, keep-alive, deletion and padding.
This is a snapshot with no dependents. No scheduler transition is modeled. -/
theorem exists_taskImp (memory : Memory.State) (closure : Value)
    (canonical : Memory.decode .int64 (Memory.encode .int64 closure) = closure)
    (deleted : Bool) :
    ∃ later, memory.PreservesExistingBlocks later ∧
      later.validBlock memory.nextBlock ∧
      ∀ i word, [closure, Value.long 0, .long 0,
        .long (if deleted then 2 ^ 48 else 0)][i]? = some word →
        later.load .int64 memory.nextBlock (Int.ofNat (8 * i)) = some word := by
  let slots := [closure, Value.long 0, .long 0, .long (if deleted then 2 ^ 48 else 0)]
  let allocated := (memory.allocate 0 32).1
  refine ⟨storeSlots memory.nextBlock .int64 (8 * ·) 0 slots allocated,
    preservesExistingBlocks_storeSlots (by simp [Memory.State.validBlock]) 0 slots _
      ((Memory.State.PreservesExistingBlocks.refl memory).allocate 0 32), ?_, ?_⟩
  · unfold Memory.State.validBlock
    rw [nextBlock_storeSlots]
    exact memory.allocate_validBlock_new 0 32
  · intro i word found
    have inside : i < 4 := (List.getElem?_eq_some_iff.mp found).1
    have writable : allocated.validAccess .int64 memory.nextBlock
        (Int.ofNat (8 * (0 + i))) .writable = true :=
      memory.allocate_validAccess 0 32 .int64 _ .writable (Int.natCast_nonneg _)
        (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)
        (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega)
    have read := load_storeSlots_self (block := memory.nextBlock) (chunk := .int64)
      (offset := (8 * ·)) 0 i slots allocated word found writable
      (by intro _ _; simp only [Memory.chunkSize]; omega)
    have eq : Memory.decode .int64 (Memory.encode .int64 word) = word := by
      have member : word ∈ slots := List.mem_of_getElem? found
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact canonical
      all_goals exact Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl trivial
    rw [eq, Nat.zero_add] at read
    exact read

/-- A layout of a task, a promise pointing to a task or an external
object. Finished tasks have a result and a null implementation pointer.
The external tokens denote opaque block identifiers. -/
inductive OpaqueFields (w : BlockAllocation) : Payload → SpecialTag → List Value → Prop
  | finished {v word} (obj : v.IsObject) (related : w.ValueRelation v word) :
      OpaqueFields w (.task (.finished v)) .task [word, .long 0]
  | pending {t : CertiLean.Runtime.TaskState} (valid : t.Valid)
      (unfinished : ∀ v, t ≠ .finished v) (imp : Block) :
      OpaqueFields w (.task t) .task [.long 0, .pointer imp Offset.zero]
  | promise {a word} (related : w.ValueRelation (.heap a) word) :
      OpaqueFields w (.promise a) .promise [word]
  | external (cls data : Nat) :
      OpaqueFields w (.external cls data) .external (Contract.externalWords cls data)

variable {w : BlockAllocation} {p : Payload} {kind : SpecialTag} {words : List Value}
  {need : RouteNeeds} {codes : Name → Value} {strings : Prop} {reserved : Block → Prop}
  {s : CertiLean.Runtime.State} {m : Memory.State} {rc : RefCount}

/-- The counts of a live object that its count word can hold: from 1 to 2^31 - 1 for an object of one
thread, from 1 to 0x5fffffff for one that threads share, and the two classes that no release changes. -/
def CountHeld (rc : RefCount) : Prop := rc.Live ∧ rc.IncrementFits 0

/-- The word of such a count. -/
theorem CountHeld.encodes (held : CountHeld rc) : ∃ word, rc.Encodes word := by
  obtain ⟨live, fits⟩ := held
  cases rc with
  | uncounted => exact ⟨0, rfl⟩
  | stuck => exact ⟨Int32.minValue, by unfold RefCount.Encodes; decide⟩
  | singleThreaded n =>
    have positive : 0 < n := live
    have small : n + 0 < 2 ^ 31 := fits
    exact ⟨Int32.ofInt n, positive, Int32.toInt_ofInt_of_le (by omega) (by omega)⟩
  | multiThreaded n =>
    have positive : 0 < n := live
    have small : n + 0 < 0x60000000 := fits
    exact ⟨Int32.ofInt (-n), positive, by omega, Int32.toInt_ofInt_of_le (by omega) (by omega)⟩

/-- The represented object, with the tag and zero auxiliary field of its layout. -/
def opaqueObject (rc : RefCount) (kind : SpecialTag) (p : Payload) : HeapObject :=
  ⟨⟨rc, kind.encode, 0⟩, p⟩

/-- An opaque object meets the release invariant at every count. The loop frees an external object
of a plain class, and no release of the source model frees another opaque object. -/
theorem OpaqueFields.released (fields : OpaqueFields w p kind words) :
    (opaqueObject rc kind p).Released true true true := by
  cases fields with
  | external cls data => exact .of_external rfl
  | _ => exact .of_children_eq_none rfl

/-- The block of a task or a promise with its header and its words, and that of an external object that `free`
takes, is as the tie of the route asks (`TaskBlock`), at a later world too. -/
theorem OpaqueFields.taskBlock (fields : OpaqueFields w p kind words) {later : BlockAllocation}
    (extension : w.Extends later) {memory : Memory.State} {block : Block}
    (header : kind ≠ .external → SpecialHeader kind memory block)
    (frees : (memory.mallocFree block).isSome = true)
    (reads : ∀ i word, words[i]? = some word →
      memory.validAccess .int64 block (Int.ofNat (8 + 8 * i)) .writable = true ∧
        memory.load .int64 block (Int.ofNat (8 + 8 * i)) = some word) :
    TaskBlock later p memory block := by
  cases fields with
  | finished _ related =>
    exact ⟨header nofun, ⟨_, BlockAllocation.ValueRelation.transport extension related, (reads 0 _ rfl).2⟩,
      (reads 1 _ rfl).2⟩
  | promise related =>
    exact ⟨header nofun, _, BlockAllocation.ValueRelation.transport extension related,
      (reads 0 _ rfl).2⟩
  | external => exact frees
  | @pending t _ unfinished _ =>
    have held : SpecialHeader .task memory block ∧ memory.load .int64 block 8 = some (.long 0) ∧
        (∃ data, memory.load .int64 block 16 = some data ∧ data ≠ .long 0) ∧
        memory.validAccess .int64 block 8 .writable = true ∧
        memory.validAccess .int64 block 16 .writable = true :=
      ⟨header nofun, (reads 0 _ rfl).2, ⟨_, (reads 1 _ rfl).2, nofun⟩, (reads 0 _ rfl).1,
        (reads 1 _ rfl).1⟩
    cases t with
    | finished v => exact absurd rfl (unfinished v)
    | _ => exact held

/-- Store each pointer and the count. The resulting block carries the tag,
the count encoding and the indicated words at byte offsets 8 and 16. -/
theorem HeapHeld.exists_opaque (held : HeapHeld need codes strings reserved w s m)
    (fields : OpaqueFields w p kind words) (counts : CountHeld rc) :
    ∃ later, m.PreservesExistingBlocks later ∧
      HeapHeld need codes strings reserved w.extend (s.allocate (opaqueObject rc kind p)).1 later ∧
      HeaderTagRelation later m.nextBlock kind.encode ∧
      (∃ r, DecRef.CountAt later m.nextBlock Offset.zero r ∧ rc.Encodes r) ∧
      ∀ i word, words[i]? = some word →
        later.load .int64 m.nextBlock (Int.ofNat (8 + 8 * i)) = some word := by
  obtain ⟨r, enc⟩ := counts.encodes
  have valid : (opaqueObject rc kind p).Valid RuntimeLimits.lean64 := by
    refine ⟨counts.1, ?_⟩
    cases fields with
    | finished obj _ => exact ⟨rfl, rfl, obj⟩
    | pending ok _ _ => exact ⟨rfl, rfl, ok⟩
    | promise | external => exact ⟨rfl, rfl⟩
  have kept : ∀ word ∈ words, Memory.decode .int64 (Memory.encode .int64 word) = word := by
    cases fields with
    | finished obj rel =>
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro word (rfl | rfl)
      · exact OnceStatics.decode_encode_int64_of_object rel.representation obj
      · rfl
    | promise rel =>
      intro word mem
      cases List.mem_singleton.mp mem
      exact OnceStatics.decode_encode_int64_of_object rel.representation trivial
    | pending | external =>
      simp only [Contract.externalWords, List.mem_cons, List.not_mem_nil, or_false]
      rintro word (rfl | rfl) <;>
        exact Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl trivial
  obtain ⟨placed, alloc, _, writable, tagRead, frees, header, reads⟩ :=
    exists_specialBlock m (kind := kind) kept
  obtain ⟨later, store⟩ := placed.store_exists_of_validAccess .int32 m.nextBlock 0
    (.int r.toUInt32) writable
  have count : DecRef.CountAt later m.nextBlock Offset.zero r := .of_store store
  have tag : HeaderTagRelation placed m.nextBlock kind.encode :=
    ⟨alloc.freshBlockValid, by cases kind <;> decide, tagRead⟩
  have tag' := tag.store_int32_zero store
  have allocated : ObjectAllocationMemory m later :=
    ⟨alloc.preservesExistingBlocks.store (by simp [Memory.State.validBlock]) store,
      tag'.validBlock, (Memory.State.nextBlock_store store).trans alloc.nextBlock⟩
  have loads : ∀ i word, words[i]? = some word →
      later.validAccess .int64 m.nextBlock (Int.ofNat (8 + 8 * i)) .writable = true ∧
        later.load .int64 m.nextBlock (Int.ofNat (8 + 8 * i)) = some word := by
    intro i word mem
    rw [Memory.State.validAccess_store store,
      Memory.State.load_store_other_same_block store (.inl (by simp [Memory.chunkSize]; omega))]
    exact reads i word mem
  refine ⟨later, allocated.preservesExistingBlocks, ?_, tag', ⟨r, count, enc⟩,
    fun i word mem => (loads i word mem).2⟩
  · refine (held.place (containers := false) valid ?_ allocated
      ⟨⟨r, count, enc⟩, counts.2, fun _ => (Memory.State.validAccess_store store ..).trans writable⟩ ?_).2
    · cases fields <;> intro _ _ _ <;> exact nofun
    · have release : ReleasedObjects.Fresh w.extend (opaqueObject rc kind p) later m.nextBlock :=
        fields.released
      have block : TaskBlock w.extend p later m.nextBlock :=
        fields.taskBlock w.extend_extends (fun other =>
          (SpecialHeader.iff_of_storeCount store).mpr (header (by
            cases fields <;> first | trivial | exact absurd rfl other)))
          ((mallocFree_isSome_store store (Int.le_refl _)).trans frees) loads
      cases fields with
      | external cls data =>
        exact { released := fun _ => release, others := fun _ _ _ => tag'
                scalarHeaders := by
                  rintro _ _ (⟨_, _, _, _, _, eq⟩ | ⟨_, _, _, _, _, eq⟩ | ⟨rfl, _, _, eq, plain⟩) - <;>
                    cases eq
                  exact (SpecialHeader.iff_of_storeCount store).mpr
                    (header ⟨_, plain, (reads 0 _ rfl).2⟩)
                externals := fun _ _ _ eq => by
                  cases eq
                  exact ⟨(loads 0 _ rfl).2, _, (loads 1 _ rfl).2⟩
                tasks := fun _ _ => block }
      | _ => exact { released := fun _ => release, others := fun _ _ _ => tag'
                     tasks := fun _ _ => block }

end CertiLean.CompCert.V318.Concrete.Runtime
