/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Built.Objects

/-! # Fixed-size caller objects outside the release cascade

Lean 4.37's lean_task_object, lean_promise_object and lean_external_object
have a header and two, one and two pointer-sized fields respectively.
Here the caller supplies a snapshot. There is no scheduler or finalizer step.
-/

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

/-- The two count classes that no release changes. -/
def DropStopped (rc : RefCount) : Prop := rc = .uncounted ∨ rc = .stuck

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

/-- Store each pointer and the count. The resulting block carries the tag,
the count encoding and the indicated words at byte offsets 8 and 16. -/
theorem HeapHeld.exists_opaque (held : HeapHeld need codes strings reserved w s m)
    (fields : OpaqueFields w p kind words) (stop : DropStopped rc) :
    ∃ later, m.PreservesExistingBlocks later ∧
      HeapHeld need codes strings reserved w.extend (s.allocate (opaqueObject rc kind p)).1 later ∧
      HeaderTagRelation later m.nextBlock kind.encode ∧
      (∃ r, DecRef.CountAt later m.nextBlock Offset.zero r ∧ rc.Encodes r) ∧
      ∀ i word, words[i]? = some word →
        later.load .int64 m.nextBlock (Int.ofNat (8 + 8 * i)) = some word := by
  have stopped : rc.Live ∧ rc.IncrementFits 0 ∧ ∃ r, rc.Encodes r := by
    rcases stop with rfl | rfl
    · exact ⟨trivial, trivial, 0, rfl⟩
    · exact ⟨trivial, trivial, Int32.minValue, by unfold RefCount.Encodes; decide⟩
  obtain ⟨live, fits, r, enc⟩ := stopped
  have valid : (opaqueObject rc kind p).Valid RuntimeLimits.lean64 := by
    refine ⟨live, ?_⟩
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
  obtain ⟨placed, alloc, _, writable, tagRead, header, reads⟩ := exists_specialBlock m (kind := kind) kept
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
      later.load .int64 m.nextBlock (Int.ofNat (8 + 8 * i)) = some word := by
    intro i word mem
    rw [Memory.State.load_store_other_same_block store (.inl (by simp [Memory.chunkSize]; omega))]
    exact (reads i word mem).2
  refine ⟨later, allocated.preservesExistingBlocks, ?_, tag', ⟨r, count, enc⟩, loads⟩
  · refine (held.place (containers := false) valid ?_ allocated
      ⟨⟨r, count, enc⟩, fits, fun _ => (Memory.State.validAccess_store store ..).trans writable⟩ ?_).2
    · cases fields <;> intro _ _ _ <;> exact nofun
    · have release : ReleasedObjects.Fresh w.extend (opaqueObject rc kind p) later m.nextBlock :=
        fields.released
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
                  exact ⟨loads 0 _ rfl, _, loads 1 _ rfl⟩ }
      | _ => exact { released := fun _ => release, others := fun _ _ _ => tag' }

end CertiLean.CompCert.V318.Concrete.Runtime
