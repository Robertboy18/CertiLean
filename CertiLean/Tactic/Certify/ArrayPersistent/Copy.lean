/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.ArrayPushCopy
import CertiLean.Tactic.Certify.ArrayTie

/-!
# The copying push on a persistent array

All old elements have already been marked. The increment of each copied pointer therefore
leaves its zero count unchanged. This gives the copying contract a run that preserves *all*
previously allocated blocks, even when the old counts are read-only.
-/

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- An odd tagged word or a live pointer with a zero reference count. -/
def Word (memory : Memory.State) (x : Value) : Prop :=
  (∃ w : UInt64, x = .long w ∧ w % 2 = 1) ∨
    ∃ b, x = .pointer b Offset.zero ∧ memory.validBlock b ∧ DecRef.CountAt memory b Offset.zero 0

/-- The object pointer representation used for an array element. -/
def Canonical (x : Value) :=
  Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x

variable {memory later : Memory.State} {x : Value}

/-- Either kind of persistent word is admissible as an object argument. -/
theorem Word.canonical (h : Word memory x) : Canonical x := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> trivial

/-- Incrementing a copied persistent word leaves the later memory unchanged. -/
theorem Word.increment (h : Word memory x) (preserved : memory.PreservesExistingBlocks later) :
    IncrementWord later x later := by
  rcases h with ⟨w, rfl, odd⟩ | ⟨b, rfl, valid, count⟩
  · exact .inl ⟨w, rfl, odd, rfl⟩
  · refine .inr ⟨b, rfl, 0, ?_, .inr ⟨CertiLean.Runtime.RcModel.incRefN_zero 1, rfl⟩⟩
    unfold DecRef.CountAt at *
    rw [← (preserved.agrees b valid).load]
    exact count

/-- Writing to the newly allocated block preserves each earlier block. -/
private theorem stay {allocated stored : Memory.State} {c : Clight.MemoryChunk}
    {offset : Int} {word : Value} (preserved : memory.PreservesExistingBlocks allocated)
    (store : allocated.store c memory.nextBlock offset word = some stored) :
    memory.PreservesExistingBlocks stored := by
  refine ⟨by rw [Memory.State.nextBlock_store store]; exact preserved.frontierMonotone,
    fun b valid => (preserved.agrees b valid).trans (Memory.State.store_agreesAt_of_ne ?_ store)⟩
  intro eq
  subst b
  exact Nat.lt_irrefl _ valid

/-- The copy loop of lean_copy_expand_array with every increment discharged at a zero count
or a tagged word. It also leaves the newborn array's own count and permissions unchanged. -/
theorem copy (xs : List Value) (index : Nat) {allocated : Memory.State}
    (preserved : memory.PreservesExistingBlocks allocated)
    (words : ∀ x ∈ xs, Word memory x)
    (writable : ∀ j < xs.length, allocated.validAccess .int64 memory.nextBlock
      ((arrayDataOffset + 8 * (index + j) : Nat) : Int) .writable = true) :
    ∃ copied, ArrayCopySlots memory.nextBlock true index xs allocated copied ∧
      memory.PreservesExistingBlocks copied ∧
      copied.nextBlock = allocated.nextBlock ∧
      copied.load .int32 memory.nextBlock 0 = allocated.load .int32 memory.nextBlock 0 ∧
      ∀ c i p, copied.validAccess c memory.nextBlock i p =
        allocated.validAccess c memory.nextBlock i p := by
  induction xs generalizing index allocated with
  | nil => exact ⟨allocated, .nil _ _, preserved, rfl, rfl, fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨stored, store⟩ := Memory.State.store_exists_of_validAccess allocated .int64
      memory.nextBlock ((arrayDataOffset + 8 * index : Nat) : Int) x
      (by simpa using writable 0 (by simp))
    have kept := stay preserved store
    obtain ⟨copied, rest, frame, frontier, count, access⟩ := ih (index + 1) kept
      (fun y hy => words y (List.mem_cons_of_mem _ hy)) fun j hj => by
        rw [Memory.State.validAccess_store store, show index + 1 + j = index + (j + 1) by omega]
        exact writable _ (by simp; omega)
    refine ⟨copied, .cons store ((words _ List.mem_cons_self).increment kept) rest, frame,
      frontier.trans (Memory.State.nextBlock_store store), ?_, fun c i p => ?_⟩
    · rw [count, Memory.State.load_store_other_same_block store
        (Or.inr (by simp [Memory.chunkSize, arrayDataOffset]; omega))]
    · rw [access, Memory.State.validAccess_store store]

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
