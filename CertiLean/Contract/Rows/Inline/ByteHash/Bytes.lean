/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.ByteHash.Objects
public import CertiLean.Contract.Rows.Inline.ByteHash.Objects
public import CertiLean.Contract.Rows.Inline.ScalarArrays
public import CertiLean.Contract.Rows.Inline.Step
import all Init.Data.ByteArray.Basic

/-!
# Hashing the live bytes of a represented array

The shared byte-array tie gives the size and each live byte. A zero-length
array has no such byte. In this case we also require its data pointer
to be valid or one past a valid byte, as guaranteed by the storage of
the array header. No payload read is made in that case.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open CertiLean.Source.Model (ScalarKind)

/-- Pointer validity for the loop test on an empty array. -/
def emptyEnd (o : CertiLean.Runtime.HeapObject) (m : Memory.State) (block : Block) : Prop :=
  ∀ n c, o.payload = .scalarArray 1 n c [] → m.weakValidPointer block 24 = true

/-- The ordinary size-zero, capacity-zero layout suffices. Readability
of the capacity word makes offset 24 at least a one-past pointer. -/
theorem emptyEnd.of_capacity {m : Memory.State} {block : Block}
    {o : CertiLean.Runtime.HeapObject} {value : Value}
    (load : m.load .int64 block 16 = some value) : emptyEnd o m block := by
  have access : m.validAccess .int64 block 16 .readable = true := by
    unfold Memory.State.load at load
    split at load <;> simp_all
  simp only [Memory.State.validAccess, Bool.and_eq_true] at access
  have last : m.rangePermission .current block 23 24 .readable = true :=
    m.rangePermission_of_subrange _ _ _ _ 23 24 _ access.1
      (by decide) (by decide) (by decide) (by decide)
  have one : m.validAccess .int8Unsigned block 23 .readable = true := by
    rw [Memory.State.validAccess, Bool.and_eq_true]
    exact ⟨last, by decide⟩
  intro n c eq
  unfold Memory.State.weakValidPointer
  rw [Bool.or_eq_true]
  exact .inr (validPointer_of_load (chunk := .int8Unsigned)
    (show m.load .int8Unsigned block 23 = some _ by
      unfold Memory.State.load
      rw [ite_eq_left one]) (by decide))

theorem emptyEnd.stable : ObjectsTie.Stable emptyEnd := by
  intro o m later b held same n c eq
  have h := held n c eq
  simp only [Memory.State.weakValidPointer, Memory.State.validPointer,
    Memory.State.hasPermission, Memory.State.permissionAt, same.currentPermission] at h
  exact h

def arrays : Tie := fun _ _ w s m =>
  PayloadTie (ScalarArrayCall.Held .byte) w s m ∧ ObjectsTie emptyEnd w s m

theorem arrays_keep : KeepsPreserveTarget (fun w s m =>
    PayloadTie (ScalarArrayCall.Held .byte) w s m ∧ ObjectsTie emptyEnd w s m) :=
  fun relation extension preserved held =>
    ⟨PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees .byte)
      relation extension preserved held.1,
      ObjectsTie.preserveTarget emptyEnd.stable relation held.2 preserved extension⟩

theorem sample_arrays : PayloadTie (ScalarArrayCall.Held .byte)
    Sample.allocation Sample.state Sample.memory ∧
    ObjectsTie emptyEnd Sample.allocation Sample.state Sample.memory :=
  ⟨Sample.held .byte,
    Sample.all (P := fun a o => emptyEnd o Sample.memory (Sample.allocation.embedding a))
      nofun nofun nofun nofun nofun⟩

/-- Basic byte-array representation and the empty case together supply
the region of the hashing helper. -/
theorem array_region {m : Memory.State} {block : Block} {xs : List UInt8}
    (held : ScalarKind.byte.rep.holds m xs (.pointer block Offset.zero))
    (empty : xs = [] → m.weakValidPointer block 24 = true) :
    Region m block 24 xs ∧ m.load .int64 block 8 = some (.long (UInt64.ofNat xs.length)) := by
  obtain ⟨_, same, fits, size, bytes⟩ := held
  cases same
  refine ⟨⟨by decide, fits, ?_, bytes⟩, size⟩
  cases xs with
  | nil => exact empty rfl
  | cons x xs =>
    have valid : m.validPointer block 24 = true :=
      validPointer_of_load (bytes 0 x rfl) (by decide)
    unfold Memory.State.weakValidPointer
    rw [Bool.or_eq_true]
    exact .inl valid

/-- The source step assigned to the opaque external. Only live bytes
participate in the hash. -/
def byteStep : Step := fun args s t result =>
  ∃ xs : _root_.ByteArray, ∃ v, args = [v] ∧ Represents.Is s xs v ∧ t = s ∧
    result = .scalar (.uint64 (hashBytes xs.data.toList 11))

/-- Every represented byte array, including one with zero capacity. -/
@[inline_row _root_.ByteArray.hash]
theorem byte_refines :
    Refines (.given ``_root_.ByteArray.hash byteStep) arrays Buffer.bytes.code := by
  have sound : Buffer.bytes.code.Sound :=
    ⟨by decide +kernel, by decide +kernel, by simp [Buffer.code]⟩
  refine refines_of_reads arrays_keep (fun ⟨_, _, _, _, same, _⟩ => same) ?_
    sound.foreign (Sample.covers sound.names sound.placed sample_arrays
      ⟨[.heap 1], _, _, ⟨⟨#[0]⟩, _, rfl, ⟨1, _, rfl, rfl, 1, [0], rfl, rfl⟩, rfl, rfl⟩,
        by passes⟩)
  rintro p rt ids ghost within _ _ _ s t result
    ⟨xs, v, rfl, ⟨a, o, rfl, found, c, bytes, payload, same⟩, rfl, rfl⟩
    reserved w mem vs relation tied related
  cases related with | cons head tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  change bytes.map id = xs.data.toList at same
  rw [List.map_id] at same
  subst bytes
  obtain ⟨region, load⟩ := array_region (xs := xs.data.toList)
    (tied.1 a o found xs.size c _ payload) (fun eq => tied.2 a o found xs.size c (eq ▸ payload))
  exact ⟨_, Buffer.bytes.reads within (relation.heapBlockValid found) load region, .uint64 _, trivial⟩

end CertiLean.Tactic.Header.Inline.ByteHash
