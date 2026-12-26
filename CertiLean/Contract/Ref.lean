/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.RefCall
import CertiLean.Contract.ThunkGet
import CertiLean.Contract.Array.Held

/-!
# Single-threaded cells on LP64

The contracts of the C functions that allocate a thunk, a reference or a finished task, and of
`lean_st_ref_get`, `lean_st_ref_swap`, `lean_st_ref_take` and `lean_st_ref_put` (Lean 4.37.0
io.cpp:1527-1613) in the branch for a single-threaded reference. That branch loads and stores the
word `m_value` (byte 8) of the reference and touches no other word of it.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.RefCell

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Model (CellKind RefOp)

def bytes : CellKind → Int
  | .ref => 16
  | _ => 24

def first : CellKind → Value → Value
  | .delayed, _ => .long 0
  | _, v => v

def second : CellKind → Value → Value
  | .delayed, v => v
  | _, _ => .long 0

/-- The small allocator records the aligned byte size (Lean 4.37.0 lean.h:518–539, 820–828). -/
def header (k : CellKind) := setHeaderTagOther (sizeFieldCarrier (bytes k)) k.tag.encode 0

/-- The allocation and stores for Lean 4.37.0 lean.h:1578–1593 (thunks),
io.cpp:1503–1508 (references) and object.cpp:1201–1207,1220–1222 (finished tasks).
Only thunks and tasks have a second word. The argument is moved. -/
def Make (k : CellKind) (args : List Value) (m : Memory.State) (r : Value)
    (out : Memory.State) : Prop :=
  ∃ v a b c d, args = [v] ∧ r = .pointer m.nextBlock Offset.zero ∧
    m.malloc (bytes k) = some a ∧
    a.store .int32 m.nextBlock 0 (.int Word32.one) = some b ∧
    b.store .int32 m.nextBlock 4 (.int (header k)) = some c ∧
    c.store .int64 m.nextBlock 8 (first k v) = some d ∧
    (if k = .ref then out = d else d.store .int64 m.nextBlock 16 (second k v) = some out)

/-- Lean 4.37.0 io.cpp:1527–1550, the non-atomic branch of lean_st_ref_get.
The lean_to_ref cast requires tag 253 (lean.h:780). A positive count excludes both
persistent and multi-threaded references. -/
def Get (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p rc, args = [.pointer p Offset.zero] ∧ DecRef.CountAt m p Offset.zero rc ∧
    0 < rc.toInt ∧
    Memory.dereference ProjectionHeaderClight.signedIntType m p
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode .ref))) ∧
    m.load .int64 p 8 = some r ∧ IncrementWord m r out

/-- **The write of a reference in place**: the block of the reference has a positive count, so the
reference is neither persistent nor multi-threaded (`ref_maybe_mt`, io.cpp:1525), and the tag 253
that the cast `lean_to_ref` asks for (lean.h:780). Its word `m_value` was `old`, and the call stores
`new` there. Nothing else changes. -/
def Replace (p : Block) (old new : Value) (m out : Memory.State) : Prop :=
  (∃ rc, DecRef.CountAt m p Offset.zero rc ∧ 0 < rc.toInt) ∧
    Memory.dereference ProjectionHeaderClight.signedIntType m p
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode .ref))) ∧
    m.load .int64 p 8 = some old ∧ m.store .int64 p 8 new = some out

/-- Lean 4.37.0 io.cpp:1599-1605, the non-atomic branch of `lean_st_ref_swap`: it stores its second
argument and returns the old value. With a null value it panics, and the contract has no such call. -/
def Swap (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p v, args = [.pointer p Offset.zero, v] ∧ r ≠ .long 0 ∧ Replace p r v m out

/-- Lean 4.37.0 io.cpp:1560-1565, the non-atomic branch of `lean_st_ref_take`: it returns the value
and stores null. It asserts that the value is not null, and the contract has only such calls. -/
def Take (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p, args = [.pointer p Offset.zero] ∧ r ≠ .long 0 ∧ Replace p r (.long 0) m out

/-- Lean 4.37.0 io.cpp:1582-1587, the non-atomic branch of `lean_st_ref_put` on a reference whose
value is null, as a `take` leaves it: it stores its second argument and returns `box(0)`. When the
value is not null the C code first releases it, and the contract has no such call. -/
def Put (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p v, args = [.pointer p Offset.zero, v] ∧ r = .long (taggedWord 0) ∧
    Replace p (.long 0) v m out

/-- `lean_st_ref_swap` and `lean_st_ref_put` take the reference and the new value, every other
function takes one object. All return an object. -/
def entry (op : RefOp) : Entry where
  spec := ⟨op.symbol, match op with
    | .swap | .put => [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context]
    | _ => [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := match op with
    | .make k => Make k
    | .get => Get
    | .swap => Swap
    | .take => Take
    | .put => Put

abbrev Word := Scalar.CanonicalFor
  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)

/-- The new block has a writable count, a writable value and the exact words used by reads and
releases. -/
structure Made (k : CellKind) (v : Value) (m out : Memory.State) : Prop where
  call : Make k [v] m (.pointer m.nextBlock Offset.zero) out
  allocated : ObjectAllocationMemory m out
  count : DecRef.CountAt out m.nextBlock Offset.zero 1
  writable : out.validAccess .int32 m.nextBlock 0 .writable = true
  held : SpecialHeader k.tag out m.nextBlock
  value : out.load .int64 m.nextBlock 8 = some (first k v)
  written : out.validAccess .int64 m.nextBlock 8 .writable = true
  tail : k ≠ .ref → out.load .int64 m.nextBlock 16 = some (second k v)

/-- Every canonical argument has a call in every memory. -/
theorem make_exists (k : CellKind) (m : Memory.State) {v : Value} (hv : Word v) :
    ∃ out, Made k v m out := by
  have low : 16 ≤ bytes k := by cases k <;> decide
  obtain ⟨a, alloc⟩ := m.malloc_exists (bytes k) (by omega)
  have ready {ch : Clight.MemoryChunk} {pos : Int} (lo : -8 ≤ pos)
      (hi : pos + Int.ofNat (Memory.chunkSize ch) ≤ bytes k)
      (aligned : Memory.aligned ch pos = true) :
      a.validAccess ch m.nextBlock pos .writable = true := by
    rw [Memory.State.validAccess_malloc alloc]
    exact m.allocate_validAccess _ _ _ _ _ lo hi aligned
  have access := ready (ch := .int32) (pos := 0) (by decide)
    (by simp [Memory.chunkSize]; omega) (by decide)
  obtain ⟨b, count⟩ := a.store_exists_of_validAccess _ _ _ (.int Word32.one) access
  obtain ⟨c, tag⟩ := b.store_exists_of_validAccess .int32 m.nextBlock 4 (.int (header k)) (by
    rw [Memory.State.validAccess_store count]
    exact ready (by decide) (by simp [Memory.chunkSize]; omega) (by decide))
  obtain ⟨d, val⟩ := c.store_exists_of_validAccess .int64 m.nextBlock 8 (first k v) (by
    rw [Memory.State.validAccess_store tag, Memory.State.validAccess_store count]
    exact ready (by decide) (by simp [Memory.chunkSize]; omega) (by decide))
  have unused : ¬m.validBlock m.nextBlock := by simp [Memory.State.validBlock]
  have kept := (((Memory.State.malloc_preservesExistingBlocks alloc).store unused count).store
    unused tag).store unused val
  have read : d.load .int64 m.nextBlock 8 = some (first k v) := by
    have canonical : Word (first k v) := by cases k <;> first | exact hv | trivial
    rw [Memory.State.load_store_same val, Memory.decode_encode_of_canonical rfl canonical]
  obtain ⟨out, last, frame, next, access', size, rc, packed, head, tail, perm⟩ :
      ∃ out : Memory.State,
        (if k = .ref then out = d else d.store .int64 m.nextBlock 16 (second k v) = some out) ∧
        m.PreservesExistingBlocks out ∧ out.nextBlock = d.nextBlock ∧
        (∀ chunk position, out.validAccess chunk m.nextBlock position .writable =
          d.validAccess chunk m.nextBlock position .writable) ∧
        out.load .int64 m.nextBlock (-8) = d.load .int64 m.nextBlock (-8) ∧
        out.load .int32 m.nextBlock 0 = d.load .int32 m.nextBlock 0 ∧
        out.load .int32 m.nextBlock 4 = d.load .int32 m.nextBlock 4 ∧
        out.load .int64 m.nextBlock 8 = some (first k v) ∧
        (k ≠ .ref → out.load .int64 m.nextBlock 16 = some (second k v)) ∧
        out.rangePermission .current m.nextBlock (-8) (bytes k) .freeable =
          d.rangePermission .current m.nextBlock (-8) (bytes k) .freeable := by
    split
    · exact ⟨d, rfl, kept, rfl, fun _ _ => rfl, rfl, rfl, rfl, read, by grind, rfl⟩
    next ne =>
      obtain ⟨out, store⟩ := d.store_exists_of_validAccess .int64 m.nextBlock 16 (second k v) (by
        rw [Memory.State.validAccess_store val, Memory.State.validAccess_store tag,
          Memory.State.validAccess_store count]
        exact ready (by decide) (by cases k <;> first | decide | contradiction) (by decide))
      refine ⟨out, store, kept.store unused store, Memory.State.nextBlock_store store,
        fun _ _ => Memory.State.validAccess_store store _ _ _ _, ?_, ?_, ?_, ?_, fun _ => ?_,
        Memory.State.rangePermission_store store _ _ _ _ _⟩
      · exact Memory.State.load_store_other_same_block store (.inr (by decide))
      · exact Memory.State.load_store_other_same_block store (.inr (by decide))
      · exact Memory.State.load_store_other_same_block store (.inr (by decide))
      · rw [Memory.State.load_store_other_same_block store (.inr (by decide)), read]
      · have canonical : Word (second k v) := by cases k <;> first | exact hv | trivial
        rw [Memory.State.load_store_same store, Memory.decode_encode_of_canonical rfl canonical]
  rw [Memory.State.nextBlock_store val, Memory.State.nextBlock_store tag,
    Memory.State.nextBlock_store count, Memory.State.nextBlock_malloc alloc] at next
  have valid : out.validBlock m.nextBlock := by
    simp [Memory.State.validBlock, next, FrontendHelpers.positiveSucc_toNat]
  refine ⟨out, ⟨_, _, _, _, _, rfl, rfl, alloc, count, tag, val, last⟩,
    ⟨frame, valid, next⟩, ?_, ?_, ⟨?_, ?_, by cases k <;> trivial⟩, head, ?_, tail⟩
  · change out.load .int32 m.nextBlock 0 = _
    rw [rc, Memory.State.load_store_other_same_block val (.inr (by decide)),
      Memory.State.load_store_other_same_block tag (.inr (by decide))]
    exact DecRef.CountAt.of_store (offset := Offset.zero) (rc := 1) count
  · rw [access', Memory.State.validAccess_store val, Memory.State.validAccess_store tag,
      Memory.State.validAccess_store count, access]
  · rw [Memory.State.load_store_other_same_block val (.inr (by decide)),
      Memory.State.load_store_same tag, Memory.decode_encode_of_canonical
        (type := .int .i32 .unsigned Clight.noAttr) (value := .int (header k)) rfl rfl] at packed
    exact (HeaderTagRelation.ofHeaderWord valid (by cases k <;> decide) packed
      (extractBitfield_setHeaderTagOther _ _ _ (by cases k <;> decide))).tagRead
  · refine ⟨Offset.ofInt (bytes k), ?_, ?_⟩
    · rw [size, Memory.State.load_store_other_same_block val (.inr (by decide)),
        Memory.State.load_store_other_same_block tag (.inr (by decide)),
        Memory.State.load_store_other_same_block count (.inr (by decide))]
      exact Memory.State.load_malloc alloc
    · rw [show Int.ofNat (Offset.ofInt (bytes k)).toNat = bytes k by cases k <;> decide,
        perm, Memory.State.rangePermission_store val, Memory.State.rangePermission_store tag,
        Memory.State.rangePermission_store count, Memory.State.rangePermission_store alloc]
      exact m.allocate_rangePermission _ _ _
  · rw [access', Memory.State.validAccess_store val, Memory.State.validAccess_store tag,
      Memory.State.validAccess_store count]
    exact ready (by decide) (by simp [Memory.chunkSize]; omega) (by decide)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.RefCell
