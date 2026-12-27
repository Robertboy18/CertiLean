/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Held
public import CertiLean.Contract.Array.Written
public import CertiLean.Contract.Share
public import CertiLean.Contract.ThunkGet
public import CertiLean.Source.Claim.RefCall

/-!
# Cells on LP64

The contracts of the C functions that allocate a thunk, a reference or a finished task, and of
`lean_st_ref_get`, `lean_st_ref_swap`, `lean_st_ref_take` and `lean_st_ref_put` (Lean 4.37.0
io.cpp:1527-1613).

The last four have two branches. The one for a reference of one thread loads and stores the word `m_value`
(byte 8) of the reference and touches no other word of it. The one for a reference that is persistent or has a
thread-shared count (`ref_maybe_mt`, io.cpp:1525) does the same by an atomic exchange, waits while the word is
null, and first gives a value that it stores thread-shared counts (`mark_mt`). A contract says what the call does
to the memory at the moment when it reads or writes the word: the value is there, or the call still waits.
What other threads do before and after this moment is said by `Entry.beside`.
-/

@[expose] public section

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

/-- **A block that a call reads as a reference**: it has a count word, which chooses the branch (`ref_maybe_mt`,
io.cpp:1525), the tag 253 that the cast `lean_to_ref` asks for (lean.h:780), and the word `m_value`. -/
structure Holds (m : Memory.State) (p : Block) (value : Value) : Prop where
  count : ∃ rc, DecRef.CountAt m p Offset.zero rc
  tag : TagAt m p (CertiLean.Runtime.SpecialTag.encode .ref)
  value : m.load .int64 p 8 = some value

/-- Lean 4.37.0 io.cpp:1527-1550: `lean_st_ref_get` returns the value with one more reference. Both branches do
this. The one for a reference that threads share takes the value out, raises its count and puts it back, and it
waits while there is none. -/
def Get (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p, args = [.pointer p Offset.zero] ∧ Holds m p r ∧ IncrementWord m r out

/-- **What a reference does to a value before it takes it**: one with a positive count, which is a reference of one
thread, takes the value as it is. Every other one is persistent or has a thread-shared count (`ref_maybe_mt`,
io.cpp:1525), and first all objects of one thread that the value reaches get thread-shared counts (`mark_mt`,
io.cpp:1573 and 1594). -/
def Takes (p : Block) (v : Value) (m mid : Memory.State) : Prop :=
  ∃ rc, DecRef.CountAt m p Offset.zero rc ∧
    (0 < rc.toInt ∧ mid = m ∨ rc.toInt ≤ 0 ∧ MarkRun [v] m mid)

/-- **The write of a reference in place**: its word `m_value` was `old`, and the call stores `new` there. Nothing
else changes. -/
def Replace (p : Block) (old new : Value) (m out : Memory.State) : Prop :=
  Holds m p old ∧ m.store .int64 p 8 new = some out

/-- Lean 4.37.0 io.cpp:1590-1606: `lean_st_ref_swap` stores its second argument and returns the old value. With a
null value it panics for a reference of one thread and waits for another one, and the contract has no such
call. -/
def Swap (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p v mid, args = [.pointer p Offset.zero, v] ∧ r ≠ .long 0 ∧ Takes p v m mid ∧ Replace p r v mid out

/-- Lean 4.37.0 io.cpp:1552-1566: `lean_st_ref_take` returns the value and stores null. It asserts that the value
of a reference of one thread is not null, and it waits for that of another one. The contract has only calls with a
value. -/
def Take (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p, args = [.pointer p Offset.zero] ∧ r ≠ .long 0 ∧ Replace p r (.long 0) m out

/-- Lean 4.37.0 io.cpp:1570-1588: `lean_st_ref_put` on a reference whose value is null, as a `take` leaves it. It
stores its second argument and returns `box(0)`. When the value is not null the C code releases it, or asserts that
this does not happen, and the contract has no such call. -/
def Put (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ p v mid, args = [.pointer p Offset.zero, v] ∧ r = .long (taggedWord 0) ∧ Takes p v m mid ∧
    Replace p (.long 0) v mid out

/-- `lean_void_mk(a)` (Lean 4.37, lean.h) performs `lean_dec(a)` and returns
`lean_box(0)`. The ordinary decrement relation also describes heap arguments. -/
def Token (args : List Value) (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ word, args = [word] ∧ DecrementWord m word out ∧ r = .long (taggedWord 0)

/-- Releasing a tagged argument takes the scalar arm, so the token changes no memory. -/
theorem token_tagged (n : Nat) (m : Memory.State) :
    Token [.long (taggedWord n)] m (.long (taggedWord 0)) m :=
  ⟨_, rfl, .tagged m n, rfl⟩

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
    | .token => Token

/-- A cell is allocated at the next block, and the call returns it. -/
theorem Make.result {k : CellKind} {args : List Value} {m out : Memory.State} {r : Value}
    (made : Make k args m r out) : r = .pointer m.nextBlock Offset.zero :=
  have ⟨_, _, _, _, _, _, same, _⟩ := made
  same

abbrev Word := Scalar.CanonicalFor
  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)

/-- The new block has a writable count, writable words after the header and the exact words used by reads and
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
  tailWritten : k ≠ .ref → out.validAccess .int64 m.nextBlock 16 .writable = true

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
    ⟨frame, valid, next⟩, ?_, ?_, ⟨?_, ?_, by cases k <;> trivial⟩, head, ?_, tail, fun ne => ?_⟩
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
  · rw [access', Memory.State.validAccess_store val, Memory.State.validAccess_store tag,
      Memory.State.validAccess_store count]
    exact ready (by decide) (by cases k <;> first | decide | contradiction) (by decide)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.RefCell
