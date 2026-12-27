/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.RunsBeside
public import CertiLean.Runtime.Literal
public import CertiLean.Simulation.Claim.Fresh

/-! # Reserving room for a string write

Sizes include the terminating NUL. A capacity describes the data area alone.
The old block is still live during the copy, even when the caller owns it exclusively.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/-- Lean 4.37.0, object.cpp:2102,2223,2234,2569 and lean.h:1488.
For append the parameter counts bytes of the suffix without its terminator.
The push fast path tests for four bytes but the slow path reserves five. -/
inductive StringCopyRule where
  | append (bytes : Nat)
  | push
  | asciiSet
  deriving DecidableEq

namespace StringCopyRule

/-- The capacity needed to skip the copy at count one. -/
def minimum (op : StringCopyRule) (size : Nat) : Nat :=
  match op with
  | .append bytes => size + bytes
  | .push => size + 4
  | .asciiSet => size

/-- Capacity of the new block. The ASCII case only copies nonexclusive strings. -/
def capacity (op : StringCopyRule) (exclusive : Bool) (size old : Nat) : Nat :=
  match op with
  | .append bytes => if exclusive then old + (size + bytes) else 2 * (size + bytes)
  | .push => if exclusive then old + size + 5 else 2 * (size + 5)
  | .asciiSet => old

theorem room (op : StringCopyRule) (exclusive : Bool) {size old : Nat} (fits : size ≤ old) :
    op.minimum size ≤ op.capacity exclusive size old := by
  cases op <;> cases exclusive <;> simp [minimum, capacity] <;> omega

theorem size_le (op : StringCopyRule) (size : Nat) : size ≤ op.minimum size := by
  cases op <;> simp [minimum]

end StringCopyRule

/-- The allocation and memcpy of Lean 4.37.0 object.cpp:2206-2215 and 2102-2112,
with the fields of lean.h:1432-1439. The cells include the NUL. -/
def StringStorage (memory later : Memory.State) (capacity length : Nat)
    (cells : List Memory.MemValue) : Prop :=
  let b := memory.nextBlock
  ∃ a c h s k l,
    memory.malloc (32 + (capacity : Int)) = some a ∧
    a.store .int32 b 0 (.int Word32.one) = some c ∧
    c.store .int32 b 4 (.int stringHeaderWord) = some h ∧
    h.store .int64 b 8 (.long (UInt64.ofNat cells.length)) = some s ∧
    s.store .int64 b 16 (.long (UInt64.ofNat capacity)) = some k ∧
    k.store .int64 b 24 (.long (UInt64.ofNat length)) = some l ∧
    l.storeBytes b 32 cells = some later

/-- Allocation and copying succeed for every list that fits in the data area. -/
theorem StringStorage.exists (memory : Memory.State) (length : Nat)
    {capacity : Nat} {cells : List Memory.MemValue} (room : cells.length ≤ capacity)
    (_fits : 32 + capacity < UInt64.size) :
    ∃ later, StringStorage memory later capacity length cells ∧
      ObjectAllocationMemory memory later := by
  obtain ⟨a, ma⟩ := memory.malloc_exists (32 + (capacity : Int)) (by omega)
  obtain ⟨c, rc⟩ := a.store_exists_of_validAccess .int32 memory.nextBlock 0 (.int Word32.one)
    (by rw [Memory.State.validAccess_malloc ma]
        apply Memory.State.allocate_validAccess <;> first | decide | simp [Memory.chunkSize] <;> omega)
  obtain ⟨h, hd⟩ := c.store_exists_of_validAccess .int32 memory.nextBlock 4 (.int stringHeaderWord)
    (by rw [Memory.State.validAccess_store rc, Memory.State.validAccess_malloc ma]
        apply Memory.State.allocate_validAccess <;> first | decide | simp [Memory.chunkSize] <;> omega)
  obtain ⟨s, sz⟩ := h.store_exists_of_validAccess .int64 memory.nextBlock 8
    (.long (UInt64.ofNat cells.length)) (by
      rw [Memory.State.validAccess_store hd, Memory.State.validAccess_store rc,
        Memory.State.validAccess_malloc ma]
      apply Memory.State.allocate_validAccess <;> first | decide | simp [Memory.chunkSize] <;> omega)
  obtain ⟨k, cap⟩ := s.store_exists_of_validAccess .int64 memory.nextBlock 16
    (.long (UInt64.ofNat capacity)) (by
      rw [Memory.State.validAccess_store sz, Memory.State.validAccess_store hd,
        Memory.State.validAccess_store rc, Memory.State.validAccess_malloc ma]
      apply Memory.State.allocate_validAccess <;> first | decide | simp [Memory.chunkSize] <;> omega)
  obtain ⟨l, len⟩ := k.store_exists_of_validAccess .int64 memory.nextBlock 24
    (.long (UInt64.ofNat length)) (by
      rw [Memory.State.validAccess_store cap, Memory.State.validAccess_store sz,
        Memory.State.validAccess_store hd, Memory.State.validAccess_store rc,
        Memory.State.validAccess_malloc ma]
      apply Memory.State.allocate_validAccess <;> first | decide | simp [Memory.chunkSize] <;> omega)
  have mallocStore := ma
  unfold Memory.State.malloc at mallocStore
  obtain ⟨later, stored⟩ := l.storeBytes_exists_of_rangePermission memory.nextBlock 32 cells (by
    rw [Memory.State.rangePermission_store len, Memory.State.rangePermission_store cap,
      Memory.State.rangePermission_store sz, Memory.State.rangePermission_store hd,
      Memory.State.rangePermission_store rc, Memory.State.rangePermission_store mallocStore]
    apply Memory.State.rangePermission_of_subrange _ .current _ (-8) (32 + (capacity : Int))
      _ _ .writable (memory.allocate_rangePermission (-8) _ .writable) <;> try simp only [Int.ofNat_eq_natCast]
    all_goals omega)
  have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have kept := (((((Memory.State.malloc_preservesExistingBlocks ma).store fresh rc).store
    fresh hd).store fresh sz).store fresh cap).store fresh len
  have next : later.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
    rw [Memory.State.nextBlock_storeBytes stored, Memory.State.nextBlock_store len,
      Memory.State.nextBlock_store cap, Memory.State.nextBlock_store sz,
      Memory.State.nextBlock_store hd, Memory.State.nextBlock_store rc, Memory.State.nextBlock_malloc ma]
  refine ⟨later, ⟨a, c, h, s, k, l, ma, rc, hd, sz, cap, len, stored⟩,
    kept.storeBytes fresh stored, ?_, next⟩
  simp [Memory.State.validBlock, next, FrontendHelpers.positiveSucc_toNat]

open CertiLean.Runtime (stringRuntimeBytes)

/-- What remains to do to the old block after copying the bytes. Lean 4.37.0
object.cpp:2102-2112 frees an exclusive block, and 2206-2215 calls lean_dec_ref.
The latter also frees the last thread-shared reference (word -1, object.cpp:472-488).
Both frees use the string byte size, 32 plus capacity (object.cpp:404-405,2111). -/
def GiveUpString (exclusive : Bool) (block : Block) (memory later : Memory.State) : Prop :=
  let free := RefCountRuntimeLayer.SizedBlock .string memory block ∧ memory.mallocFree block = some later
  if exclusive then free
  else KeptDrop memory block later ∨
    (DecRef.CountAt memory block Offset.zero (-1) ∧ free)

/-- Lean 4.37.0 object.cpp:2102-2112 and 2206-2221. The old object supplies both
the bytes and the length. The allocation precedes the free or nonfinal decrement.
An exclusive copy here models growth, which directly deallocates the old string. -/
def StringCopies (exclusive : Bool) (block : Block) (capacity : Nat) (text : String)
    (memory later : Memory.State) : Prop :=
  memory.validBlock block ∧ stringObjectRep.holds memory text (.pointer block Offset.zero) ∧
  (DecRef.CountAt memory block Offset.zero 1 ↔ exclusive = true) ∧
  text.utf8ByteSize + 1 ≤ capacity ∧ 32 + capacity < UInt64.size ∧
  ∃ allocated, StringStorage memory allocated capacity text.length
    (Memory.injectBytes (stringRuntimeBytes text)) ∧ GiveUpString exclusive block allocated later

/-- The new block is unchanged by giving up the reference to the old block. -/
theorem StringCopies.exists_beside {memory middle : Memory.State} {block : Block}
    {exclusive : Bool} {capacity : Nat} {text : String}
    (valid : memory.validBlock block)
    (holds : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (one : DecRef.CountAt memory block Offset.zero 1 ↔ exclusive = true)
    (room : text.utf8ByteSize + 1 ≤ capacity) (fits : 32 + capacity < UInt64.size)
    (release : RunsBeside (GiveUpString exclusive block) memory middle) :
    ∃ later, StringCopies exclusive block capacity text memory later ∧
      ObjectAllocationMemory middle later ∧ middle.nextBlock = memory.nextBlock ∧
      ∃ allocated, StringStorage memory allocated capacity text.length
        (Memory.injectBytes (stringRuntimeBytes text)) ∧ allocated.AgreesAt later memory.nextBlock := by
  obtain ⟨allocated, made, step⟩ := StringStorage.exists memory text.length
    (cells := Memory.injectBytes (stringRuntimeBytes text)) (by simpa [Memory.injectBytes] using room) fits
  obtain ⟨later, ran, kept, next, same⟩ := release.beside allocated step.preservesExistingBlocks
  refine ⟨later, ⟨valid, holds, one, room, fits, allocated, made, ran⟩,
    ⟨kept, ?_, ?_⟩, release.frontier, allocated, made, same _ (by simp [Memory.State.validBlock])⟩
  · simp [Memory.State.validBlock, next, step.nextBlock, release.frontier,
      FrontendHelpers.positiveSucc_toNat]
  · rw [next, step.nextBlock, release.frontier]

/-- Copy before an in-place write. The caller supplies the rule determined by its arguments.
Lean 4.37.0 object.cpp:2223-2252,2569-2584 and lean.h:1488. -/
def StringAfterCopy (rule : StringCopyRule)
    (write : List Value → Memory.State → Value → Memory.State → Prop)
    (args : List Value) (memory : Memory.State) (result : Value) (later : Memory.State) : Prop :=
  ∃ block rest, ∃ (text : String) (old : UInt64), ∃ exclusive copy,
    args = .pointer block Offset.zero :: rest ∧
    memory.load .int64 block 16 = some (.long old) ∧
    (exclusive = true → old.toNat < rule.minimum (text.utf8ByteSize + 1)) ∧
    StringCopies exclusive block (rule.capacity exclusive (text.utf8ByteSize + 1) old.toNat)
      text memory copy ∧
    write (.pointer memory.nextBlock Offset.zero :: rest) copy result later

/-- Reading the new block recovers the count, capacity and original string. -/
theorem StringStorage.read {memory later : Memory.State} {capacity : Nat} {text : String}
    (made : StringStorage memory later capacity text.length
      (Memory.injectBytes (stringRuntimeBytes text)))
    (room : text.utf8ByteSize + 1 ≤ capacity) (fits : 32 + capacity < UInt64.size) :
    later.load .int32 memory.nextBlock 0 = some (.int Word32.one) ∧
    later.load .int64 memory.nextBlock 16 = some (.long (UInt64.ofNat capacity)) ∧
    CertiLean.Source.Claim.stringRep.holds later text (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨_, _, _, _, _, _, _, rc, hd, sz, cap, len, store⟩ := made
  have read32 (w : UInt32) :
      Memory.decode .int32 (Memory.encode .int32 (.int w)) = .int w :=
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
      (chunk := .int32) (value := .int w) (by rfl) rfl
  have read64 (w : UInt64) :
      Memory.decode .int64 (Memory.encode .int64 (.long w)) = .long w :=
    Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
      (chunk := .int64) (value := .long w) (by rfl) trivial
  have capacityRead : later.load .int64 memory.nextBlock 16 =
      some (.long (UInt64.ofNat capacity)) := by
    rw [Memory.State.load_storeBytes_of_le store (by decide),
      Memory.State.load_store_other_same_block len (by decide), Memory.State.load_store_same cap,
      read64]
  have data := Memory.State.loadBytes_storeBytes_same store
  have size : (Memory.injectBytes (stringRuntimeBytes text)).length = text.utf8ByteSize + 1 := by
    simp [Memory.injectBytes]
  rw [size] at data sz
  have bytes : (Memory.injectBytes text.toUTF8.data.toList).length = text.utf8ByteSize := by
    simp [Memory.injectBytes, String.toUTF8, ← String.size_toByteArray]
  have split : Memory.injectBytes (stringRuntimeBytes text) =
      Memory.injectBytes text.toUTF8.data.toList ++ [.byte 0] := by
    simp [Memory.injectBytes, stringRuntimeBytes, String.toUTF8]
  rw [split] at data
  refine ⟨?_, capacityRead, _, rfl, by unfold stringDataOffset; omega, ?_, ?_,
    ⟨_, capacityRead, by rw [UInt64.toNat_ofNat_of_lt' (by omega)]; exact room⟩, ?_, ?_, ?_⟩
  · rw [Memory.State.load_storeBytes_of_le store (by decide),
      Memory.State.load_store_other_same_block len (by decide),
      Memory.State.load_store_other_same_block cap (by decide),
      Memory.State.load_store_other_same_block sz (by decide),
      Memory.State.load_store_other_same_block hd (by decide), Memory.State.load_store_same rc, read32]
  · rw [Memory.State.load_storeBytes_of_le store (by decide),
      Memory.State.load_store_other_same_block len (by decide),
      Memory.State.load_store_other_same_block cap (by decide),
      Memory.State.load_store_other_same_block sz (by decide), Memory.State.load_store_same hd, read32]
  · rw [Memory.State.load_storeBytes_of_le store (by decide),
      Memory.State.load_store_other_same_block len (by decide),
      Memory.State.load_store_other_same_block cap (by decide), Memory.State.load_store_same sz, read64]
  · rw [Memory.State.load_storeBytes_of_le store (by decide), Memory.State.load_store_same len, read64]
  · change later.loadBytes memory.nextBlock 32 _ = _
    rw [Memory.State.loadBytes_of_loadBytes_add data, List.take_left' bytes]
  · have last := Memory.State.loadBytes_of_loadBytes_sub (skip := text.utf8ByteSize)
      (count := 1) data (by omega)
    rw [List.drop_left' bytes] at last
    simp only [Memory.State.loadBytes] at last
    split at last
    · rename_i readable
      simp only [Option.some.injEq] at last
      rw [show ((stringDataOffset + text.utf8ByteSize : Nat) : Int) = 32 + (text.utf8ByteSize : Int) by unfold stringDataOffset; omega]
      simp only [Memory.State.load, Memory.State.validAccess, Memory.chunkSize, Int.ofNat_eq_natCast,
        Memory.aligned, Memory.chunkAlignment, Int.emod_one,
        decide_true, Bool.and_true, readable, ↓reduceIte]
      change Memory.getCells _ _ 1 = [Memory.MemValue.byte 0] at last
      rw [last]
      rfl
    · cases last

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
