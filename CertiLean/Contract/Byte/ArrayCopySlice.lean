/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayWrite
public import CertiLean.Contract.Closing.GroundStringTie
public import CertiLean.Source.Claim.ByteWrite

/-!
# The contract of `lean_byte_array_copy_slice`

The in-place path of the Lean 4.37 runtime returns the destination unchanged when the source
offset is past the end. Otherwise it clamps both ranges, stores the new size and copies the
selected bytes. The caller supplies distinct buffers, small offsets and length, and an exclusive
destination with enough writable capacity. Under those conditions either capacity policy gives
the same result.

`ByteSlice.model` constructs a call for every such pair of buffers.
`ByteSlice.InPlace.result_rep` proves that the stored prefix, copied range and preserved suffix
equal Lean's `ByteArray.copySlice`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset byteArrayRep)
open ByteWrite
open CertiLean.Source.Model.ByteWriteOp.Edit (sliceBytes slice_length slice_bytes)

namespace ByteSlice

/-- The source, source offset, destination, destination offset, length and capacity policy. -/
def args (src : Block) (i : Nat) (dst : Block) (j n : Nat) (precise : Bool) : List Value :=
  [.pointer src Offset.zero, .long (taggedWord i), .pointer dst Offset.zero,
    .long (taggedWord j), .long (taggedWord n), .int precise.toUInt8.toUInt32]

/-- The size update followed by the byte copy. A source offset past the end skips both. -/
def write (m : Memory.State) (dst : Block) (xs ys : List UInt8) (i j n : Nat) :
    Option Memory.State := do
  if i > xs.length then return m
  let copied := (xs.drop i).take n
  let off := min j ys.length
  let size := max ys.length (off + copied.length)
  let sized ← m.store .int64 dst 8 (.long (UInt64.ofNat size))
  sized.storeBytes dst (Int.ofNat (arrayDataOffset + off)) (Memory.injectBytes copied)

/-- The in-place branch borrows the source and returns the original destination block. -/
def InPlace (vs : List Value) (m : Memory.State) (v : Value) (out : Memory.State) : Prop :=
  ∃ src i dst j n precise xs ys cap, vs = args src i dst j n precise ∧
    byteArrayRep.holds m xs (.pointer src Offset.zero) ∧
    byteArrayRep.holds m ys (.pointer dst Offset.zero) ∧ src ≠ dst ∧
    i < Source.Model.bound ∧ j < Source.Model.bound ∧ n < Source.Model.bound ∧
    Writable m dst cap ∧ (sliceBytes xs ys i j n precise).length ≤ cap ∧
    write m dst xs ys i j n = some out ∧ v = .pointer dst Offset.zero

/-- Reading a byte from the copied range retrieves the byte at the same offset in the input. -/
theorem copiedByte {m out : Memory.State} {block : Block} {start : Int}
    {xs : List UInt8} {i : Nat} {byte : UInt8}
    (stored : m.storeBytes block start (Memory.injectBytes xs) = some out)
    (atIndex : xs[i]? = some byte) :
    out.load .int8Unsigned block (start + i) = some (.int byte.toUInt32) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  have bytes := Memory.State.loadBytes_storeBytes_same stored
  simp only [Memory.injectBytes, List.length_map] at bytes
  have read := Memory.State.loadBytes_of_loadBytes_sub (skip := i) (count := 1) bytes (by omega)
  rw [← List.map_drop, List.drop_eq_getElem_cons hi] at read
  have word := Memory.State.load_of_loadBytes (chunk := .int8Unsigned) read
    (by simp [Memory.aligned, Memory.chunkAlignment])
  rw [word]
  simp only [List.map_cons, List.take_succ_cons, List.take_zero, Memory.decode_byte]

/-- The bytes beyond the end of a copy stay readable with their old values. -/
private theorem afterCopy {m out : Memory.State} {block : Block} {start pos : Int}
    {cells : List Memory.MemValue}
    (stored : m.storeBytes block start cells = some out) (after : start + cells.length ≤ pos) :
    out.load .int8Unsigned block pos = m.load .int8Unsigned block pos := by
  have access := Memory.State.validAccess_storeBytes stored .int8Unsigned block pos .readable
  rw [Memory.State.load, access, Memory.State.load, Memory.State.eq_of_storeBytes stored]
  simp only [Memory.updateBlock_same, Memory.getCells_setCells_of_write_before _ _ _ _ _ after]

/-- A size store and a byte copy overwrite exactly the requested range, including when the
copy extends the initialized prefix. -/
theorem stores {m sized out : Memory.State} {dst : Block} {ys copied : List UInt8} {off : Nat}
    (holds : byteArrayRep.holds m ys (.pointer dst Offset.zero))
    (within : off ≤ ys.length)
    (fits : arrayDataOffset + max ys.length (off + copied.length) < UInt64.size)
    (size : m.store .int64 dst 8 (.long (UInt64.ofNat (max ys.length (off + copied.length)))) =
      some sized)
    (copy : sized.storeBytes dst (Int.ofNat (arrayDataOffset + off)) (Memory.injectBytes copied) =
      some out) :
    byteArrayRep.holds out (ys.take off ++ copied ++ ys.drop (off + copied.length))
      (.pointer dst Offset.zero) := by
  obtain ⟨block, same, _, _, data⟩ := holds
  obtain rfl : dst = block := by simpa using same
  have prefixLen := List.length_take_of_le within
  have len : (ys.take off ++ copied ++ ys.drop (off + copied.length)).length =
      max ys.length (off + copied.length) := by
    simp only [List.length_append, prefixLen, List.length_drop]
    omega
  refine ⟨_, rfl, len ▸ fits, ?_, fun i byte h => ?_⟩
  · rw [len, Memory.State.load_storeBytes_of_le copy
        (by simp [Memory.chunkSize, arrayDataOffset]; omega),
      Memory.State.load_store_same size,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long (UInt64.ofNat _)) rfl trivial]
  · change out.load .int8Unsigned dst (Int.ofNat (arrayDataOffset + i)) = some (.int byte.toUInt32)
    have sizedByte : sized.load .int8Unsigned dst (Int.ofNat (arrayDataOffset + i)) =
        m.load .int8Unsigned dst (Int.ofNat (arrayDataOffset + i)) :=
      Memory.State.load_store_other_same_block size
        (Or.inl (by simp [Memory.chunkSize, arrayDataOffset]; omega))
    by_cases before : i < off
    · rw [List.getElem?_append_left (by rw [List.length_append, prefixLen]; omega),
        List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left before] at h
      rw [Memory.State.load_storeBytes_of_le copy (by simp [Memory.chunkSize]; omega), sizedByte]
      exact data i byte h
    · by_cases inside : i < off + copied.length
      · rw [List.getElem?_append_left (by rwa [List.length_append, prefixLen]),
          List.getElem?_append_right (by omega), prefixLen] at h
        rw [show Int.ofNat (arrayDataOffset + i) =
          Int.ofNat (arrayDataOffset + off) + ↑(i - off) by simp only [Int.ofNat_eq_natCast]; omega]
        exact copiedByte copy h
      · rw [List.getElem?_append_right (by rw [List.length_append, prefixLen]; omega),
          List.length_append, prefixLen, List.getElem?_drop,
          show off + copied.length + (i - (off + copied.length)) = i by omega] at h
        rw [afterCopy copy (by simp [Memory.injectBytes]; omega), sizedByte]
        exact data i byte h

variable {m out : Memory.State} {src dst : Block} {i j n cap : Nat}
  {xs ys : List UInt8} {precise : Bool}

/-- Every completed write leaves Lean's bytes in memory and preserves the frame. -/
theorem written (held : byteArrayRep.holds m ys (.pointer dst Offset.zero))
    (fits : arrayDataOffset + (sliceBytes xs ys i j n precise).length < UInt64.size)
    (done : write m dst xs ys i j n = some out) :
    byteArrayRep.holds out (sliceBytes xs ys i j n precise) (.pointer dst Offset.zero) ∧
      Frame m out dst := by
  rw [slice_length] at fits
  rw [slice_bytes]
  unfold write at done
  split at done
  · next past =>
    cases done
    rw [ite_eq_left past]
    exact ⟨held, Frame.refl _ _⟩
  · next inside =>
    rw [ite_eq_right inside]
    obtain ⟨_, size, copy⟩ := Option.bind_eq_some_iff.mp done
    exact ⟨stores held (Nat.min_le_right _ _) fits size copy,
      (Frame.store size (by decide) (Or.inr (by decide))).trans (Frame.copy copy)⟩

/-- Every admitted call returns its destination with the contents of the Lean definition
and leaves all other blocks intact. -/
theorem InPlace.result_rep {v : Value}
    (call : InPlace (args src i dst j n precise) m v out)
    (sx : byteArrayRep.holds m xs (.pointer src Offset.zero))
    (sy : byteArrayRep.holds m ys (.pointer dst Offset.zero))
    (si : i < Source.Model.bound) (sj : j < Source.Model.bound) (sn : n < Source.Model.bound) :
    v = .pointer dst Offset.zero ∧
      byteArrayRep.holds out (sliceBytes xs ys i j n precise) v ∧ Frame m out dst := by
  obtain ⟨_, _, _, _, _, policy, xs', ys', _, same, sx', sy', _, si', sj', sn', ready, room,
    writes, rfl⟩ := call
  simp only [args, List.cons.injEq, Value.pointer.injEq, Value.long.injEq, and_true] at same
  obtain ⟨rfl, ei, rfl, ej, en, _⟩ := same
  obtain rfl := Source.Claim.taggedWord_injective si si' ei
  obtain rfl := Source.Claim.taggedWord_injective sj sj' ej
  obtain rfl := Source.Claim.taggedWord_injective sn sn' en
  obtain rfl := byteArrayRep.functional m xs xs' _ sx sx'
  obtain rfl := byteArrayRep.functional m ys ys' _ sy sy'
  exact ⟨rfl, written sy (precise := policy)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left room _) ready.fits) writes⟩

/-- Read the lengths and bytes from the input memory, unbox the indices, and perform the stores. -/
def run (m : Memory.State) : List Value → Option (Value × Memory.State)
  | [.pointer src _, .long i, .pointer dst b, .long j, .long n, .int _] => do
    guard (src ≠ dst)
    let .long s ← m.load .int64 src 8 | none
    let .long d ← m.load .int64 dst 8 | none
    let xs := (List.range s.toNat).map (loadedByte m src)
    let ys := (List.range d.toNat).map (loadedByte m dst)
    let out ← write m dst xs ys (i.toNat / 2) (j.toNat / 2) (n.toNat / 2)
    return (.pointer dst b, out)
  | _ => none

/-- On distinct buffers and a writable destination with room, the model always returns
the destination, and the contract admits the resulting state. -/
theorem model (sx : byteArrayRep.holds m xs (.pointer src Offset.zero))
    (sy : byteArrayRep.holds m ys (.pointer dst Offset.zero))
    (apart : src ≠ dst) (si : i < Source.Model.bound) (sj : j < Source.Model.bound)
    (sn : n < Source.Model.bound) (ready : Writable m dst cap)
    (room : (sliceBytes xs ys i j n precise).length ≤ cap) :
    ∃ out, run m (args src i dst j n precise) = some (.pointer dst Offset.zero, out) ∧
      InPlace (args src i dst j n precise) m (.pointer dst Offset.zero) out := by
  have possible : ∃ out, write m dst xs ys i j n = some out := by
    unfold write
    split
    · exact ⟨_, rfl⟩
    · rw [slice_length] at room
      let copied := (xs.drop i).take n
      let off := min j ys.length
      obtain ⟨sized, size⟩ := Memory.State.store_exists_of_validAccess m .int64 dst 8
        (.long (UInt64.ofNat (max ys.length (off + copied.length)))) ready.size
      obtain ⟨out, copy⟩ := Memory.State.storeBytes_exists_of_rangePermission sized dst
        (Int.ofNat (arrayDataOffset + off)) (Memory.injectBytes copied) (by
          rw [Memory.State.rangePermission_store size]
          simp only [Memory.injectBytes, List.length_map]
          exact ready.range (Nat.le_trans (Nat.le_max_right ..) room))
      exact ⟨out, Option.bind_eq_some_iff.mpr ⟨sized, size, copy⟩⟩
  obtain ⟨out, writes⟩ := possible
  refine ⟨out, ?_, ⟨src, i, dst, j, n, precise, xs, ys, cap, rfl, sx, sy, apart,
    si, sj, sn, ready, room, writes, rfl⟩⟩
  obtain ⟨_, srcEq, _, sxSize, sxData⟩ := byteArrayRep_loaded sx
  obtain ⟨_, dstEq, _, sySize, syData⟩ := byteArrayRep_loaded sy
  cases srcEq
  cases dstEq
  have tagged {k : Nat} (small : k < Source.Model.bound) : (taggedWord k).toNat / 2 = k := by
    rw [MpzGhost.taggedWord_toNat small]
    omega
  simp [args, run, guard, apart, sxSize, sySize, sxData, syData,
    tagged si, tagged sj, tagged sn, writes]

end ByteSlice

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
