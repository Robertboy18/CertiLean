/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayPush
public import CertiLean.Contract.ReplayHeap

/-!
# Checked byte-array storage

Read the size and each byte from a scalar array with element width one.
A push can reuse an exclusive buffer with room. Other pushes copy the live
bytes to fresh storage and release one reference to the original before
performing the same checked in-place push.
-/

public section

namespace CertiLean.EndToEnd.Replay.ByteBuffer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC CertiLean.Source.Claim

/-- The unmarked scalar-array header with element width one. -/
private def byteHeader : UInt32 :=
  setHeaderTagOther (sizeFieldCarrier 0) (CertiLean.Runtime.SpecialTag.encode .scalarArray) 1

private def readByteSlots (m : Memory.State) (b : Block) (start : Nat) : (n : Nat) →
    Option { xs : List UInt8 // xs.length = n ∧ ∀ i x, xs[i]? = some x →
      m.load .int8Unsigned b (Int.ofNat (arrayDataOffset + (start+i))) = some (.int x.toUInt32) }
  | 0 => some ⟨[], rfl, by simp⟩
  | n+1 => do
    let ⟨.int w, h⟩ ← (m.load .int8Unsigned b (Int.ofNat (arrayDataOffset + start))).attach | none
    if ok : w = w.toUInt8.toUInt32 then
      let ⟨xs, len, slots⟩ ← readByteSlots m b (start+1) n
      return ⟨w.toUInt8 :: xs, by simp [len], by
        intro i x read
        cases i with
        | zero =>
          simp at read
          rw [← read, ← ok]
          exact h
        | succ j =>
          rw [show start + j.succ = start + 1 + j by omega]
          exact slots j x read⟩
    else none

/-- Read the initialized prefix of a byte array, checking every byte. -/
private def payloadAt (m : Memory.State) (b : Block) :
    Option { xs // byteArrayRep.holds m xs (.pointer b Offset.zero) } := do
  let ⟨.long n, size⟩ ← (m.load .int64 b 8).attach | none
  if fit : arrayDataOffset + n.toNat < UInt64.size then
    let ⟨xs, len, data⟩ ← readByteSlots m b 0 n.toNat
    return ⟨xs, b, rfl, by rwa [len], by simpa only [len, UInt64.ofNat_toNat] using size,
      by simpa only [Nat.zero_add] using data⟩
  else none

/-- Require the ordinary dynamic buffer layout before mutation. -/
def byteArrayAt (m : Memory.State) (b : Block) :
    Option { xs // byteArrayRep.holds m xs (.pointer b Offset.zero) } := do
  let .int hd ← m.load .int32 b 4 | none
  guard (hd == byteHeader)
  payloadAt m b

/-- A read may also use a static literal. Its reference count is zero,
its capacity equals its length, and the low bits of its header hold the
object size. Both layouts must pass the same payload checks. -/
def readOnlyBytesAt (m : Memory.State) (b : Block) :
    Option { xs // byteArrayRep.holds m xs (.pointer b Offset.zero) } := do
  let .int hd ← m.load .int32 b 4 | none
  unless hd == byteHeader do
    let .int count ← m.load .int32 b 0 | none
    let .long n ← m.load .int64 b 8 | none
    let .long capacity ← m.load .int64 b 16 | none
    let literal := setHeaderTagOther (sizeFieldCarrier (Int.ofNat (arrayDataOffset + n.toNat)))
      (CertiLean.Runtime.SpecialTag.encode .scalarArray) 1
    guard (count == 0 && capacity == n && hd == literal)
  payloadAt m b

/-! ## Reserving and filling byte arrays -/

/-- The allocation and header stores of `lean_alloc_sarray(1, size, capacity)`.
The caller checks the allocation size before requesting the fresh block. -/
private def reserveBytes (m : Memory.State) (capacity : Nat) (size : Nat := 0) : Option Memory.State := do
  let b := m.nextBlock
  let allocated ← m.malloc (Int.ofNat (arrayDataOffset + capacity))
  let counted ← allocated.store .int32 b 0 (.int Word32.one)
  let headed ← counted.store .int32 b 4 (.int byteHeader)
  let sized ← headed.store .int64 b 8 (.long (UInt64.ofNat size))
  sized.store .int64 b 16 (.long (UInt64.ofNat capacity))

/-- The final capacity store leaves the zero size intact. No byte is initialized
until a later push. -/
private theorem reserveBytes_empty {m m' : Memory.State} {capacity : Nat}
    (alloc : reserveBytes m capacity = some m') :
    byteArrayRep.holds m' [] (.pointer m.nextBlock Offset.zero) := by
  simp only [reserveBytes, bind, Option.bind_eq_some_iff] at alloc
  obtain ⟨_, _, _, _, _, _, _, sized, stored⟩ := alloc
  refine ⟨_, rfl, by decide, ?_, by simp⟩
  rw [Memory.State.load_store_other_same_block stored (Or.inr (by decide)),
    Memory.State.load_store_same sized,
    Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
      (value := .long (UInt64.ofNat 0)) rfl trivial]
  rfl

/-- The LP64 `lean_mk_empty_byte_array` branch takes a tagged capacity. -/
def byteArrayEmpty : Operation where
  rule vs m v m' := ∃ w : UInt64, vs = [.long w] ∧ w = taggedWord (w.toNat / 2) ∧
    w.toNat / 2 < Source.Model.bound ∧ arrayDataOffset + w.toNat / 2 < UInt64.size ∧
    reserveBytes m (w.toNat / 2) = some m' ∧ v = .pointer m.nextBlock Offset.zero ∧
    byteArrayRep.holds m' [] v
  unique := by
    rintro _ _ _ _ _ _ ⟨_, rfl, _, _, _, alloc, rfl, _⟩ ⟨_, eq, _, _, _, alloc', rfl, _⟩
    cases eq
    exact ⟨rfl, Option.some.inj (alloc.symm.trans alloc')⟩
  check _
    | [.long w], m => do
      let c := w.toNat / 2
      if h : w = taggedWord c ∧ c < Source.Model.bound ∧ arrayDataOffset + c < UInt64.size then
        let ⟨m', alloc⟩ ← (reserveBytes m c).attach
        return ⟨(.pointer m.nextBlock Offset.zero, m'), w, rfl, h.1, h.2.1, h.2.2, alloc,
          rfl, reserveBytes_empty alloc⟩
      else none
    | _, _ => none

/-- Use the representation already checked by the caller. Copying a shared or
full buffer should only require one scan of the new payload. -/
private def pushInto (b : Block) (o : Offset) (w : UInt32) (m : Memory.State)
    (bytes : List UInt8) (holds : byteArrayRep.holds m bytes (.pointer b Offset.zero)) :
    Option { out : Value × Memory.State //
      ByteArrayPushInPlace [.pointer b o, .int w] m out.1 out.2 } := do
  let ⟨.long cap, read⟩ ← (m.load .int64 b 16).attach | none
  if h : o = Offset.zero ∧ w = w.toUInt8.toUInt32 ∧ bytes.length < cap.toNat ∧
      arrayDataOffset + cap.toNat < UInt64.size ∧ m.load .int32 b 0 = some (.int Word32.one) then
    let ⟨m', stores⟩ ← (byteArrayPushStores m b bytes.length w.toUInt8).attach
    return ⟨(.pointer b Offset.zero, m'), b, bytes, cap.toNat, w.toUInt8,
      by rw [h.1, ← h.2.1], holds, by simpa using read,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2, stores, rfl⟩
  else none

/-- Replay the registered in-place push only on exclusive arrays with room.
The stored size and the incoming byte determine both writes uniquely. -/
private def bytePush : Operation where
  rule := ByteArrayPushInPlace
  unique := by
    rintro _ _ _ _ _ _ ⟨_, _, _, a, rfl, h, _, _, _, _, stores, rfl⟩
      ⟨_, _, _, b, args, h', _, _, _, _, stores', rfl⟩
    simp only [List.cons.injEq, Value.pointer.injEq, Value.int.injEq, and_true] at args
    obtain ⟨rfl, eq⟩ := args
    have same : a = b := by simpa using congrArg UInt32.toUInt8 eq
    cases same
    cases byteArrayRep.functional _ _ _ _ h h'
    exact ⟨rfl, Option.some.inj (stores.symm.trans stores')⟩
  check _
    | [.pointer b o, .int w], m => do
      let ⟨bytes, holds⟩ ← byteArrayAt m b
      pushInto b o w m bytes holds
    | _, _ => none

/-- Allocate a byte array and copy exactly the initialized prefix. -/
def build (m : Memory.State) (capacity : Nat) (xs : List UInt8) : Option Memory.State := do
  guard (xs.length ≤ capacity ∧ arrayDataOffset + capacity < UInt64.size)
  let body ← reserveBytes m capacity xs.length
  body.storeBytes m.nextBlock arrayDataOffset (Memory.injectBytes xs)

/-- lean_sarray_ensure_capacity doubles the requested size unless exact.
A shared buffer with spare space keeps its capacity when copied. -/
private def copyForWrite (m : Memory.State) (b : Block) (xs : List UInt8)
    (needed : Nat) (precise : Bool) :
    Option Memory.State := do
  let .int hd ← m.load .int32 b 4 | none
  let .int count ← m.load .int32 b 0 | none
  let .long c ← m.load .int64 b 16 | none
  guard (hd = byteHeader ∧ xs.length ≤ c.toNat ∧ arrayDataOffset + c.toNat < UInt64.size ∧
    (count ≠ Word32.one ∨ c.toNat < needed))
  let target := if precise then needed else 2 * needed
  build m (if c.toNat < needed then target else c.toNat) xs

/-- Release the old buffer after copying, then check the copied bytes in
the resulting memory before using the in-place push contract. -/
private def copiedPush : Operation where
  rule vs m v m' := ∃ b x xs copied prepared, vs = [.pointer b Offset.zero, x] ∧
    byteArrayRep.holds m xs (.pointer b Offset.zero) ∧
    copyForWrite m b xs (xs.length + 1) false = some copied ∧
    DecRefRuntimeLayer.Release copied b prepared ∧
    byteArrayRep.holds prepared xs (.pointer m.nextBlock Offset.zero) ∧
    ByteArrayPushInPlace [.pointer m.nextBlock Offset.zero, x] prepared v m'
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,_,rfl,h,c,r,_,s⟩ ⟨_,_,_,_,_,args,h',c',r',_,s'⟩
    cases args
    cases byteArrayRep.functional _ _ _ _ h h'
    cases c.symm.trans c'
    cases r.functional r'
    exact bytePush.unique s s'
  check fuel
    | [.pointer b o, .int w], m => do
      if zero : o = Offset.zero then
        let ⟨xs, h⟩ ← byteArrayAt m b
        let ⟨copied, hc⟩ ← (copyForWrite m b xs (xs.length + 1) false).attach
        let ⟨prepared, hr⟩ ← release fuel copied b
        let ⟨ys, hy⟩ ← byteArrayAt prepared m.nextBlock
        if eq : ys = xs then
          let ⟨out, step⟩ ← pushInto m.nextBlock Offset.zero w prepared ys hy
          return ⟨out, b, .int w, xs, copied, prepared, by rw [zero], h, hc, hr, eq ▸ hy, step⟩
        else none
      else none
    | _, _ => none

private def canReuse (vs : List Value) (m : Memory.State) : Bool := Id.run do
  let [.pointer b _, _] := vs | return false
  let some (.long n) := m.load .int64 b 8 | return false
  let some (.long c) := m.load .int64 b 16 | return false
  return n < c && m.load .int32 b 0 == some (.int Word32.one)

/-- Both the rule and checker dispatch on the same concrete input memory. -/
def push : Operation where
  rule vs m := (if canReuse vs m then bytePush else copiedPush).rule vs m
  unique := fun {vs m} => (if canReuse vs m then bytePush else copiedPush).unique
  check fuel vs m := (if canReuse vs m then bytePush else copiedPush).check fuel vs m

/-- The returned array contains the original bytes followed by the argument,
including when growth or sharing required a fresh block. -/
theorem push_result {m m' : Memory.State} {x v : Value} {bytes : List UInt8} {b : UInt8}
    (call : push.rule [x, .int b.toUInt32] m v m') (holds : byteArrayRep.holds m bytes x) :
    byteArrayRep.holds m' (bytes ++ [b]) v := by
  unfold push at call
  simp only at call
  split at call
  · exact (ByteArrayPushInPlace.result_rep call holds).2
  · obtain ⟨_, _, _, _, _, args, read, _, _, kept, step⟩ := call
    cases args
    cases byteArrayRep.functional _ _ _ _ holds read
    exact (ByteArrayPushInPlace.result_rep step kept).2

private def smallNat (w : UInt64) : Option Nat := do
  let n := w.toNat / 2
  guard (w = taggedWord n ∧ n < Source.Model.bound)
  return n

/-- A scalar array has no pointers to visit, so its release takes at most
one cascade step. Reject aliasing on an exclusive buffer. -/
private def prepareSlice (m : Memory.State) (src dest : Block) (ys : List UInt8)
    (needed : Nat) (precise : Bool) : Option (Block × Memory.State) := do
  let .int count ← m.load .int32 dest 0 | none
  let .long cap ← m.load .int64 dest 16 | none
  guard (ys.length ≤ cap.toNat ∧ arrayDataOffset + cap.toNat < UInt64.size)
  if count = Word32.one then
    guard (src ≠ dest)
    if needed ≤ cap.toNat then return (dest, m)
  let copied ← copyForWrite m dest ys needed precise
  let ⟨out, _⟩ ← release 1 copied dest
  return (m.nextBlock, out)

/-- lean_byte_array_copy_slice clamps the source length and destination
offset, then updates only the size field and the copied range. A source
offset past the end returns the original destination without taking ownership
of a copy. -/
private def sliceStep (vs : List Value) (m : Memory.State) :
    Option (Block × List UInt8 × Memory.State) := do
  let [.pointer src a, .long i, .pointer dst b, .long j, .long n, .int flag] := vs | none
  guard (a = Offset.zero ∧ b = Offset.zero ∧ flag ≤ 1)
  let start ← smallNat i
  let pos ← smallNat j
  let len ← smallNat n
  let ⟨xs, _⟩ ← byteArrayAt m src
  let ⟨ys, _⟩ ← byteArrayAt m dst
  if start > xs.length then return (dst, ys, m)
  let bytes := (xs.drop start).take len
  let off := min pos ys.length
  let size := max ys.length (off + bytes.length)
  let (target, prepared) ← prepareSlice m src dst ys size (flag == 1)
  let sized ← prepared.store .int64 target 8 (.long (UInt64.ofNat size))
  let out ← sized.storeBytes target (arrayDataOffset + off) (Memory.injectBytes bytes)
  return (target, ys.take off ++ bytes ++ ys.drop (off + bytes.length), out)

/-- Check the final payload, including all bytes outside the written range. -/
def copySlice : Operation where
  rule vs m v m' := ∃ b bytes, sliceStep vs m = some (b, bytes, m') ∧
    v = .pointer b Offset.zero ∧ byteArrayRep.holds m' bytes v
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,h,rfl,_⟩ ⟨_,_,h',rfl,_⟩
    cases h.symm.trans h'
    exact ⟨rfl, rfl⟩
  check _ vs m := do
    let ⟨(b, bytes, out), step⟩ ← (sliceStep vs m).attach
    let ⟨xs, read⟩ ← byteArrayAt out b
    if same : xs = bytes then
      return ⟨(.pointer b Offset.zero, out), b, bytes, step, rfl, same ▸ read⟩
    else none

end CertiLean.EndToEnd.Replay.ByteBuffer
