/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Get
public import CertiLean.Contract.Byte.ArrayGrow
public import CertiLean.Contract.ReplayHeap
public import CertiLean.Simulation.Claim.ArrayToList

/-! # Checked conversions from boxed arrays

Reconstruct the existing boxed-array call from actual slot loads and a checked
release. The model in `Simulation.Claim.ArrayToList` treats only tagged elements and
builds the fresh list from the released memory. When a slot contains a pointer,
use the reverse fold of `Array.toListImpl`, incrementing the elements before
releasing the array. -/

@[expose] public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.Source.Claim

/-- Read a checked array header and its size and capacity. -/
def arrayFields (m : Memory.State) (b : Block) :
    Option { sizes : Nat × Nat // ArrayFields m b sizes.1 sizes.2 } := do
  let ⟨.int hd, header⟩ ← (m.load .int32 b 4).attach | none
  let ⟨.long n, size⟩ ← (m.load .int64 b 8).attach | none
  let ⟨.long c, capacity⟩ ← (m.load .int64 b 16).attach | none
  if h : hd = setHeaderTagOther hd LeanHeader.constants.arrayTag 0 ∧ n.toNat ≤ c.toNat ∧
      arrayDataOffset + 8 * c.toNat < UInt64.size then
    return ⟨(n.toNat, c.toNat), ⟨hd, header.trans (by rw [← h.1])⟩,
      by simpa only [UInt64.ofNat_toNat] using size,
      by simpa only [UInt64.ofNat_toNat] using capacity, h.2⟩
  else none

private def boxedSlots (m : Memory.State) (b : Block) (start : Nat) : (n : Nat) →
    Option { ks : List Nat // ks.length = n ∧
      (∀ i (h : i < ks.length), m.load .int64 b (↑(arrayDataOffset + 8*(start+i) : Nat)) =
        some (.long (taggedWord ks[i]))) ∧
      ∀ k ∈ ks, k < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 }
  | 0 => some ⟨[], rfl, by simp, by simp⟩
  | n+1 => do
    let ⟨.long w, read⟩ ← (m.load .int64 b (↑(arrayDataOffset + 8*start : Nat))).attach | none
    let k := w.toNat / 2
    if ok : w = taggedWord k ∧ k < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 then
      let ⟨ks, len, slots, small⟩ ← boxedSlots m b (start+1) n
      return ⟨k :: ks, by simp [len], by
        intro i hi
        cases i with
        | zero => exact ok.1 ▸ read
        | succ j =>
          simpa only [List.getElem_cons_succ, show start + j.succ = start + 1 + j by omega]
            using slots j (by simpa using hi), by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | h
          · exact ok.2
          · exact small a h⟩
    else none

private def boxedArrayAt (m : Memory.State) (b : Block) :
    Option { ks // BoxedArray m b ks } := do
  let ⟨(n,c), fields⟩ ← arrayFields m b
  let ⟨ks, len, slots, small⟩ ← boxedSlots m b 0 n
  return ⟨ks, by
    refine ⟨⟨c, len.symm ▸ fields⟩, ?_, small⟩
    intro i hi
    simpa only [List.getElem_map, Nat.zero_add] using slots i (by simpa using hi)⟩

/-- The Clight external function of `lean_array_to_list` in the LP64 context. -/
def arrayToListExternal :=
  ArrayToListRuntimeLayer.arrayToListExternal LP64ClightContext.context

/-- The array contents determine the list and the release determines its initial memory. -/
theorem arrayToList_unique {base : Runtime.Interface} {ef vs m t t' v m' w m''}
    (h : ArrayToListRuntimeLayer.Call base ef vs m t v m')
    (g : ArrayToListRuntimeLayer.Call base ef vs m t' w m'') : v = w ∧ m' = m'' := by
  cases h with
  | toList a r =>
    cases g with
    | toList a' r' =>
      cases a.unique a'
      cases r.functional r'
      exact ⟨rfl, rfl⟩

/-- The replay operation of `lean_array_to_list` on an array of small boxed naturals
(`ArrayToListRuntimeLayer.Call`). The check reads the array at a pointer with offset zero,
releases it, and builds the list of its entries in the released memory. -/
@[no_expose] def arrayToList : Operation where
  rule vs m v m' := ArrayToListRuntimeLayer.Call Runtime.Interface.empty
    arrayToListExternal vs m () v m'
  unique := arrayToList_unique
  check fuel
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨ks, array⟩ ← boxedArrayAt m b
        let ⟨mid, released⟩ ← release fuel m b
        return ⟨(ArrayToListRuntimeLayer.arrayToListValue ks mid,
          ArrayToListRuntimeLayer.arrayToListMemory ks mid), by
          subst o
          exact .toList array released⟩
      else none
    | _, _ => none

open CertiLean.CompCert.V318.Concrete.Runtime.Contract

open ByteBuffer

/-- Allocate a scalar array of one-byte elements, write the bytes in slot order
and leave the original array intact for the final release in lean_byte_array_mk. -/
private def packBytes (m : Memory.State) (ks : List Nat) : Option Memory.State := do
  guard (ks.all (· < 256))
  ByteBuffer.build m ks.length (ks.map UInt8.ofNat)

private def byteArrayMk : Operation where
  rule vs m v m' := ∃ b ks mid, vs = [.pointer b Offset.zero] ∧ BoxedArray m b ks ∧
    packBytes m ks = some mid ∧ DecRefRuntimeLayer.Release mid b m' ∧
    v = .pointer m.nextBlock Offset.zero
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,rfl,a,p,r,rfl⟩ ⟨_,_,_,eq,a',p',r',rfl⟩
    cases eq
    cases a.unique a'
    cases p.symm.trans p'
    exact ⟨rfl, r.functional r'⟩
  check fuel
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨ks, array⟩ ← boxedArrayAt m b
        let ⟨mid, packed⟩ ← (packBytes m ks).attach
        let ⟨out, released⟩ ← release fuel mid b
        return ⟨(.pointer m.nextBlock Offset.zero, out), b, ks, mid, by rw [z],
          array, packed, released, rfl⟩
      else none
    | _, _ => none

/-- Read a byte-array payload without mutating the buffer. -/
def byteRead (read : List UInt8 → List Value → Option Value) : Operation where
  rule vs m v m' := ∃ a xs args, vs = a :: args ∧ byteArrayRep.holds m xs a ∧
    read xs args = some v ∧ m' = m
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,rfl,h,t,rfl⟩ ⟨_,_,_,eq,h',t',rfl⟩
    cases eq
    cases byteArrayRep.functional _ _ _ _ h h'
    exact ⟨Option.some.inj (t.symm.trans t'), rfl⟩
  check _
    | .pointer b o :: args, m => do
      if z : o = Offset.zero then
        let ⟨xs, h⟩ ← readOnlyBytesAt m b
        let ⟨v, t⟩ ← (read xs args).attach
        return ⟨(v,m), .pointer b Offset.zero, xs, args, by rw [z], h, t, rfl⟩
      else none
    | _, _ => none

/-- Reconstruct both byte sequences before applying the registered comparison.
Each representation is functional independently, even for two pointers into
the same block. Neither read changes memory. -/
private def bytePair (read : List UInt8 → List UInt8 → Option Value) : Operation where
  rule := ByteArrayPairRead read
  unique := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl, hx, hy, test, rfl⟩
      ⟨_, _, _, _, args, hx', hy', test', rfl⟩
    cases args
    cases byteArrayRep.functional _ _ _ _ hx hx'
    cases byteArrayRep.functional _ _ _ _ hy hy'
    exact ⟨Option.some.inj (test.symm.trans test'), rfl⟩
  check _
    | [.pointer a p, .pointer b q], m => do
      if zero : p = Offset.zero ∧ q = Offset.zero then
        let ⟨xs, hx⟩ ← readOnlyBytesAt m a
        let ⟨ys, hy⟩ ← readOnlyBytesAt m b
        let ⟨v, test⟩ ← (read xs ys).attach
        return ⟨(v, m), .pointer a Offset.zero, .pointer b Offset.zero, xs, ys,
          by rw [zero.1, zero.2], hx, hy, test, rfl⟩
      else none
    | _, _ => none

/-- The replay operation for the byte-array external function `ef`, or `none` when `ef` is not
one of the entries tried here: `lean_byte_array_mk`, `lean_sarray_size`,
`lean_mk_empty_byte_array`, push, `lean_byte_array_copy_slice`, size, decidable equality and
order, validation, `lean_byte_array_uget`, and the checked and proof-indexed byte reads. -/
@[no_expose] def byteArrayOperation (ef : Clight.ExternalFunction) : Option Operation :=
  let ctx := LP64ClightContext.context
  let obj := RuntimeHeaderClight.objectPointerType ctx
  let word := ScalarClight.sizeType ctx
  let ext name args result := ToClight.externalFunction ctx name
    (ToClight.externalSignature args result Clight.defaultCallingConvention)
  if ef = ext "lean_byte_array_mk" [obj] obj then some byteArrayMk
  else if ef = ext "lean_sarray_size" [obj] word then
    some (byteRead fun xs args => if args.isEmpty then some (.long (UInt64.ofNat xs.length)) else none)
  else if ef = ext "lean_mk_empty_byte_array" [obj] obj then some byteArrayEmpty
  else if ef = byteArrayPushEntry.external then some ByteBuffer.push
  else if ef = ext "lean_byte_array_copy_slice" [obj, obj, obj, obj, obj, ScalarClight.uint8Type] obj then
    some ByteBuffer.copySlice
  else if ef = byteArraySizeEntry.external then
    some (byteRead fun xs args => if args.isEmpty then byteArraySizeRead xs [] else none)
  else if ef = byteArrayDecEqEntry.external then
    some (bytePair (byteArrayTestRead fun a b => decide (a = b)))
  else if ef = byteArrayDecLtEntry.external then
    some (bytePair (byteArrayTestRead fun a b => decide (a < b)))
  else if ef = byteArrayValidateEntry.external then
    some (byteRead fun xs args => if args.isEmpty then byteArrayValidRead xs [] else none)
  else if ef = byteArrayHashEntry.external then
    some (byteRead fun xs args => if args.isEmpty then byteArrayHashRead xs [] else none)
  else if ef = ext "lean_byte_array_uget" [obj, word] ScalarClight.uint8Type then
    some (byteRead fun xs args => do
      let [.long w] := args | none
      byteArrayByteRead xs [w.toNat])
  -- The checked and proof-indexed operations read the same byte in bounds.
  -- byteArrayByteRead rejects an index outside the reconstructed byte sequence.
  else if ef = byteArrayFgetEntry.external ∨
      ef = ext "lean_byte_array_get" [obj, obj] ScalarClight.uint8Type then
    some (byteRead fun xs args => do
      let [.long w] := args | none
      guard (w % 2 == 1)
      byteArrayByteRead xs [w.toNat / 2])
  else none

/-- Tagged words leave memory unchanged. For a pointer, the count update fixes the new memory. -/
theorem incrementUnique {m x m' m''} (h : IncrementWord m x m')
    (h' : IncrementWord m x m'') : m' = m'' := by
  rcases h with ⟨w, rfl, _, rfl⟩ | ⟨b, rfl, inc⟩ <;>
    rcases h' with ⟨w', eq, _, rfl⟩ | ⟨b', eq, inc'⟩ <;> cases eq
  · rfl
  · exact inc.functional inc'

/-- Take a reference to `x` in `m`, with its `IncrementWord` proof: an odd (tagged) word leaves
`m` unchanged, and a pointer at offset zero has its count incremented by `increment`. Any other
value gives `none`. -/
def acquire (m : Memory.State) (x : Value) :
    Option { m' // IncrementWord m x m' } := do
  match h : x with
  | .long w =>
    if odd : w % 2 = 1 then return ⟨m, .inl ⟨w, h, odd, rfl⟩⟩ else none
  | .pointer b o =>
    if z : o = Offset.zero then
      let ⟨m', inc⟩ ← increment m b 1
      return ⟨m', .inr ⟨b, by rw [h, z], inc⟩⟩
    else none
  | _ => none

open CertiLean.EmitC.RuntimeRefinement

/-- Right fold of an owned array. Each element gains a reference before the new
cons cell is built. The array remains live until all slots have been visited. -/
private inductive FoldCells (b : Block) :
    Nat → Memory.State → Value → Value → Memory.State → Prop where
  | nil {m tail} : FoldCells b 0 m tail tail m
  | cons {i m tail x counted allocated head both v out}
      (slot : m.load .int64 b (Int.ofNat (arrayDataOffset + 8*i)) = some x)
      (inc : IncrementWord m x counted)
      (alloc : ConstructorAllocationMemory counted allocated 1 2 0 0)
      (writeHead : allocated.store .int64 counted.nextBlock 8 x = some head)
      (writeTail : head.store .int64 counted.nextBlock 16 tail = some both)
      (rest : FoldCells b i both (.pointer counted.nextBlock Offset.zero) v out) :
      FoldCells b (i+1) m tail v out

/-- The slot fixes the retained value, and deterministic allocation and stores
fix the list pointer and memory passed to the next iteration. -/
private theorem FoldCells.unique {b n m tail v out w out'}
    (h : FoldCells b n m tail v out) (g : FoldCells b n m tail w out') :
    v = w ∧ out = out' := by
  induction h generalizing w out' with
  | nil => cases g; exact ⟨rfl, rfl⟩
  | cons s i a x y _ ih =>
    cases g with
    | cons t j c z u rest =>
      cases s.symm.trans t
      cases incrementUnique i j
      cases a.functional c rfl
      cases x.symm.trans z
      cases y.symm.trans u
      exact ih rest

private def foldCells (b : Block) : (n : Nat) → (m : Memory.State) → (tail : Value) →
    Option { out : Value × Memory.State // FoldCells b n m tail out.1 out.2 }
  | 0, m, tail => some ⟨(tail, m), .nil⟩
  | i+1, m, tail => do
    let ⟨x, read⟩ ← (m.load .int64 b (Int.ofNat (arrayDataOffset + 8*i))).attach
    let ⟨counted, inc⟩ ← acquire m x
    let ⟨allocated, alloc⟩ ← allocCtor counted 1 2 0
    let ⟨head, writeHead⟩ ← (allocated.store .int64 counted.nextBlock 8 x).attach
    let ⟨both, writeTail⟩ ← (head.store .int64 counted.nextBlock 16 tail).attach
    let ⟨out, rest⟩ ← foldCells b i both (.pointer counted.nextBlock Offset.zero)
    return ⟨out, .cons read inc alloc writeHead writeTail rest⟩

private def arrayToListFold : Operation where
  rule vs m v out := ∃ b n c mid, vs = [.pointer b Offset.zero] ∧
    ArrayFields m b n c ∧ FoldCells b n m (.long (taggedWord 0)) v mid ∧
    DecRefRuntimeLayer.Release mid b out
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,rfl,fields,h,r⟩ ⟨_,_,_,_,eq,fields',g,r'⟩
    cases eq
    cases fields.size_eq fields'
    obtain ⟨rfl, rfl⟩ := h.unique g
    exact ⟨rfl, r.functional r'⟩
  check fuel
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨(n,c), fields⟩ ← arrayFields m b
        guard (n ≤ fuel)
        let ⟨(v, mid), fold⟩ ← foldCells b n m (.long (taggedWord 0))
        let ⟨out, released⟩ ← release fuel mid b
        return ⟨(v, out), b, n, c, mid, by rw [z], fields, fold, released⟩
      else none
    | _, _ => none

private def hasPointer (m : Memory.State) (b : Block) : Nat → Bool
  | 0 => false
  | i+1 =>
    match m.load .int64 b (Int.ofNat (arrayDataOffset + 8*i)) with
    | some (.pointer ..) => true
    | _ => hasPointer m b i

/-- Use the existing boxed-array contract on all-tagged inputs. A pointer in any
slot, including a repeated pointer, requires the incrementing fold. -/
private def listOperation (vs : List Value) (m : Memory.State) : Operation :=
  match vs with
  | [.pointer b _] =>
    match arrayFields m b with
    | some ⟨(n, _), _⟩ => if hasPointer m b n then arrayToListFold else arrayToList
    | none => arrayToList
  | _ => arrayToList

/-- The replay operation of `lean_array_to_list` for any slot contents: per call it is the
incrementing fold when a slot of the array holds a pointer, and `arrayToList` otherwise
(`listOperation`). -/
@[no_expose] def arrayToListAny : Operation where
  rule vs m := (listOperation vs m).rule vs m
  unique := fun {vs m} => (listOperation vs m).unique
  check fuel vs m := (listOperation vs m).check fuel vs m

end CertiLean.EndToEnd.Replay
