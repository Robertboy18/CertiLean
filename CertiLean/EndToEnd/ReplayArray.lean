/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.ReplayArrayList
import CertiLean.Runtime.Contract.ArrayPop
import CertiLean.Runtime.Contract.ArrayPushCopy
import CertiLean.Runtime.Contract.ArraySet
import CertiLean.Runtime.Contract.ArraySwap
import CertiLean.Runtime.Contract.ArrayReplicate
import CertiLean.Runtime.Contract.ArraySize
import CertiLean.Runtime.Contract.ArrayGet

/-! # Checked array calls in closed Clight executions

Use the same contracts as the array route. The checker reads the current header and
bounds from memory on each call, including after a push. -/

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC CertiLean.Source.Claim

private def emptyArray : Operation where
  rule := ArrayEmptyAllocates
  unique := ArrayEmptyAllocates.det
  check _
    | [.long w], m => do
      let c := w.toNat / 2
      if h : w = taggedWord c ∧ c < Source.Model.bound ∧ arrayDataOffset + 8 * c < UInt64.size then
        let ⟨m', alloc⟩ ← (arrayAllocationMemory m c).attach
        return ⟨(.pointer m.nextBlock Offset.zero, m'), c, by rw [h.1], h.2.1, h.2.2, alloc, rfl⟩
      else none
    | _, _ => none

private def objectWord : (x : Value) → Option (PLift (Scalar.CanonicalFor
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x))
  | .long _ | .pointer _ _ => some ⟨trivial⟩
  | _ => none

private def arrayPush : Operation where
  rule := ArrayPushInPlace
  unique := ArrayPushInPlace.det
  check _
    | [.pointer b o, x], m => do
      let ⟨(n, c), fields⟩ ← arrayFields m b
      if h : o = Offset.zero ∧ n < c ∧ m.load .int32 b 0 = some (.int Word32.one) then
        let canonical ← objectWord x
        let ⟨m', stores⟩ ← (arrayPushStores m b n x).attach
        return ⟨(.pointer b Offset.zero, m'), b, n, c, x, by rw [h.1], fields,
          h.2.1, h.2.2, canonical.down, stores, rfl⟩
      else none
    | _, _ => none

private def fill (b : Block) : (xs : List Value) → (m : Memory.State) →
    Option { m' // ArrayPushes (.pointer b Offset.zero) xs m m' }
  | [], m => some ⟨m, .nil m⟩
  | x :: xs, m => do
    let ⟨(v, mid), call⟩ ← arrayPush.check 0 [.pointer b Offset.zero, x] m
    have step : ArrayPushInPlace [.pointer b Offset.zero, x] m v mid := call
    let ⟨final, rest⟩ ← fill b xs mid
    return ⟨final, by
      exact .cons (step.result_eq ▸ step) rest⟩

/-- lean_byte_array_data boxes each byte into a freshly allocated array.
Replay the slot writes with the existing push rule and drop the input. -/
private def byteArrayData : Operation where
  rule vs m v m' := ∃ b xs allocated mid, vs = [.pointer b Offset.zero] ∧
    byteArrayRep.holds m xs (.pointer b Offset.zero) ∧ arrayDataOffset + 8 * xs.length < UInt64.size ∧
    arrayAllocationMemory m xs.length = some allocated ∧ v = .pointer m.nextBlock Offset.zero ∧
    ArrayPushes v (xs.map fun x => .long (taggedWord x.toNat)) allocated mid ∧
    DecRefRuntimeLayer.Release mid b m'
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,rfl,h,_,a,rfl,p,r⟩ ⟨_,_,_,_,eq,h',_,a',rfl,p',r'⟩
    cases eq
    cases byteArrayRep.functional _ _ _ _ h h'
    cases a.symm.trans a'
    cases p.det p'
    exact ⟨rfl, r.functional r'⟩
  check fuel
    | [.pointer b o], m => do
      let ⟨xs, read⟩ ← ByteBuffer.readOnlyBytesAt m b
      if fit : o = Offset.zero ∧ arrayDataOffset + 8 * xs.length < UInt64.size then
        let ⟨allocated, alloc⟩ ← (arrayAllocationMemory m xs.length).attach
        let ⟨mid, pushes⟩ ← fill m.nextBlock (xs.map fun x => .long (taggedWord x.toNat)) allocated
        let ⟨out, drop⟩ ← release fuel mid b
        return ⟨(.pointer m.nextBlock Offset.zero, out), b, xs, allocated, mid,
          by rw [fit.1], read, fit.2, alloc, rfl, pushes, drop⟩
      else none
    | _, _ => none

/-- Transfer the fields of an exclusive list spine. Each cons cell is freed once.
The elements pass to the array without an increment or decrement. -/
private def uncons (m : Memory.State) (b : Block) : Option (Value × Value × Memory.State) := do
  guard (m.load .int32 b 0 = some (.int 1) ∧
    m.load .int32 b 4 = some (.int (packedConstructorHeader 1 2 24)))
  let x ← m.load .int64 b 8
  let xs ← m.load .int64 b 16
  return (x, xs, ← m.mallocFree b)

private inductive Spine : Memory.State → Value → List Value → Memory.State → Prop where
  | nil {m} : Spine m (.long 1) [] m
  | cons {m b x tail mid xs out} (read : uncons m b = some (x, tail, mid))
      (rest : Spine mid tail xs out) : Spine m (.pointer b Offset.zero) (x :: xs) out

/-- Reading and freeing the same cons cell gives the same head, tail and memory
for the recursive traversal. -/
private theorem Spine.unique {m v xs m' ys m''} (h : Spine m v xs m') (g : Spine m v ys m'') :
    xs = ys ∧ m' = m'' := by
  induction h generalizing ys m'' with
  | nil => cases g; exact ⟨rfl, rfl⟩
  | cons read _ ih =>
    cases g with
    | cons read' rest =>
      cases read.symm.trans read'
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

private def spine : Nat → (m : Memory.State) → (v : Value) →
    Option { out : List Value × Memory.State // Spine m v out.1 out.2 }
  | _, m, .long w => if h : w = 1 then some ⟨([], m), by subst w; exact .nil⟩ else none
  | n+1, m, .pointer b o => do
    if z : o = Offset.zero then
      let ⟨(x, tail, mid), read⟩ ← (uncons m b).attach
      let ⟨(xs, out), rest⟩ ← spine n mid tail
      return ⟨(x :: xs, out), by subst o; exact .cons read rest⟩
    else none
  | _, _, _ => none

private def fromList : Operation where
  rule vs m v m' := ∃ root xs mid allocated, vs = [root] ∧ Spine m root xs mid ∧
    xs.length < Source.Model.bound ∧ arrayDataOffset + 8 * xs.length < UInt64.size ∧
    arrayAllocationMemory mid xs.length = some allocated ∧
    v = .pointer mid.nextBlock Offset.zero ∧ ArrayPushes v xs allocated m'
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,rfl,h,_,_,a,rfl,p⟩ ⟨_,_,_,_,eq,g,_,_,b,rfl,q⟩
    cases eq
    obtain ⟨rfl, rfl⟩ := h.unique g
    cases a.symm.trans b
    exact ⟨rfl, p.det q⟩
  check fuel
    | [v], m => do
      let ⟨(xs, mid), h⟩ ← spine fuel m v
      if fit : xs.length < Source.Model.bound ∧ arrayDataOffset + 8 * xs.length < UInt64.size then
        let ⟨allocated, alloc⟩ ← (arrayAllocationMemory mid xs.length).attach
        let ⟨out, pushes⟩ ← fill mid.nextBlock xs allocated
        return ⟨(.pointer mid.nextBlock Offset.zero, out), v, xs, mid, allocated, rfl,
          h, fit.1, fit.2, alloc, rfl, pushes⟩
      else none
    | _, _ => none

private def arrayConversionExternal (name : String) :=
  let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  ToClight.externalFunction LP64ClightContext.context name
    (ToClight.externalSignature [obj] obj Clight.defaultCallingConvention)

private def replicateArray : Operation where
  rule := ArrayReplicate
  unique := ArrayReplicate.det
  check fuel
    | [.long w, x], m => do
      let n := w.toNat / 2
      if h : w = taggedWord n ∧ n < Source.Model.bound ∧
          arrayDataOffset + 8 * n < UInt64.size ∧ n ≤ fuel then
        let ⟨allocated, alloc⟩ ← (arrayAllocationMemory m n).attach
        let ⟨pushed, pushes⟩ ← fill m.nextBlock (List.replicate n x) allocated
        match hx : x with
        | .long v =>
          let k := v.toNat / 2
          if tag : k < Source.Model.bound ∧ v = taggedWord k then
            return ⟨(.pointer m.nextBlock Offset.zero, pushed), n, _, allocated, pushed,
              by rw [h.1], h.2.1, h.2.2.1, alloc, pushes, .inl ⟨k, tag.1, by rw [hx, tag.2], rfl⟩, rfl⟩
          else none
        | .pointer b o =>
          if ok : o = Offset.zero ∧ 0 < n then
            let ⟨m', inc⟩ ← increment pushed b (n-1)
            return ⟨(.pointer m.nextBlock Offset.zero, m'), n, _, allocated, pushed,
              by rw [h.1], h.2.1, h.2.2.1, alloc, pushes, .inr ⟨b, by rw [hx, ok.1], ok.2, inc⟩, rfl⟩
          else none
        | _ => none
      else none
    | _, _ => none

private def sizeOfArray : Operation where
  rule := ArrayGetSize
  unique := by
    rintro _ _ _ _ _ _ ⟨b, n, c, rfl, fields, _, rfl, rfl⟩ ⟨_, _, _, eq, other, _, rfl, rfl⟩
    cases eq
    cases fields.size_eq other
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer b o], m => do
      let ⟨(n, c), fields⟩ ← arrayFields m b
      if h : o = Offset.zero ∧ n < Source.Model.bound then
        return ⟨(.long (taggedWord n), m), b, n, c, by rw [h.1], fields, h.2, rfl, rfl⟩
      else none
    | _, _ => none

private def usizeOfArray : Operation where
  rule := ArrayUsize
  unique := by
    rintro _ _ _ _ _ _ ⟨b, n, c, rfl, fields, rfl, rfl⟩ ⟨_, _, _, eq, other, rfl, rfl⟩
    cases eq
    cases fields.size_eq other
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer b o], m => do
      let ⟨(n, c), fields⟩ ← arrayFields m b
      if h : o = Offset.zero then
        return ⟨(.long (UInt64.ofNat n), m), b, n, c, by rw [h], fields, rfl, rfl⟩
      else none
    | _, _ => none

/-- The array’s byte footprint bounds every valid slot index by the tagged-word limit. -/
private theorem indexSmall {m b n c i} (fields : ArrayFields m b n c) (h : i < n) :
    i < Source.Model.bound := by
  change i < 2^63
  obtain ⟨_, _, _, le, fit⟩ := fields
  change 24 + 8 * c < 2^64 at fit
  omega

private def borrowed : Operation where
  rule := ArrayGetBorrowed
  unique := by
    rintro _ _ _ _ _ _ ⟨b, n, c, i, rfl, fields, lt, rfl, read⟩ ⟨b', n', c', j, eq, fields', lt', rfl, read'⟩
    obtain ⟨rfl, same⟩ : b = b' ∧ taggedWord i = taggedWord j := by simpa using eq
    cases taggedWord_injective (indexSmall fields lt) (indexSmall fields' lt') same
    exact ⟨Option.some.inj (read.symm.trans read'), rfl⟩
  check _
    | [.pointer b o, .long w], m => do
      let ⟨(n, c), fields⟩ ← arrayFields m b
      let i := w.toNat / 2
      if h : o = Offset.zero ∧ w = taggedWord i ∧ i < n then
        let ⟨x, read⟩ ← (m.load .int64 b (Int.ofNat (arrayDataOffset + 8*i))).attach
        return ⟨(x, m), b, n, c, i, by rw [h.1, h.2.1], fields, h.2.2, rfl, read⟩
      else none
    | _, _ => none

private def borrowedBang : Operation where
  rule := ArrayGetBangBorrowed
  unique := by
    rintro _ _ _ _ _ _ ⟨_, _, rfl, h⟩ ⟨_, _, eq, h'⟩
    cases eq
    exact borrowed.unique h h'
  check fuel
    | d :: vs, m => do
      let ⟨out, h⟩ ← borrowed.check fuel vs m
      return ⟨out, d, vs, rfl, h⟩
    | [], _ => none

private def borrowedUsize : Operation where
  rule := ArrayUgetBorrowed
  unique := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl, _, _, rfl, read⟩ ⟨_, _, _, _, eq, _, _, rfl, read'⟩
    cases eq
    exact ⟨Option.some.inj (read.symm.trans read'), rfl⟩
  check _
    | [.pointer b o, .long w], m => do
      let ⟨(n, c), fields⟩ ← arrayFields m b
      if h : o = Offset.zero ∧ w.toNat < n then
        let ⟨x, read⟩ ← (m.load .int64 b (Int.ofNat (arrayDataOffset + 8*w.toNat))).attach
        return ⟨(x, m), b, n, c, w, by rw [h.1], fields, h.2, rfl, read⟩
      else none
    | _, _ => none

/-- Both owned reads transfer a reference. Only the index encoding differs. -/
private def owned (word : Nat → UInt64) (decode : UInt64 → Nat)
    (inj : ∀ {i j}, i < Source.Model.bound → j < Source.Model.bound → word i = word j → i = j) :
    Operation where
  rule := ArrayGetOwned word
  unique := by
    rintro _ _ _ _ _ _ ⟨b, _, _, i, rfl, fields, lt, read, inc⟩
      ⟨b', _, _, j, eq, fields', lt', read', inc'⟩
    obtain ⟨rfl, same⟩ : b = b' ∧ word i = word j := by simpa using eq
    cases inj (indexSmall fields lt) (indexSmall fields' lt') same
    cases read.symm.trans read'
    exact ⟨rfl, incrementUnique inc inc'⟩
  check _
    | [.pointer b o, .long w], m => do
      let ⟨(n, c), fields⟩ ← arrayFields m b
      let i := decode w
      if h : o = Offset.zero ∧ w = word i ∧ i < n then
        let ⟨x, read⟩ ← (m.load .int64 b (Int.ofNat (arrayDataOffset + 8*i))).attach
        let ⟨m', inc⟩ ← acquire m x
        return ⟨(x, m'), b, n, c, i, by rw [h.1, h.2.1], fields, h.2.2, read, inc⟩
      else none
    | _, _ => none

/-- In the checked in-bounds branch, lean_array_get ignores its borrowed
default and returns the slot with one owned reference. The existing tagged
index operation checks the array size and performs that increment. -/
private def ownedBang : Operation :=
  let read := owned taggedWord (·.toNat / 2) taggedWord_injective
  { rule := fun vs m v m' => ∃ d args, vs = d :: args ∧ read.rule args m v m'
    unique := by
      rintro _ _ _ _ _ _ ⟨_, _, rfl, h⟩ ⟨_, _, eq, h'⟩
      cases eq
      exact read.unique h h'
    check := fun fuel => fun
      | d :: args, m => do
        let ⟨out, call⟩ ← read.check fuel args m
        return ⟨out, d, args, rfl, call⟩
      | [], _ => none }

/-- LP64 signature of the owned checked read in lean.h. -/
private def arrayGetBangExternal :=
  let ctx := LP64ClightContext.context
  let obj := RuntimeHeaderClight.objectPointerType ctx
  ToClight.externalFunction ctx "lean_array_get"
    (ToClight.externalSignature [obj, obj, obj] obj Clight.defaultCallingConvention)

/-- Below the tagged-word limit, converting an index to a raw 64-bit word cannot wrap. -/
private theorem rawIndex {i j : Nat} (hi : i < Source.Model.bound) (hj : j < Source.Model.bound)
    (eq : UInt64.ofNat i = UInt64.ofNat j) : i = j := by
  change i < 2^63 at hi
  change j < 2^63 at hj
  have h := congrArg UInt64.toNat eq
  simp only [UInt64.toNat_ofNat'] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

/-- Replay an array mutation only after checking the header, dimensions and reference
count. The model determines the complete result, including the updated memory. -/
private abbrev Mutation := Memory.State → Block → Nat → Nat → UInt32 → List Value →
  Option (Value × Memory.State)

private def mutation (step : Mutation) : Operation where
  rule vs m v m' := ∃ b n c rc args, vs = .pointer b Offset.zero :: args ∧
    ArrayFields m b n c ∧ m.load .int32 b 0 = some (.int rc) ∧ step m b n c rc args = some (v, m')
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,_,rfl,f,r,h⟩ ⟨_,_,_,_,_,eq,g,s,k⟩
    cases eq
    cases f.size_eq g
    cases f.capacity_eq g
    cases r.symm.trans s
    exact Prod.mk.inj (Option.some.inj (h.symm.trans k))
  check _
    | .pointer b o :: args, m => do
      if z : o = Offset.zero then
        let ⟨(n,c), f⟩ ← arrayFields m b
        let ⟨.int rc, r⟩ ← (m.load .int32 b 0).attach | none
        let ⟨out, h⟩ ← (step m b n c rc args).attach
        return ⟨out, b, n, c, rc, args, by rw [z], f, r, h⟩
      else none
    | _, _ => none

private def slotOffset (i : Nat) : Int := Int.ofNat (arrayDataOffset + 8*i)

/-- The copy loop reads the old slots in order. Only shared arrays retain their elements. -/
private def copySlots (src : Memory.State) (b : Block) (inc : Bool) :
    Nat → Nat → Memory.State → Option Memory.State
  | 0, _, m => some m
  | n+1, i, m => do
    let x ← src.load .int64 b (slotOffset i)
    let _ ← objectWord x
    let stored ← m.store .int64 src.nextBlock (slotOffset i) x
    let counted ← if inc then (acquire stored x).map Subtype.val else some stored
    copySlots src b inc n (i+1) counted

/-- Match each slot read and store with one step of the copy contract. Exclusive
ownership transfers the slot without incrementing its reference count. -/
private theorem transfer_sound {src : Memory.State} {b : Block} {i : Nat} {xs : List Value}
    {m out : Memory.State}
    (slots : ∀ j (h : j < xs.length), src.load .int64 b (slotOffset (i+j)) = some xs[j])
    (run : copySlots src b false xs.length i m = some out) :
    ArrayCopySlots src.nextBlock false i xs m out := by
  induction xs generalizing m i with
  | nil => simp [copySlots] at run; subst out; exact .nil _ _
  | cons x xs ih =>
    have head : src.load .int64 b (slotOffset i) = some x := slots 0 (by simp)
    simp only [List.length_cons, copySlots, head, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, he, run⟩ := Option.bind_eq_some_iff.mp run
    cases he
    obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨stored, write, rest⟩ := Option.bind_eq_some_iff.mp run
    refine .cons write (counted := stored) rfl (ih ?_ rest)
    intro j h
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact slots (j+1) (by simp [h])

private def exclusivePush (m : Memory.State) (b : Block) (n c : Nat) (x : Value) :
    Option (Value × Memory.State) := do
  if n < c then return (.pointer b Offset.zero, ← arrayPushStores m b n x)
  guard (arrayDataOffset + 8 * pushCapacity n c < UInt64.size)
  let allocated ← (← arrayAllocationMemory m (pushCapacity n c)).store .int64 m.nextBlock 8
    (.long (UInt64.ofNat n))
  let copied ← copySlots m b false n 0 allocated
  let released ← copied.mallocFree b
  return (.pointer m.nextBlock Offset.zero, ← arrayPushStores released m.nextBlock n x)

/-- An exclusive array with a free slot is changed in place. Every other array is copied at the
capacity `pushCapacity`, which keeps the spare capacity of a shared array above twice its size. -/
private def pushStep : Mutation := fun m b n c rc args => do
  let [x] := args | none
  let _ ← objectWord x
  if rc = 1 then return ← exclusivePush m b n c x
  guard (rc < 2^31)
  let cap := pushCapacity n c
  guard (arrayDataOffset + 8*cap < UInt64.size)
  let allocated ← (← arrayAllocationMemory m cap).store .int64 m.nextBlock 8
    (.long (UInt64.ofNat n))
  let mut mem ← copySlots m b true n 0 allocated
  if rc != 0 then
    guard (mem.load .int32 b 0 == some (.int rc))
    mem ← mem.store .int32 b 0 (.int (rc - 1))
  return (.pointer m.nextBlock Offset.zero, ← arrayPushStores mem m.nextBlock n x)

/-- The runtime operation used by replay for pushes. -/
def pushArray : Operation := mutation pushStep

/-- For every exclusive represented array, either branch of the replayed push
implements list append. The element representation must survive the memory change. -/
theorem pushArray_result {B : Type} {E : MemRep B} {m out : Memory.State} {b : Block}
    {x v : Value} {xs : List B} {y : B}
    (call : pushArray.rule [.pointer b Offset.zero, x] m v out)
    (valid : m.validBlock b) (exclusive : DecRef.CountAt m b Offset.zero 1)
    (array : (arrayRep E).holds m xs (.pointer b Offset.zero)) (element : E.holds m y x)
    (words : ∀ {z w}, E.holds m z w →
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) w)
    (keeps : ∀ {z w}, E.holds m z w → E.holds out z w) :
    (arrayRep E).holds out (xs ++ [y]) v := by
  obtain ⟨_, n, c, rc, _, eq, fields, count, step⟩ := call
  cases eq
  have one : m.load .int32 b 0 = some (.int 1) := exclusive
  have hr : rc = 1 := Value.int.inj (Option.some.inj (count.symm.trans one))
  subst rc
  simp only [pushStep, ↓reduceIte] at step
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp step
  by_cases room : n < c
  · simp only [exclusivePush, room, ↓reduceIte] at run
    obtain ⟨_, store, eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq
    exact ArrayPushInPlace.result_rep ⟨b,n,c,x,rfl,fields,room,one,words element,store,rfl⟩
      array element keeps
  · have full : n = c := Nat.le_antisymm fields.2.2.2.1 (Nat.le_of_not_gt room)
    subst c
    have data := array
    obtain ⟨_, _, elements, heq, info, len, slots, _⟩ := data
    cases heq
    have size := len.trans (info.size_eq fields)
    simp only [exclusivePush, room, ↓reduceIte, guard] at run
    obtain ⟨_, fit, run⟩ := Option.bind_eq_some_iff.mp run
    split at fit
    · obtain ⟨empty, alloc, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨allocated, sized, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨copied, copy, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨released, free, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_, stores, eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq
      have transfer : ArrayCopySlots m.nextBlock false 0 elements allocated copied :=
        transfer_sound (src := m) (b := b) (fun j h => by simpa [slotOffset] using slots j h)
          (by rw [size]; exact copy)
      have copies : ArrayCopies b (pushCapacity n n) elements m released :=
        ⟨empty, allocated, copied, alloc, size ▸ sized, .inl ⟨exclusive, transfer, free⟩⟩
      have free := lt_pushCapacity (Nat.le_refl n)
      have fits : arrayDataOffset + 8 * pushCapacity n n < UInt64.size := by assumption
      exact ArrayPushCopy.result_rep ⟨b, n, elements, [x], released, rfl, valid,
          by rw [size]; exact fields, slots, by rw [size]; exact fits, fun _ => size,
          by rw [size]; exact copies, _, n, _, x, rfl,
          by simpa only [size] using copies.fields valid fits (by rw [size]; exact Nat.le_of_lt free),
          free,
          copies.one valid fits exclusive, words element, stores, rfl⟩ array element words keeps
    · cases fit

/-- A dropped tagged object needs no decrement. Reject a missing slot or heap object. -/
private def scalarSlot (m : Memory.State) (b : Block) (i : Nat) : Bool :=
  match m.load .int64 b (slotOffset i) with
  | some (.long w) => w % 2 == 1
  | _ => false

private def popStep : Mutation := fun m b n _ rc args => do
  guard (rc == 1 && args.isEmpty && (n == 0 || scalarSlot m b (n-1)))
  arrayPopModel m [.pointer b Offset.zero]

private def swapStep : Mutation := fun m b n _ rc args => do
  let [.long i, .long j] := args | none
  guard (rc == 1 && i % 2 == 1 && j % 2 == 1 && i.toNat / 2 < n && j.toNat / 2 < n)
  let _ ← objectWord (← m.load .int64 b (slotOffset (i.toNat / 2)))
  let _ ← objectWord (← m.load .int64 b (slotOffset (j.toNat / 2)))
  arraySwapModel m (.pointer b Offset.zero :: args)

private def setStep (raw : Bool) : Mutation := fun m b n _ rc args => do
  let [.long w, x] := args | none
  let _ ← objectWord x
  let index (i : UInt64) := if raw then i.toNat else i.toNat / 2
  guard (rc == 1 && (raw || w % 2 == 1) && index w < n && scalarSlot m b (index w))
  arraySetModel index m (.pointer b Offset.zero :: args)

/-- The replay operation for the array external function `ef`: `lean_mk_empty_array_with_capacity`,
`lean_array_to_list`, `lean_array_mk`, `lean_byte_array_data`, `lean_array_push`,
`lean_array_pop`, `lean_array_fswap`, `lean_array_fset`, `lean_array_uset`, `lean_mk_array`,
`lean_array_get_size`, `lean_array_size`, and the reads `lean_array_fget_borrowed`,
`lean_array_get`, `lean_array_get_borrowed`, `lean_array_uget_borrowed`, `lean_array_fget` and
`lean_array_uget`; any other `ef` is passed to `byteArrayOperation`. Pop, swap and the two sets
are checked only on arrays with reference count 1, and pop and the sets only when the dropped
slot holds a scalar (or, for pop, the array is empty). -/
def arrayOperation (ef : Clight.ExternalFunction) : Option Operation :=
  if ef = arrayEmptyEntry.external then some emptyArray
  else if ef = arrayToListExternal then some arrayToListAny
  else if ef = arrayConversionExternal "lean_array_mk" then some fromList
  else if ef = arrayConversionExternal "lean_byte_array_data" then some byteArrayData
  else if ef = arrayPushEntry.external then some pushArray
  else if ef = arrayPopEntry.external then some (mutation popStep)
  else if ef = arraySwapEntry.external then some (mutation swapStep)
  else if ef = arraySetEntry.external then some (mutation (setStep false))
  else if ef = arrayUsetEntry.external then some (mutation (setStep true))
  else if ef = arrayReplicateEntry.external then some replicateArray
  else if ef = arraySizeEntry.external then some sizeOfArray
  else if ef = arrayUsizeEntry.external then some usizeOfArray
  else if ef = arrayGetBorrowedEntry.external then some borrowed
  else if ef = arrayGetBangExternal then some ownedBang
  else if ef = arrayGetBangBorrowedEntry.external then some borrowedBang
  else if ef = arrayUgetBorrowedEntry.external then some borrowedUsize
  else if ef = arrayFgetEntry.external then some (owned taggedWord (·.toNat / 2) taggedWord_injective)
  else if ef = arrayUgetEntry.external then some (owned UInt64.ofNat UInt64.toNat rawIndex)
  else byteArrayOperation ef

end CertiLean.EndToEnd.Replay
