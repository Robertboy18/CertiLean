/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.ReplayHeap
import CertiLean.Runtime.Header.Inline.OfNatDefinitions
import CertiLean.CompCert.V318.Concrete.Memory.ByteRange
import CertiLean.Runtime.Contract.NatCall
import CertiLean.Simulation.Concrete.WordNat
import CertiLean.Runtime.Contract.MallocGhost
import CertiLean.Runtime.Contract.NatArith
import CertiLean.Runtime.Contract.IntArith
import CertiLean.Runtime.Contract.NatAbs

/-!
# Numeric contracts in checked Clight executions

The contract registry specifies the number and effect of each slow path. Replay additionally
needs a unique final memory. Use one deterministic implementation of the abstract MPZ allocator
and prove that it meets `Contract.Allocates`. The payload layout is private to the model.
-/

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC

/-- Read the signed code of the MPZ from the bytes after the header. The size prefix
is the one used by `mallocFree`. Require the MPZ header even for a readable payload. -/
def numbers : MpzGhost where
  mpzOf m b := do
    guard (m.load .int32 b 4 == some (.int MpzGhost.mpzHeaderWord))
    let .long size ← m.load .int64 b (-8) | none
    guard (8 < size.toNat)
    let bytes ← m.loadBytes b 8 (Int.ofNat (size.toNat - 8))
    let n := Memory.natOfBytes (← Memory.projectBytes bytes)
    return if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- A fresh allocation with count one and little-endian payload. Check the stored
representation, permissions and readback before accepting the allocation. -/
def mpzMemory (m : Memory.State) (i : Int) : Option Memory.State := do
  let n := (MpzGhost.code i).toNat
  let len := n.log2 / 8 + 1
  let allocated ← m.malloc (Int.ofNat (8 + len))
  let counted ← allocated.store .int32 m.nextBlock 0 (.int 1)
  let headed ← counted.store .int32 m.nextBlock 4 (.int MpzGhost.mpzHeaderWord)
  let filled ← headed.storeBytes m.nextBlock 8 (Memory.injectBytes (Memory.bytesOfNat len n))
  if numbers.mpzOf filled m.nextBlock = some i ∧
      filled.load .int32 m.nextBlock 0 = some (.int 1) ∧
      filled.validAccess .int32 m.nextBlock 0 .writable = true then
    return filled
  else none

theorem mpzMemory_sound {m m' : Memory.State} {i : Int}
    (h : mpzMemory m i = some m') :
    Allocates numbers m i (.pointer m.nextBlock Offset.zero) m' := by
  obtain ⟨allocated, alloc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨counted, count, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨headed, head, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨filled, write, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i checks
    cases h
    have fresh : ¬m.validBlock m.nextBlock := Nat.lt_irrefl _
    have next : m'.nextBlock = FrontendHelpers.positiveSucc m.nextBlock := by
      rw [Memory.State.nextBlock_storeBytes write, Memory.State.nextBlock_store head,
        Memory.State.nextBlock_store count, Memory.State.nextBlock_malloc alloc]
    have frame := (((Memory.State.malloc_preservesExistingBlocks alloc).store fresh count).store
      fresh head).storeBytes fresh write
    refine ⟨rfl, ⟨frame, ?_, next⟩, checks.1, ?_, checks.2⟩
    · unfold Memory.State.validBlock
      rw [next]
      exact m.allocate_validBlock_new 0 1
    · intro b valid
      simp only [numbers, ← frame.load valid, ← frame.loadBytes valid]
  · contradiction

/-- Build a normalized natural according to the existing arithmetic contracts. -/
def buildNat (m : Memory.State) (n : Nat) : Option (Value × Memory.State) := do
  if n < Source.Model.bound then return (.long (taggedWord n), m)
  return (.pointer m.nextBlock Offset.zero, ← mpzMemory m n)

theorem buildNat_sound {m m' : Memory.State} {n : Nat} {v : Value}
    (h : buildNat m n = some (v, m')) : NatArith.Builds numbers m n v m' := by
  unfold buildNat at h
  split at h
  · cases h
    exact .inl ⟨by assumption, rfl, rfl⟩
  · obtain ⟨_, alloc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .inr ⟨Nat.le_of_not_lt (by assumption), mpzMemory_sound alloc⟩


/-- Propose an argument of a contract domain. The domain must hold for the
actual argument words and the memory at this call. -/
abbrev ReadDomain {S K : Type} (family : Family S K) (op : S) :=
  Nat → (vs : List Value) → (m : Memory.State) → Option {n // family.Domain op numbers m vs n}

/-- For contracts that build a new result, specialize their memory choice to
the deterministic allocator. Operations that retain or consume an argument
need a corresponding memory transition and are declined here. -/
def built {S K : Type} (family : Family S K) (op : S) (read : ReadDomain family op)
    (build : Memory.State → K → Option (Value × Memory.State))
    (sound : ∀ {m n v m'}, build m n = some (v, m') →
      family.Returns numbers m .built n v m') : Operation where
  rule vs m v m' := ∃ n, family.Domain op numbers m vs n ∧
    family.Returns numbers m (family.effect op vs) n v m' ∧ build m n = some (v, m')
  unique := by
    rintro _ _ _ _ _ _ ⟨n, h, _, out⟩ ⟨n', h', _, out'⟩
    cases family.domain_unique h h'
    exact Prod.mk.inj (Option.some.inj (out.symm.trans out'))
  check fuel vs m := do
    match kind : family.effect op vs with
    | .built =>
      let ⟨n, h⟩ ← read fuel vs m
      let ⟨(v, m'), out⟩ ← (build m n).attach
      return ⟨(v, m'), n, h, by rw [kind]; exact sound out, out⟩
    | _ => none

private def slow (x y : Value) : Option (PLift (¬(IsTaggedWord x ∧ IsTaggedWord y))) :=
  match x, y with
  | .pointer .., _ => some ⟨fun h => h.1⟩
  | _, .pointer .. => some ⟨fun h => h.2⟩
  | _, _ => none

private def guardArith (op : NatArith) (a b : Nat) : Decidable (op.Guard a b) := by
  cases op <;> simp only [NatArith.Guard] <;> infer_instance

private def readArith (op : NatArith.Slow) : ReadDomain NatArith.family op :=
  fun _ vs m => match op, vs with
  | .usizeToNat, [.long w] =>
    if h : Source.Model.bound ≤ w.toNat then some ⟨w.toNat, w, rfl, h, rfl⟩ else none
  | .overflowMul, [.long x, .long y] =>
    if h : x.toNat < Source.Model.bound ∧ y.toNat < Source.Model.bound ∧
        Source.Model.bound ≤ x.toNat * y.toNat then
      some ⟨_, x, y, rfl, h.1, h.2.1, h.2.2, rfl⟩
    else none
  | .big f, [x, y] => do
    let ⟨heap⟩ ← slow x y
    let ⟨a, ha⟩ ← (numbers.natOf m x).attach
    let ⟨b, hb⟩ ← (numbers.natOf m y).attach
    letI := guardArith f a b
    if valid : f.Guard a b then
      return ⟨_, x, y, a, b, rfl, heap, ha, hb, valid, rfl⟩
    else none
  | _, _ => none

private def arguments (m : Memory.State) : (vs : List Value) →
    Option {ns // List.Forall₂ (fun v n => numbers.natOf m v = some n) vs ns}
  | [] => some ⟨[], .nil⟩
  | v :: vs => do
    let ⟨n, h⟩ ← (numbers.natOf m v).attach
    let ⟨ns, hs⟩ ← arguments m vs
    return ⟨n :: ns, .cons h hs⟩

private def guardCall (fuel : Nat) : (op : Source.Model.NatCallOp) → (ns : List Nat) →
    Option (PLift (op.Guard ns))
  | .shiftLeft, [_, b] =>
    if h : b < 2^32 ∧ b ≤ fuel then some ⟨Or.inr h.1⟩ else none
  | .pow, [a,b] =>
    if h : b < 2^32 ∧ (a.log2 + 1) * b ≤ fuel then some ⟨h.1⟩ else none
  | .gcd, [_,_] | .log2, [_] => some ⟨trivial⟩
  | .powMod, [_,e,m] => if h : 0 < m ∧ e < 2^32 then some ⟨h⟩ else none
  | _, _ => none

private def readCall (op : Source.Model.NatCallOp) : ReadDomain NatCall.family op :=
  fun fuel vs m => do
    let ⟨ns, h⟩ ← arguments m vs
    let ⟨valid⟩ ← guardCall fuel op ns
    return ⟨_, ns, h, valid, rfl⟩

def arithmetic (op : NatArith.Slow) : Operation :=
  built NatArith.family op (readArith op) buildNat buildNat_sound

def natCall (op : Source.Model.NatCallOp) : Operation :=
  built NatCall.family op (readCall op) buildNat buildNat_sound

/-- The same word conversion is used by the large-literal layer. -/
theorem wordCall (base : Runtime.Interface) {vs m v m'}
    (h : (arithmetic .usizeToNat).rule vs m v m') :
    WordNatRuntimeLayer.Call base WordNatRuntimeLayer.external vs m base.emptyTrace v m' := by
  obtain ⟨n, ⟨w, rfl, large, rfl⟩, _, out⟩ := h
  rcases buildNat_sound out with ⟨small, _⟩ | ⟨_, rfl, alloc, _⟩
  · exact False.elim (Nat.not_lt.mpr large small)
  · exact .allocate large alloc

private def comparison (c : NatComparison) : Operation where
  rule := c.Rule numbers
  unique := NatComparison.rule_det
  check _
    | [x, y], m => do
      let ⟨heap⟩ ← slow x y
      let ⟨a, ha⟩ ← (c.domain.read numbers m x).attach
      let ⟨b, hb⟩ ← (c.domain.read numbers m y).attach
      return ⟨(.int (if c.test a b then 1 else 0), m), x, y, a, b, rfl, heap, ha, hb, rfl, rfl⟩
    | _, _ => none

private def buildInt (m : Memory.State) (i : Int) : Option (Value × Memory.State) := do
  if Source.Model.IntSmall i then return (.long (taggedWord (Source.Model.intPayload i)), m)
  return (.pointer m.nextBlock Offset.zero, ← mpzMemory m i)

theorem buildInt_sound {m m' : Memory.State} {i : Int} {v : Value}
    (h : buildInt m i = some (v, m')) : IntArith.Builds numbers m i v m' := by
  unfold buildInt at h
  split at h
  · cases h
    exact .inl ⟨by assumption, rfl, rfl⟩
  · obtain ⟨_, alloc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .inr ⟨by assumption, mpzMemory_sound alloc⟩

private def readInt (op : IntArith.Slow) : ReadDomain IntArith.family op :=
  fun _ vs m => match op, vs with
  | .big f, [x, y] => do
    let ⟨heap⟩ ← slow x y
    let ⟨a, ha⟩ ← (numbers.intOf m x).attach
    let ⟨b, hb⟩ ← (numbers.intOf m y).attach
    return ⟨_, x, y, a, b, rfl, heap, ha, hb, rfl⟩
  | .neg, [.pointer b o] => do
    let ⟨a, ha⟩ ← (numbers.intOf m (.pointer b o)).attach
    return ⟨_, .pointer b o, a, rfl, id, ha, rfl⟩
  | .int64ToInt, [.long w] =>
    let i := w.toInt64.toInt
    if h : w = IntArith.int64Word i ∧ (-2^63 ≤ i ∧ i < 2^63) ∧ ¬Source.Model.IntSmall i then
      some ⟨i, i, by rw [h.1], h.2.1, h.2.2, rfl⟩
    else none
  | _, _ => none

private def sizeToInt : Operation where
  rule vs m v m' := BigSizeToInt numbers vs m v m' ∧
    ∃ w : UInt64, vs = [.long w] ∧ mpzMemory m w.toNat = some m'
  unique := by
    rintro _ _ _ _ _ _ ⟨⟨_, _, _, _, rfl, _⟩, w, rfl, a⟩
      ⟨⟨_, _, _, _, rfl, _⟩, w', eq, a'⟩
    cases eq
    exact ⟨rfl, Option.some.inj (a.symm.trans a')⟩
  check _
    | [.long w], m => do
      if h : 2^31 ≤ w.toNat ∧ w.toNat < 2^63 then
        let ⟨m', alloc⟩ ← (mpzMemory m w.toNat).attach
        return ⟨(.pointer m.nextBlock Offset.zero, m'),
          ⟨w, rfl, h.1, h.2, mpzMemory_sound alloc⟩, w, rfl, alloc⟩
      else none
    | _, _ => none

/-- LP64 object.cpp:1937–1981. Narrow signed C results are sign-extended to Vint. -/
private def lowWord (k : OfNatClight.Kind) (signed : Bool) (i : Int) : Value :=
  match k with
  | .uint8 => .int (if signed then i.toInt8.toInt32.toUInt32 else i.toInt8.toUInt8.toUInt32)
  | .uint16 => .int (if signed then i.toInt16.toInt32.toUInt32 else i.toInt16.toUInt16.toUInt32)
  | .uint32 => .int i.toInt32.toUInt32
  | .uint64 | .usize => .long i.toInt64.toUInt64

private def readBig (signed : Bool) (m : Memory.State) (x : Value) : Option Int :=
  if signed then numbers.intOf m x else (numbers.natOf m x).map Int.ofNat

/-- The signedness selects how to read the heap integer. Once that read
succeeds, the target width and signedness determine the returned word. -/
private def narrowBig (k : OfNatClight.Kind) (signed : Bool) : Operation where
  rule vs m v m' := ∃ b o i, vs = [.pointer b o] ∧
    readBig signed m (.pointer b o) = some i ∧ v = lowWord k signed i ∧ m' = m
  unique := by
    rintro _ _ _ _ _ _ ⟨b, o, i, rfl, a, rfl, rfl⟩ ⟨_, _, _, eq, b', rfl, rfl⟩
    cases eq
    cases Option.some.inj (a.symm.trans b')
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer b o], m => do
      let ⟨i, h⟩ ← (readBig signed m (.pointer b o)).attach
      return ⟨(lowWord k signed i, m), b, o, i, rfl, h, rfl, rfl⟩
    | _, _ => none

/-- Both LP64 signed-word wrappers reinterpret the input as an Int64 before
calling lean_int64_to_int (lean.h:2945–2948, 3087–3090). The ordinary Int
builder handles both tagged results and fresh MPZ allocations. -/
private def signedWordToInt : Operation where
  rule vs m v m' := ∃ w : UInt64, vs = [.long w] ∧
    IntArith.Builds numbers m w.toInt64.toInt v m' ∧
    buildInt m w.toInt64.toInt = some (v, m')
  unique := by
    rintro _ _ _ _ _ _ ⟨_, rfl, _, out⟩ ⟨_, eq, _, out'⟩
    cases eq
    exact Prod.mk.inj (Option.some.inj (out.symm.trans out'))
  check _
    | [.long w], m => do
      let ⟨(v, m'), out⟩ ← (buildInt m w.toInt64.toInt).attach
      return ⟨(v, m'), w, rfl, buildInt_sound out, out⟩
    | _, _ => none

/-- lean_big_int_to_nat copies the nonnegative MPZ before consuming its reference
(object.cpp:1762–1767). Build in the released memory, so the count change or free
is visible even when the result fits in a tagged word. -/
private def bigIntToNat : Operation where
  rule vs m v m' := ∃ b n mid, vs = [.pointer b Offset.zero] ∧
    NatAbs.family.Domain .bigIntToNat numbers m vs n ∧
    DecRefRuntimeLayer.Release m b mid ∧ NatArith.Builds numbers mid n v m' ∧
    buildNat mid n = some (v, m')
  unique := by
    rintro _ _ _ _ _ _ ⟨_, _, _, rfl, h, r, _, out⟩ ⟨_, _, _, eq, h', r', _, out'⟩
    cases eq
    cases NatAbs.family.domain_unique h h'
    cases r.functional r'
    exact Prod.mk.inj (Option.some.inj (out.symm.trans out'))
  check fuel
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨i, read⟩ ← (numbers.intOf m (.pointer b o)).attach
        if pos : 0 ≤ i then
          let ⟨mid, released⟩ ← release fuel m b
          let ⟨(v, m'), out⟩ ← (buildNat mid i.toNat).attach
          return ⟨(v, m'), b, i.toNat, mid, by rw [z],
            ⟨.pointer b o, i, rfl, id, read, pos, rfl⟩, released, buildNat_sound out, out⟩
        else none
      else none
    | _, _ => none

def numericOperation (ef : Clight.ExternalFunction) : Option Operation := do
  if ef = WordNatRuntimeLayer.external then return arithmetic .usizeToNat
  if let some c := NatComparison.all.find? (fun c => decide (ef = c.entry.external)) then
    return comparison c
  if let some op := NatArith.family.all.find? (fun op =>
      decide (ef = (NatArith.family.entry op).external)) then return arithmetic op
  if ef = bigSizeToIntEntry.external then return sizeToInt
  if let some op := IntArith.family.all.find? (fun op =>
      decide (ef = (IntArith.family.entry op).external)) then
    return built IntArith.family op (readInt op) buildInt buildInt_sound
  let ctx := LP64ClightContext.context
  if ef = (NatAbs.family.entry .bigIntToNat).external then return bigIntToNat
  let signedWrapper (name : String) := ToClight.externalFunction ctx name
    (ToClight.externalSignature [ScalarClight.uint64Type]
      (RuntimeHeaderClight.objectPointerType ctx) Clight.defaultCallingConvention)
  if ef = signedWrapper "lean_int64_to_int_sint" ∨ ef = signedWrapper "lean_isize_to_int" then
    return signedWordToInt
  if let some k := OfNatClight.Kind.all.find? (fun k =>
      decide (ef = OfNatClight.intBigExternal ctx k)) then return narrowBig k true
  if let some k := OfNatClight.Kind.all.find? (fun k =>
      decide (ef = ToClight.externalFunction ctx k.bigSymbol (ToClight.externalSignature
        [RuntimeHeaderClight.objectPointerType ctx] k.width.type Clight.defaultCallingConvention)))
      then return narrowBig k false
  let op ← NatCall.family.all.find? fun op => decide (ef = (NatCall.family.entry op).external)
  return natCall op

end CertiLean.EndToEnd.Replay
