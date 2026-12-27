/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRange
public import CertiLean.Contract.IntArith
public import CertiLean.Contract.MallocGhost
public import CertiLean.Contract.Nat.Abs
public import CertiLean.Contract.Nat.Arith
public import CertiLean.Contract.Nat.Call
public import CertiLean.Contract.ReplayHeap
public import CertiLean.Program.Ground.NameHash
public import CertiLean.Runtime.Header.Inline.OfNatDefinitions
public import CertiLean.Simulation.Concrete.WordNat

/-!
# Numeric contracts in checked Clight executions

The contract registry specifies the number and effect of each slow path. Replay additionally
needs a unique final memory. Use one deterministic implementation of the abstract MPZ allocator
and prove that it meets `Contract.Allocates`. The payload layout is private to the model.
-/

@[expose] public section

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

/-- When `mpzMemory m i` gives `m'`, the pointer to `m.nextBlock` at offset zero and `m'` are an
`Allocates numbers` outcome for `i` from `m`. -/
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

/-- When `buildNat m n` gives `(v, m')`, the outcome meets `NatArith.Builds numbers m n v m'`. -/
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
  | .shiftLeft, [a, b] =>
    if h : a = 0 ∨ b < 2^32 ∧ b ≤ fuel then some ⟨h.imp_right And.left⟩ else none
  | .pow, [a,b] =>
    if h : a ≤ 1 ∨ b < 2^32 ∧ (a.log2 + 1) * b ≤ fuel then
      some ⟨h.imp_right And.left⟩
    else none
  | .gcd, [_,_] | .log2, [_] | .pred, [_] => some ⟨trivial⟩
  | .powMod, [_,e,m] => if h : 0 < m ∧ e < 2^32 then some ⟨h⟩ else none
  | _, _ => none

/-- A zero input shifts to zero even outside the bounded shift range.
Produce constant results directly for zero shifts and powers of zero or one,
including exponents too large for the ordinary power branch. -/
private def callValue (op : Source.Model.NatCallOp) (ns : List Nat) :
    {n : Nat // n = op.apply ns} :=
  match op, ns with
  | .shiftLeft, [0, b] => ⟨0, (Nat.zero_shiftLeft b).symm⟩
  | .pow, [0, b] =>
    if h : b = 0 then ⟨1, by subst b; rfl⟩ else ⟨0, (Nat.zero_pow (Nat.pos_of_ne_zero h)).symm⟩
  | .pow, [1, b] => ⟨1, (Nat.one_pow b).symm⟩
  | op, ns => ⟨op.apply ns, rfl⟩

private def readCall (op : Source.Model.NatCallOp) : ReadDomain NatCall.family op :=
  fun fuel vs m => do
    let ⟨ns, h⟩ ← arguments m vs
    let ⟨valid⟩ ← guardCall fuel op ns
    let value := callValue op ns
    return ⟨value.val, ns, h, valid, value.property⟩

/-- The replay operation of the slow natural arithmetic path `op` (`NatArith.family`), with results
built by `buildNat`. Its check declines a call that returns an argument (`lean_nat_big_mod` of a
heap number by the tagged zero). -/
@[no_expose] def arithmetic (op : NatArith.Slow) : Operation :=
  built NatArith.family op (readArith op) buildNat buildNat_sound

/-- The replay operation of the natural runtime call `op` (`NatCall.family`), with results built by
`buildNat`. Its check accepts a power, and a shift of a nonzero number, only within the fuel bound
(`guardCall`). -/
@[no_expose] def natCall (op : Source.Model.NatCallOp) : Operation :=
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

/-- Build the signed integer as a tagged word or a fresh MPZ allocation. -/
@[no_expose] def buildInt (m : Memory.State) (i : Int) : Option (Value × Memory.State) := do
  if Source.Model.IntSmall i then return (.long (taggedWord (Source.Model.intPayload i)), m)
  return (.pointer m.nextBlock Offset.zero, ← mpzMemory m i)

/-- When `buildInt m i` gives `(v, m')`, the outcome meets `IntArith.Builds numbers m i v m'`. -/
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

/-- A pure two-word operation has one result and leaves the entire heap unchanged.
The argument pattern excludes all non-word Clight values. -/
private def binaryWord (op : UInt64 → UInt64 → UInt64) : Operation where
  rule vs m v m' := ∃ x y, vs = [.long x, .long y] ∧ v = .long (op x y) ∧ m' = m
  unique := by
    -- The two input words determine the output word and the final memory.
    rintro _ _ _ _ _ _ ⟨_, _, rfl, rfl, rfl⟩ ⟨_, _, eq, rfl, rfl⟩
    cases eq
    exact ⟨rfl, rfl⟩
  check _
    | [.long x, .long y], m => some ⟨(.long (op x y), m), x, y, rfl, rfl, rfl⟩
    | _, _ => none

/-- Signed arithmetic uses the same deterministic allocator as naturals. -/
@[no_expose] def intArithmetic (op : IntArith.Slow) : Operation :=
  built IntArith.family op (readInt op) buildInt buildInt_sound

/-- The replay operation for the numeric external function `ef`, or `none` when `ef` is not one
of the numeric entries tried here: the word-to-`Nat` conversion, the comparisons of
`NatComparison.all`, the slow paths of `NatArith.family` and `IntArith.family`, the size-to-`Int`
and big `Int`-to-`Nat` conversions, `lean_uint64_mix_hash`, the signed word-to-`Int` wrappers, the
narrowing conversions of big numbers, and the calls of `NatCall.family`. -/
@[no_expose] def numericOperation (ef : Clight.ExternalFunction) : Option Operation := do
  if ef = WordNatRuntimeLayer.external then return arithmetic .usizeToNat
  if let some c := NatComparison.all.find? (fun c => decide (ef = c.entry.external)) then
    return comparison c
  if let some op := NatArith.family.all.find? (fun op =>
      decide (ef = (NatArith.family.entry op).external)) then return arithmetic op
  if ef = bigSizeToIntEntry.external then return sizeToInt
  if let some op := IntArith.family.all.find? (fun op =>
      decide (ef = (IntArith.family.entry op).external)) then
    return intArithmetic op
  let ctx := LP64ClightContext.context
  if ef = (NatAbs.family.entry .bigIntToNat).external then return bigIntToNat
  -- The same lean.h step as the stored hash of a ground Name, at its exact LP64 signature.
  if ef = ToClight.externalFunction ctx "lean_uint64_mix_hash"
      (ToClight.externalSignature [ScalarClight.uint64Type, ScalarClight.uint64Type]
        ScalarClight.uint64Type Clight.defaultCallingConvention) then
    return binaryWord ToClight.mixHash64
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

/-- The argument decoder follows any successful semantic read of the word list. -/
private theorem arguments_complete {m vs ns}
    (h : List.Forall₂ (fun v n => numbers.natOf m v = some n) vs ns) :
    arguments m vs = some ⟨ns, h⟩ := by
  induction h with
  | nil => rfl
  | cons read _ ih =>
    rw [arguments, Option.attach_eq_some _ ⟨_, read⟩]
    simp only [bind, Option.bind, ih]
    rfl

/-- Each domain guard has a finite checking budget. The size bounds for
shifts and powers restrict the evaluator, not the arithmetic relation. -/
private theorem guardCall_complete {op : Source.Model.NatCallOp} {ns}
    (h : op.Guard ns) : ∃ bound, ∀ n ≥ bound, guardCall n op ns = some ⟨h⟩ := by
  unfold Source.Model.NatCallOp.Guard at h
  split at h
  · rename_i a b _
    refine ⟨b, fun n large => ?_⟩
    simp only [guardCall, dite_eq_left (show a = 0 ∨ b < 2^32 ∧ b ≤ n from
      h.imp_right fun small => ⟨small, large⟩)]
  · rename_i a b _
    refine ⟨(a.log2 + 1) * b, fun n large => ?_⟩
    simp only [guardCall, dite_eq_left (show a ≤ 1 ∨ b < 2^32 ∧ (a.log2 + 1) * b ≤ n from
      h.imp_right fun small => ⟨small, large⟩)]
  · exact ⟨0, fun _ _ => rfl⟩
  · exact ⟨0, fun _ _ => rfl⟩
  · exact ⟨0, fun _ _ => by rw [guardCall, dite_eq_left h]⟩
  · exact ⟨0, fun _ _ => rfl⟩
  · contradiction

/-- Every domain witness fixes the decoded result at all sufficiently large budgets. -/
private theorem readCall_complete {op : Source.Model.NatCallOp} {vs m n}
    (h : NatCall.family.Domain op numbers m vs n) :
    ∃ bound, ∀ fuel ≥ bound, readCall op fuel vs m = some ⟨n, h⟩ := by
  obtain ⟨ns, reads, guard, rfl⟩ := id h
  obtain ⟨bound, ok⟩ := guardCall_complete guard
  refine ⟨bound, fun fuel large => ?_⟩
  simp only [readCall, arguments_complete reads, Option.bind_eq_bind, Option.bind_some, ok fuel large]
  exact congrArg some (Subtype.ext (callValue op ns).property)

/-- A represented number is either tagged or a pointer. A call outside the
two-tagged fast path must therefore match a pointer branch of `slow`. -/
private theorem slow_complete {x y : Value} (heap : ¬(IsTaggedWord x ∧ IsTaggedWord y))
    (hx : IsTaggedWord x ∨ ∃ b o, x = .pointer b o)
    (hy : IsTaggedWord y ∨ ∃ b o, y = .pointer b o) :
    slow x y = some ⟨heap⟩ := by
  rcases hx with tagged | ⟨b, o, rfl⟩
  · rcases hy with tagged' | ⟨b, o, rfl⟩
    · exact (heap ⟨tagged, tagged'⟩).elim
    · cases x <;> rfl
  · rfl

/-- Every successful natural decoder reads a tagged word or an MPZ pointer. -/
private theorem natOf_shape {g : MpzGhost} {m : Memory.State} {x : Value} {a : Nat}
    (read : g.natOf m x = some a) :
    IsTaggedWord x ∨ ∃ b o, x = .pointer b o := by
  cases x <;> simp only [MpzGhost.natOf] at read <;> try contradiction
  · split at read
    · exact .inl (by assumption)
    · contradiction
  · exact .inr ⟨_, _, rfl⟩

/-- Natural arithmetic reads all inputs in its contract domain. The guards
are the contract's own conditions and none of these operations needs fuel. -/
private theorem readArith_complete {op : NatArith.Slow} {vs m n}
    (h : NatArith.family.Domain op numbers m vs n) (fuel : Nat) :
    readArith op fuel vs m = some ⟨n, h⟩ := by
  cases op with
  | big f =>
    obtain ⟨x, y, a, b, rfl, heap, hx, hy, valid, rfl⟩ := id h
    simp only [readArith, slow_complete heap (natOf_shape hx) (natOf_shape hy),
      Option.bind_eq_bind, Option.bind_some, Option.attach_eq_some _ ⟨_, hx⟩,
      Option.attach_eq_some _ ⟨_, hy⟩, dite_eq_left valid]
    rfl
  | usizeToNat =>
    obtain ⟨w, rfl, large, rfl⟩ := id h
    simp only [readArith, dite_eq_left large]
  | overflowMul =>
    obtain ⟨x, y, rfl, smallX, smallY, large, rfl⟩ := id h
    simp only [readArith, dite_eq_left (And.intro smallX (And.intro smallY large))]

/-- Integer decoding permits only tagged words and MPZ pointers. -/
private theorem intOf_shape {g : MpzGhost} {m : Memory.State} {x : Value} {a : Int}
    (read : g.intOf m x = some a) :
    IsTaggedWord x ∨ ∃ b o, x = .pointer b o := by
  cases x <;> simp only [MpzGhost.intOf] at read <;> try contradiction
  · split at read
    · rename_i tagged
      exact .inl tagged.1
    · contradiction
  · exact .inr ⟨_, _, rfl⟩

/-- Every integer slow path decodes its contract inputs without consuming fuel.
The signed range in the conversion contract makes the word round trip exact. -/
private theorem readInt_complete {op : IntArith.Slow} {vs m n}
    (h : IntArith.family.Domain op numbers m vs n) (fuel : Nat) :
    readInt op fuel vs m = some ⟨n, h⟩ := by
  cases op with
  | big f =>
    obtain ⟨x, y, a, b, rfl, heap, hx, hy, rfl⟩ := id h
    simp only [readInt, slow_complete heap (intOf_shape hx) (intOf_shape hy),
      Option.bind_eq_bind, Option.bind_some, Option.attach_eq_some _ ⟨_, hx⟩,
      Option.attach_eq_some _ ⟨_, hy⟩]
    rfl
  | neg =>
    obtain ⟨x, a, rfl, heap, hx, rfl⟩ := id h
    obtain ⟨b, o, rfl⟩ := (intOf_shape hx).resolve_left heap
    simp only [readInt, Option.attach_eq_some _ ⟨_, hx⟩]
    rfl
  | int64ToInt =>
    obtain ⟨v, rfl, fit, large, rfl⟩ := id h
    have word : IntArith.int64Word n = (Int64.ofInt n).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [IntArith.int64Word, Int64.ofInt]
      omega
    have signed : (IntArith.int64Word n).toInt64.toInt = n := by
      rw [word]
      exact Int64.toInt_ofInt_of_le fit.1 fit.2
    simp only [readInt, signed, fit, large, not_false_eq_true, and_self, ↓reduceDIte]

/-- Replay eventually reconstructs both the exact value and the final memory. -/
def Operation.Complete (op : Operation) : Prop :=
  ∀ {vs m v m'} (h : op.rule vs m v m'), ∃ bound, ∀ fuel ≥ bound,
    op.check fuel vs m = some ⟨(v, m'), h⟩

/-- The deterministic allocator fixes the output once the reader has decoded the inputs. -/
private theorem built_complete {S K : Type} {family : Family S K} {op : S}
    {read : ReadDomain family op}
    {build : Memory.State → K → Option (Value × Memory.State)}
    {sound : ∀ {m n v m'}, build m n = some (v,m') → family.Returns numbers m .built n v m'}
    (reader : ∀ {vs m n} (h : family.Domain op numbers m vs n),
      ∃ bound, ∀ fuel ≥ bound, read fuel vs m = some ⟨n,h⟩)
    (fresh : ∀ {vs m v m'}, (built family op read build sound).rule vs m v m' →
      family.effect op vs = .built) :
    (built family op read build sound).Complete := by
  intro vs m v m' step
  have effect := fresh step
  obtain ⟨n, domain, _, out⟩ := id step
  obtain ⟨bound, ok⟩ := reader domain
  refine ⟨bound, fun fuel large => ?_⟩
  simp only [built]
  split
  · simp only [ok fuel large, bind, Option.bind, Option.attach_eq_some _ ⟨_, out⟩]
    rfl
  · contradiction

/-- Every legal guarded natural call can be replayed with enough fuel. -/
theorem natCall_complete (op : Source.Model.NatCallOp) : (natCall op).Complete :=
  built_complete readCall_complete (fun _ => rfl)

/-- Retaining a pointer preserves the allocation frontier. A fresh result is
either a word or occupies a block beyond that frontier. -/
private theorem fresh_not_retained {m x v m' i w} {P Q : Prop}
    (h : Retains numbers m x v m')
    (fresh : (P ∧ v = .long w ∧ m' = m) ∨ (Q ∧ Allocates numbers m i v m')) : False := by
  obtain ⟨rfl, ⟨b, rfl, _, _, inc⟩, _⟩ := h
  rcases fresh with ⟨_, bad, _⟩ | ⟨_, alloc⟩
  · contradiction
  have same : m'.nextBlock = m.nextBlock := by
    rcases inc with stored | ⟨_, rfl⟩
    · exact Memory.State.nextBlock_store stored
    · rfl
  have valid := alloc.2.1.freshBlockValid
  change m.nextBlock.toNat < m'.nextBlock.toNat at valid
  rw [same] at valid
  exact Nat.lt_irrefl _ valid

/-- Natural arithmetic replay is complete for its deterministic allocation rule. -/
theorem arithmetic_complete (op : NatArith.Slow) : (arithmetic op).Complete := by
  apply built_complete (fun h => ⟨0, fun fuel _ => readArith_complete h fuel⟩)
  rintro vs m v m' ⟨n, _, ret, out⟩
  change NatArith.Returns numbers m (op.effect vs) n v m' at ret
  change op.effect vs = .built
  cases kind : op.effect vs with
  | built => rfl
  | retained x =>
    rw [kind] at ret
    exact (fresh_not_retained ret.2 (buildNat_sound out)).elim
  | consumed x =>
    unfold NatArith.Slow.effect at kind
    split at kind <;> try contradiction
    unfold NatArith.effect at kind
    split at kind <;> try contradiction
    unfold Contract.Effect.remainder at kind
    repeat' first | contradiction | split at kind

/-- Signed arithmetic replay is complete for its deterministic allocation rule. -/
theorem intArithmetic_complete (op : IntArith.Slow) : (intArithmetic op).Complete := by
  apply built_complete (fun h => ⟨0, fun fuel _ => readInt_complete h fuel⟩)
  rintro vs m v m' ⟨n, _, ret, out⟩
  change IntArith.Returns numbers m (op.effect vs) n v m' at ret
  change op.effect vs = .built
  cases kind : op.effect vs with
  | built => rfl
  | retained x =>
    rw [kind] at ret
    exact (fresh_not_retained ret.2 (buildInt_sound out)).elim
  | consumed x =>
    unfold IntArith.Slow.effect at kind
    split at kind <;> try contradiction
    unfold IntArith.effect at kind
    split at kind <;> try contradiction
    all_goals unfold Contract.Effect.remainder at kind
    all_goals repeat' first | contradiction | split at kind

/-- A comparison uses the same two possible object shapes for either number domain. -/
private theorem number_shape {d : NumberDomain} {m x i}
    (read : d.read numbers m x = some i) :
    IsTaggedWord x ∨ ∃ b o, x = .pointer b o := by
  cases d with
  | int => exact intOf_shape read
  | nat =>
    obtain ⟨n, h, _⟩ := Option.map_eq_some_iff.mp read
    exact natOf_shape h

/-- Both comparison operands are recoverable from their semantic reads. -/
private theorem comparison_complete (c : NatComparison) : (comparison c).Complete := by
  rintro _ m _ _ ⟨x, y, a, b, rfl, heap, ha, hb, rfl, rfl⟩
  refine ⟨0, fun _ _ => ?_⟩
  simp only [comparison, slow_complete heap (number_shape ha) (number_shape hb),
    Option.attach_eq_some _ ⟨_, ha⟩, Option.attach_eq_some _ ⟨_, hb⟩, bind, Option.bind]
  rfl

/-- The size conversion has a fixed pointer and concrete allocation. -/
private theorem sizeToInt_complete : sizeToInt.Complete := by
  rintro _ m _ _ ⟨⟨w, rfl, lo, hi, rfl, _⟩, _, eq, alloc⟩
  cases eq
  refine ⟨0, fun _ _ => ?_⟩
  simp only [sizeToInt, dite_eq_left (And.intro lo hi), Option.attach_eq_some _ ⟨_, alloc⟩]
  rfl

/-- Narrowing preserves the heap and reads exactly the signed or unsigned payload. -/
private theorem narrowBig_complete (k signed) : (narrowBig k signed).Complete := by
  rintro _ m _ _ ⟨b, o, i, rfl, read, rfl, rfl⟩
  refine ⟨0, fun _ _ => ?_⟩
  simp only [narrowBig, Option.attach_eq_some _ ⟨_, read⟩]
  rfl

/-- Both signed wrappers replay the same build of the sign-interpreted word. -/
private theorem signedWordToInt_complete : signedWordToInt.Complete := by
  rintro _ m _ _ ⟨w, rfl, _, out⟩
  refine ⟨0, fun _ _ => ?_⟩
  simp only [signedWordToInt, Option.attach_eq_some _ ⟨_, out⟩]
  rfl

/-- Pure word operations need no heap work. -/
private theorem binaryWord_complete (f) : (binaryWord f).Complete := by
  rintro _ m _ _ ⟨x, y, rfl, rfl, rfl⟩
  exact ⟨0, fun _ _ => rfl⟩

/-- The consumed integer's release is the only recursive step in the conversion. -/
private theorem bigIntToNat_complete
    (drop : ∀ {m m' b} (h : DecRefRuntimeLayer.Release m b m'),
      ∃ bound, ∀ n ≥ bound, release n m b = some ⟨m', h⟩) : bigIntToNat.Complete := by
  rintro _ m _ _ ⟨b, n, mid, rfl, ⟨_, i, eq, _, read, pos, rfl⟩, freed, _, out⟩
  cases eq
  obtain ⟨bound, ok⟩ := drop freed
  refine ⟨bound, fun n large => ?_⟩
  simp only [bigIntToNat, dite_true, Option.attach_eq_some _ ⟨_, read⟩, bind, Option.bind,
    dite_eq_left pos, ok n large, Option.attach_eq_some _ ⟨_, out⟩]
  rfl

/-- Numeric dispatch preserves completeness. Release is supplied by the
reference-count layer so the executable reader stays independent of that proof. -/
theorem numericOperation_complete_of_release
    (drop : ∀ {m m' b} (h : DecRefRuntimeLayer.Release m b m'),
      ∃ bound, ∀ n ≥ bound, release n m b = some ⟨m', h⟩)
    {ef op} (found : numericOperation ef = some op) : op.Complete := by
  unfold numericOperation at found
  simp only [pure, Pure.pure, bind, Option.bind] at found
  repeat' first
    | contradiction
    | (cases found; first
        | exact arithmetic_complete _
        | exact comparison_complete _
        | exact sizeToInt_complete
        | exact intArithmetic_complete _
        | exact bigIntToNat_complete drop
        | exact binaryWord_complete _
        | exact signedWordToInt_complete
        | exact narrowBig_complete _ _
        | exact natCall_complete _)
    | split at found

end CertiLean.EndToEnd.Replay
