/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CstrToNat
public import CertiLean.Contract.Platform
public import CertiLean.Contract.String.Append
public import CertiLean.Contract.String.Byte
public import CertiLean.Contract.String.ByteSize
public import CertiLean.Contract.String.DecEq
public import CertiLean.Contract.String.Memcmp
public import CertiLean.Contract.String.Push
public import CertiLean.EndToEnd.ReplayArray
public import CertiLean.EndToEnd.ReplayName
public import CertiLean.EndToEnd.ReplayNat

import all CertiLean.EndToEnd.ReplayArray
import all CertiLean.EndToEnd.ReplayArrayList
import all CertiLean.EndToEnd.ReplayNat

/-!
# Literal operations for closed replay

Keep the dispatcher for calls it implements. A literal operation specifies a functional
memory transition and provides a partial checker for it. Decimal numerals and numeric
runtime operations use the same allocator as word literals.
-/

public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC
open CertiLean.Source.Claim

private def readBytes (m : Memory.State) (b : Block) (start : Int) (n : Nat) :
    Option { bytes : List UInt8 // m.loadBytes b start n = some (Memory.injectBytes bytes) } := do
  let ⟨cells, h⟩ ← (m.loadBytes b start n).attach
  let ⟨bytes, hb⟩ ← (Memory.projectBytes cells).attach
  return ⟨bytes, (Memory.eq_injectBytes_of_projectBytes hb) ▸ h⟩

private def literal (m : Memory.State) (b : Block) (n : Nat) :
    Option { text // LiteralStringArgumentMemory m (.pointer b Offset.zero) text } := do
  let ⟨bytes, read⟩ ← readBytes m b 0 (n + 1)
  let text ← String.fromUTF8? ⟨bytes.dropLast.toArray⟩
  if valid : b.toNat < m.nextBlock.toNat then
    if h : bytes = Global.generatedStringBytes text ∧ n + 1 = bytes.length then
      return ⟨text, b, rfl, valid, by
        unfold Global.GeneratedStringReadback Global.BytesReadback
        rw [← h.1, ← h.2]
        exact read⟩
    else none
  else none

/-- Find the terminating NUL. The budget bounds only the search. -/
private def terminator (m : Memory.State) (b : Block) (i : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match m.load .int8Unsigned b i with
    | some (.int w) => if w = 0 then some i else terminator m b (i + 1) fuel
    | _ => none

private theorem terminator_unique {m b i fuel fuel' n n'}
    (h : terminator m b i fuel = some n) (h' : terminator m b i fuel' = some n') : n = n' := by
  induction fuel generalizing i fuel' with
  | zero => contradiction
  | succ fuel ih =>
    cases fuel' with
    | zero => contradiction
    | succ fuel' =>
      rw [terminator] at h h'
      split at h <;> simp only [*] at h'
      · split at h <;> simp only [*, ↓reduceIte] at h'
        · exact Option.some.inj h'
        · exact ih h h'
      · contradiction

/-- Accept only the canonical decimal string emitted by Lean. -/
private def decimal (m : Memory.State) (b : Block) (size : Nat) :
    Option { n : Nat // LiteralStringArgumentMemory m (.pointer b Offset.zero) (toString n) } := do
  let ⟨text, h⟩ ← literal m b size
  -- The kernel can reduce the digit fold. The equality below rejects any
  -- nondigit, leading zero, or other noncanonical input.
  let n := text.toList.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  if eq : text = toString n then return ⟨n, eq ▸ h⟩ else none

/--
The literal operation of `lean_cstr_to_nat` on a big numeral. Its rule takes a pointer to
offset 0 of a block holding a generated string literal that is Lean's decimal text of a natural
`n` at least the small-`Nat` bound, and returns a pointer to the fresh block `m.nextBlock` with the
memory `mpzMemory m n`. The checker looks for the terminating NUL within `fuel` bytes and
rejects other text and smaller numerals.
-/
def decimalNat : Operation where
  rule vs m v m' := ∃ b size fuel n, vs = [.pointer b Offset.zero] ∧
    terminator m b 0 fuel = some size ∧ decimal m b size = some n ∧
    Source.Model.bound ≤ n.val ∧ v = .pointer m.nextBlock Offset.zero ∧
    mpzMemory m n.val = some m'
  unique := by
    rintro _ _ _ _ _ _ ⟨b, size, _, n, rfl, find, read, _, rfl, alloc⟩
      ⟨b', size', _, n', eq, find', read', _, rfl, alloc'⟩
    cases eq
    cases terminator_unique find find'
    cases Option.some.inj (read.symm.trans read')
    exact ⟨rfl, Option.some.inj (alloc.symm.trans alloc')⟩
  check fuel
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨size, find⟩ ← (terminator m b 0 fuel).attach
        let ⟨n, read⟩ ← (decimal m b size).attach
        if big : Source.Model.bound ≤ n.val then
          let ⟨m', alloc⟩ ← (mpzMemory m n.val).attach
          return ⟨(.pointer m.nextBlock Offset.zero, m'), b, size, fuel, n, by rw [z],
            find, read, big, rfl, alloc⟩
        else none
      else none
    | _, _ => none

/-- Decimal replay is an outcome of the contract of `lean_cstr_to_nat`. -/
theorem decimalCall {vs m v m'} (h : decimalNat.rule vs m v m') : cstrToNatEntry.rule numbers vs m v m' := by
  obtain ⟨b, _, _, n, rfl, _, _, big, rfl, alloc⟩ := h
  exact ⟨n, _, rfl, n.property, .inr ⟨big, mpzMemory_sound alloc⟩⟩

/-- A generated string literal fixes the allocated memory, even at the two machine
size arguments of the external call. -/
theorem stringCall_unique {base : Runtime.Interface} {ef vs m t t' v m' w m''}
    (h : StringRuntimeLayer.Call base ef vs m t v m')
    (h' : StringRuntimeLayer.Call base ef vs m t' w m'') : v = w ∧ m' = m'' := by
  cases h with
  | @string _ _ b _ _ s _ args alloc =>
    cases h' with
    | @string _ _ _ _ _ t _ args' alloc' =>
      have hs := (stringAllocationMemory_stores alloc).1
      have ht := (stringAllocationMemory_stores alloc').1
      have ls := CertiLean.Runtime.String.length_le_utf8ByteSize s
      have lt := CertiLean.Runtime.String.length_le_utf8ByteSize t
      have bytes := congrArg UInt64.toNat (Value.long.inj
        (args.byteValue_eq.symm.trans args'.byteValue_eq))
      have chars := congrArg UInt64.toNat (Value.long.inj
        (args.lengthValue_eq.symm.trans args'.lengthValue_eq))
      rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at bytes chars
      rw [bytes, chars] at alloc
      exact ⟨rfl, Option.some.inj (alloc.symm.trans alloc')⟩

private def stringAlloc : Operation where
  rule vs m v m' := StringRuntimeLayer.Call Runtime.Interface.empty
    (LiteralCallExecution.stringExternal LP64ClightContext.context) vs m () v m'
  unique := stringCall_unique
  check _
    | [.pointer b o, .long bytes, .long chars], m => do
      if z : o = Offset.zero then
        let ⟨s, h⟩ ← literal m b bytes.toNat
        if args : bytes = UInt64.ofNat s.utf8ByteSize ∧ chars = UInt64.ofNat s.length then
          let ⟨m', ha⟩ ← (stringAllocationMemory m b 0 s.utf8ByteSize s.length).attach
          return ⟨(.pointer m.nextBlock Offset.zero, m'), by
            subst o
            exact .string h ⟨congrArg _ args.1, congrArg _ args.2⟩ ha⟩
        else none
      else none
    | _, _ => none

/-- Decode the string from the actual object and verify every field of its representation. -/
private def stringAt (m : Memory.State) (b : Block) :
    Option { text // stringRep.holds m text (.pointer b Offset.zero) } := do
  let ⟨.long size, hs⟩ ← (m.load .int64 b 8).attach | none
  let ⟨bytes, data⟩ ← readBytes m b stringDataOffset (size.toNat - 1)
  let s ← String.fromUTF8? ⟨bytes.toArray⟩
  let ⟨.int header, hh⟩ ← (m.load .int32 b 4).attach | none
  let ⟨.long capacity, hc⟩ ← (m.load .int64 b 16).attach | none
  let ⟨.long length, hl⟩ ← (m.load .int64 b 24).attach | none
  let ⟨.int zero, hz⟩ ← (m.load .int8Unsigned b (stringDataOffset + s.utf8ByteSize : Nat)).attach
    | none
  if h : stringDataOffset + (s.utf8ByteSize + 1) < UInt64.size ∧ header = stringHeaderWord ∧
      size = UInt64.ofNat (s.utf8ByteSize + 1) ∧ s.utf8ByteSize + 1 ≤ capacity.toNat ∧
      length = UInt64.ofNat s.length ∧ size.toNat - 1 = s.utf8ByteSize ∧
      bytes = s.toUTF8.data.toList ∧ zero = 0 then
    return ⟨s, by
      obtain ⟨fit, hhead, hsize, hcap, hlen, n, hb, hzero⟩ := h
      rw [n, hb] at data
      exact ⟨b, rfl, fit, hhead ▸ hh, hsize ▸ hs, ⟨capacity, hc, hcap⟩, hlen ▸ hl, data,
        hzero ▸ hz⟩⟩
  else none

/-- Copy from a checked source object into fresh storage and drop one source
reference. Check that the fresh object represents the expected payload in the
memory *after* the drop, including when the source was shared. -/
private def convert {A B : Type} [DecidableEq B] (src : MemRep A) (dst : MemRep B)
    (read : (m : Memory.State) → (b : Block) → Option { x // src.holds m x (.pointer b Offset.zero) })
    (inspect : (m : Memory.State) → (b : Block) → Option { y // dst.holds m y (.pointer b Offset.zero) })
    (step : Memory.State → Block → A → Option (B × Memory.State)) : Operation where
  rule vs m v m' := ∃ b x y mid, vs = [.pointer b Offset.zero] ∧
    src.holds m x (.pointer b Offset.zero) ∧ step m b x = some (y, mid) ∧
    DecRefRuntimeLayer.Release mid b m' ∧ v = .pointer m.nextBlock Offset.zero ∧ dst.holds m' y v
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,rfl,h,s,r,rfl,_⟩ ⟨_,_,_,_,args,h',s',r',rfl,_⟩
    cases args
    cases src.functional _ _ _ _ h h'
    cases s.symm.trans s'
    exact ⟨rfl, r.functional r'⟩
  check fuel
    | [.pointer b o], m => do
      if zero : o = Offset.zero then
        let ⟨x, hx⟩ ← read m b
        let ⟨(y, mid), copied⟩ ← (step m b x).attach
        let ⟨out, drop⟩ ← release fuel mid b
        let ⟨z, hz⟩ ← inspect out m.nextBlock
        if same : z = y then
          return ⟨(.pointer m.nextBlock Offset.zero, out), b, x, y, mid, by rw [zero],
            hx, copied, drop, rfl, same ▸ hz⟩
        else none
      else none
    | _, _ => none

/-- lean_string_to_utf8 copies exactly the payload, excluding the terminator. -/
private def toUTF8 : Operation :=
  convert stringRep byteArrayRep stringAt ByteBuffer.byteArrayAt fun m _ s => do
    let bytes := s.toUTF8.data.toList
    return (bytes, ← ByteBuffer.build m bytes.length bytes)

/-- Only valid byte sequences are admitted to lean_string_from_utf8_unchecked.
The string allocator copies bytes from the original block and adds the NUL. -/
private def fromUTF8 : Operation :=
  convert byteArrayRep stringRep ByteBuffer.readOnlyBytesAt stringAt fun m b bytes => do
    let s ← String.fromUTF8? ⟨bytes.toArray⟩
    guard (s.toUTF8.data.toList = bytes)
    return (s, ← stringAllocationMemory m b arrayDataOffset bytes.length s.length)

private def convertExternal (name : String) :=
  let ctx := LP64ClightContext.context
  let obj := RuntimeHeaderClight.objectPointerType ctx
  ToClight.externalFunction ctx name
    (ToClight.externalSignature [obj] obj Clight.defaultCallingConvention)

private def stringEquality : Operation where
  rule := StringDecEq
  unique := by
    rintro _ _ _ _ _ _ ⟨x, y, s, t, rfl, hs, ht, rfl, rfl⟩
      ⟨x', y', s', t', eq, hs', ht', rfl, rfl⟩
    cases eq
    cases stringObjectRep.functional _ _ _ _ hs hs'
    cases stringObjectRep.functional _ _ _ _ ht ht'
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer a o, .pointer b p], m => do
      if z : o = Offset.zero ∧ p = Offset.zero then
        let ⟨s, hs⟩ ← stringAt m a
        let ⟨t, ht⟩ ← stringAt m b
        return ⟨(.int (if s = t then 1 else 0), m), .pointer a Offset.zero,
          .pointer b Offset.zero, s, t, by rw [z.1, z.2],
          stringRep_object hs, stringRep_object ht, rfl, rfl⟩
      else none
    | _, _ => none

/-- Two borrowed strings uniquely determine the input bytes. The transition also
receives the blocks for operations such as append that consume their left input. -/
private abbrev StringStep := Block → Block → String → String → List Value →
  Memory.State → Option (Value × Memory.State)

private def stringPair (step : StringStep) : Operation where
  rule vs m v m' := ∃ a b s t rest,
    vs = .pointer a Offset.zero :: .pointer b Offset.zero :: rest ∧
    stringRep.holds m s (.pointer a Offset.zero) ∧ stringRep.holds m t (.pointer b Offset.zero) ∧
    step a b s t rest m = some (v, m')
  unique := by
    rintro _ _ _ _ _ _ ⟨a,b,s,t,xs,rfl,hs,ht,h⟩ ⟨_,_,_,_,_,eq,hs',ht',h'⟩
    cases eq
    cases stringRep.functional _ _ _ _ hs hs'
    cases stringRep.functional _ _ _ _ ht ht'
    exact Prod.mk.inj (Option.some.inj (h.symm.trans h'))
  check _
    | .pointer a o :: .pointer b p :: rest, m => do
      if z : o = Offset.zero ∧ p = Offset.zero then
        let ⟨s, hs⟩ ← stringAt m a
        let ⟨t, ht⟩ ← stringAt m b
        let ⟨(v, m'), h⟩ ← (step a b s t rest m).attach
        return ⟨(v, m'), a, b, s, t, rest, by rw [z.1, z.2], hs, ht, h⟩
      else none
    | _, _ => none

private def stringCmp (encode : Ordering → UInt32) (slice : Bool) : StringStep :=
  fun _ _ s t args m => do
    let x := s.toUTF8.data.toList
    let y := t.toUTF8.data.toList
    if slice then
      let [.long l, .long r, .long n] := args | none
      let i := l.toNat / 2
      let j := r.toNat / 2
      let k := n.toNat / 2
      guard (l = taggedWord i ∧ r = taggedWord j ∧ n = taggedWord k ∧
        i + k ≤ x.length ∧ j + k ≤ y.length)
      return (.int (encode (compare ((x.drop i).take k) ((y.drop j).take k))), m)
    else
      guard args.isEmpty
      return (.int (encode (compare x y)), m)

/-- Lean 4.37's lean_copy_string_nonlinear for an unmarked string. The original
payload includes its NUL. Allocation preserves the old logical lengths until
the suffix is written. Reject overflow of both mk_capacity and the allocation. -/
private def copyString (m : Memory.State) (a : Block) (s : String) (capacity : Nat) :
    Option Memory.State := do
  guard (stringDataOffset + capacity < UInt64.size)
  let size := s.utf8ByteSize + 1
  let dst := m.nextBlock
  let cells ← m.loadBytes a stringDataOffset size
  let mem ← m.malloc (stringDataOffset + capacity : Nat)
  let mem ← mem.store .int32 dst 0 (.int Word32.one)
  let mem ← mem.store .int32 dst 4 (.int stringHeaderWord)
  let mem ← mem.store .int64 dst 8 (.long (UInt64.ofNat size))
  let mem ← mem.store .int64 dst 16 (.long (UInt64.ofNat capacity))
  let mem ← mem.store .int64 dst 24 (.long (UInt64.ofNat s.length))
  mem.storeBytes dst stringDataOffset cells

/-- A copy consumes one reference to the old string. The suffix operation
is the existing in-place contract on the fresh, exclusive block. -/
private def SharedAppend (m : Memory.State) (a b : Block) (s t : String)
    (out : Value × Memory.State) : Prop :=
  ∃ copied ready,
    copyString m a s (2 * (s.utf8ByteSize + t.utf8ByteSize + 1)) = some copied ∧
    DecRefRuntimeLayer.Release copied a ready ∧
    StringAppendInPlace [.pointer m.nextBlock Offset.zero, .pointer b Offset.zero]
      ready out.1 out.2 ∧ stringRep.holds out.2 (s ++ t) out.1

/-- Specialize the representation theorem to the two strings checked after
release. This also covers an alias between the original and the suffix. -/
private theorem copiedResult {m out : Memory.State} {a b : Block} {s t : String} {v : Value}
    (left : stringRep.holds m s (.pointer a Offset.zero))
    (right : stringRep.holds m t (.pointer b Offset.zero))
    (call : StringAppendInPlace [.pointer a Offset.zero, .pointer b Offset.zero] m v out) :
    stringRep.holds out (s ++ t) v := by
  obtain ⟨_, _, _, _, eq, _, l, r, _, result, _⟩ := call.result_rep
  cases eq
  cases stringRep.functional _ _ _ _ left l
  cases stringRep.functional _ _ _ _ right r
  exact result

/-- The nonexclusive path uses the ordinary release checker. Counts zero
and above one in the single-threaded range need no recursive release fuel.
Recheck both objects after release before invoking the in-place rule. -/
private def sharedAppend (m : Memory.State) (a b : Block) (s t : String) :
    Option { out // SharedAppend m a b s t out } := do
  let dst := m.nextBlock
  let needed := s.utf8ByteSize + t.utf8ByteSize + 1
  let ⟨copied, copy⟩ ← (copyString m a s (2 * needed)).attach
  let ⟨ready, drop⟩ ← release 0 copied a
  let ⟨x, hx⟩ ← stringAt ready dst
  let ⟨y, hy⟩ ← stringAt ready b
  let ⟨.long cap, capacity⟩ ← (ready.load .int64 dst 16).attach | none
  if h : x = s ∧ y = t ∧ dst ≠ b ∧ ready.load .int32 dst 0 = some (.int Word32.one) ∧
      needed ≤ cap.toNat ∧ stringDataOffset + needed < UInt64.size then
    let ⟨out, write⟩ ← (stringAppendMemory ready dst b s.utf8ByteSize t.utf8ByteSize
      (s.length + t.length)).attach
    return ⟨(.pointer dst Offset.zero, out), by
      obtain ⟨rfl, rfl, neq, rc, room, fit⟩ := h
      have call : StringAppendInPlace [.pointer dst Offset.zero, .pointer b Offset.zero]
          ready (.pointer dst Offset.zero) out :=
        ⟨dst, b, x, y, cap, rfl, neq, hx, hy, rc, capacity, room, fit,
          by simpa only [String.length_append] using write, rfl⟩
      exact ⟨copied, ready, copy, drop, call, copiedResult hx hy call⟩⟩
  else none

/-- Shared inputs are copied before appending. On exclusive growth the capacity is the old capacity
plus the required size. Copy the original bytes including NUL before freeing the block. -/
private def appendString : StringStep := fun a b s t args m => do
  guard args.isEmpty
  let .int rc ← m.load .int32 a 0 | none
  if rc ≠ Word32.one then
    guard (rc.toNat < 2 ^ 31 ∧ a.toNat < m.nextBlock.toNat ∧ b.toNat < m.nextBlock.toNat)
    return (← sharedAppend m a b s t).val
  guard (a ≠ b)
  let .long cap ← m.load .int64 a 16 | none
  let size := s.utf8ByteSize + 1
  let needed := size + t.utf8ByteSize
  let mut dst := a
  let mut mem := m
  if cap.toNat < needed then
    let capacity := cap.toNat + needed
    guard (stringDataOffset + capacity < UInt64.size)
    dst := m.nextBlock
    let cells ← m.loadBytes a stringDataOffset size
    mem ← m.malloc (stringDataOffset + capacity : Nat)
    mem ← mem.store .int32 dst 0 (.int Word32.one)
    mem ← mem.store .int32 dst 4 (.int stringHeaderWord)
    mem ← mem.store .int64 dst 16 (.long (UInt64.ofNat capacity))
    mem ← mem.storeBytes dst stringDataOffset cells
    mem ← mem.mallocFree a
  let out ← stringAppendMemory mem dst b s.utf8ByteSize t.utf8ByteSize (s.length + t.length)
  return (.pointer dst Offset.zero, out)

/-- Require a scalar that round-trips through Char, excluding surrogates and
out-of-range words. The contract proves the resulting string for both the
in-place and growth paths. -/
def stringPush : Operation where
  rule := StringPush
  unique := StringPush.det
  check _
    | [.pointer b o, .int w], m => do
      let c := Char.ofNat w.toNat
      let ⟨.long cap, space⟩ ← (m.load .int64 b 16).attach | none
      if ok : o = Offset.zero ∧ w = c.val ∧ m.load .int32 b 0 = some (.int Word32.one) ∧
          stringDataOffset + cap.toNat < UInt64.size then
        let ⟨s, hs⟩ ← stringAt m b
        let ⟨(dst, out), h⟩ ← (stringPushMemory m b s c cap).attach
        return ⟨(.pointer dst Offset.zero, out), b, s, c, cap, dst, by rw [ok.1, ok.2.1],
          hs, ok.2.2.1, space, ok.2.2.2, h, rfl⟩
      else none
    | _, _ => none

/-- Byte offset of the first occurrence, or the end offset when absent.
Counting bytes of the prefix keeps the model reducible in the kernel. -/
private def positionByte (s : String) (c : Char) : Nat :=
  (String.ofList (s.toList.takeWhile (· != c))).utf8ByteSize

/-- Model the UTF-8 byte offset returned by the string search external.
The entry owns the string, so the transition also consumes one reference. -/
private def positionOf : Operation where
  rule vs m v out := ∃ (b : Block) (s : String) (c : Char),
    vs = [.pointer b Offset.zero, .int c.val] ∧
    stringRep.holds m s (.pointer b Offset.zero) ∧
    positionByte s c < Source.Model.bound ∧
    v = .long (taggedWord (positionByte s c)) ∧
    DecRefRuntimeLayer.Release m b out
  unique := by
    rintro _ _ _ _ _ _ ⟨a, s, c, rfl, hs, _, rfl, h⟩ ⟨b, t, d, eq, ht, _, rfl, h'⟩
    cases c
    cases d
    cases eq
    cases stringRep.functional _ _ _ _ hs ht
    exact ⟨rfl, h.functional h'⟩
  check _
    | [.pointer b o, .int w], m => do
      let c := Char.ofNat w.toNat
      let ⟨s, hs⟩ ← stringAt m b
      let pos := positionByte s c
      if ok : o = Offset.zero ∧ w = c.val ∧ pos < Source.Model.bound then
        let ⟨out, drop⟩ ← release 2 m b
        return ⟨(.long (taggedWord pos), out), b, s, c, by rw [ok.1, ok.2.1],
          hs, ok.2.2, rfl, drop⟩
      else none
    | _, _ => none

private def stringCharExternal (name : String) :=
  let ptr := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  ToClight.externalFunction LP64ClightContext.context name
    (ToClight.externalSignature [ptr, ScalarClight.uint32Type] ptr Clight.defaultCallingConvention)

private def stringComparisonExternal (name : String) (arity : Nat) :=
  ToClight.externalFunction LP64ClightContext.context name
    (ToClight.externalSignature
      (List.replicate arity (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
      ScalarClight.uint8Type Clight.defaultCallingConvention)

private def measure (f : String → Nat) : Operation where
  rule := StringMeasure f
  unique := by
    rintro _ _ _ _ _ _ ⟨x, s, rfl, hs, _, rfl, rfl⟩ ⟨y, t, eq, ht, _, rfl, rfl⟩
    cases eq
    cases stringObjectRep.functional _ _ _ _ hs ht
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨s, hs⟩ ← stringAt m b
        if small : f s < Source.Model.bound then
          return ⟨(.long (taggedWord (f s)), m), _, s, rfl, z.symm ▸ stringRep_object hs,
            small, rfl, rfl⟩
        else none
      else none
    | _, _ => none

/-- Lean 4.37 uses MurmurHash64A with seed 11 for strings and slices
(`runtime/hash.cpp`, `runtime/object.cpp`). The LP64 target loads little-endian words. -/
private def hashBytes (bytes : List UInt8) : UInt64 :=
  let m : UInt64 := 0xc6a4a7935bd1e995
  let mix (x : UInt64) := x ^^^ (x >>> 47)
  let word (xs : List UInt8) := xs.foldr (fun x (n : UInt64) => x.toUInt64 ||| (n <<< 8)) (0 : UInt64)
  let rec loop (h : UInt64) : List UInt8 → UInt64
    | a::b::c::d::e::f::g::i::xs =>
      let k := mix (word [a,b,c,d,e,f,g,i] * m) * m
      loop ((h ^^^ k) * m) xs
    | [] => h
    | tail => (h ^^^ word tail) * m
  let seed := 11 ^^^ (UInt64.ofNat bytes.length * m)
  mix (mix (loop seed bytes) * m)

/-- The byte offsets of a slice are tagged scalar objects in fields 1 and 2.
The enclosing string's terminating NUL is excluded, embedded NULs are data. -/
private def hashInput (slice : Bool) (m : Memory.State) (b : Block) : Option (List UInt8) := do
  if !slice then
    let ⟨s, _⟩ ← stringAt m b
    return s.toUTF8.data.toList
  guard (m.load .int32 b 4 = some (.int (packedConstructorHeader 0 3 32)))
  let .pointer base off ← m.load .int64 b 8 | none
  let .long lo ← m.load .int64 b 16 | none
  let .long hi ← m.load .int64 b 24 | none
  let start := lo.toNat / 2
  let stop := hi.toNat / 2
  let ⟨s, _⟩ ← stringAt m base
  guard (off = Offset.zero ∧ lo = taggedWord start ∧ hi = taggedWord stop ∧
    start ≤ stop ∧ stop ≤ s.utf8ByteSize)
  return (s.toUTF8.data.toList.drop start).take (stop - start)

private def stringHash (slice : Bool) : Operation where
  rule vs m v m' := ∃ b bytes, vs = [.pointer b Offset.zero] ∧
    hashInput slice m b = some bytes ∧ v = .long (hashBytes bytes) ∧ m' = m
  unique := by
    rintro _ _ _ _ _ _ ⟨_, _, rfl, read, rfl, rfl⟩ ⟨_, _, eq, read', rfl, rfl⟩
    cases eq
    cases read.symm.trans read'
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨bytes, read⟩ ← (hashInput slice m b).attach
        return ⟨(.long (hashBytes bytes), m), b, bytes, by rw [z], read, rfl, rfl⟩
      else none
    | _, _ => none

private def hashExternal (name : String) :=
  ToClight.externalFunction LP64ClightContext.context name
    (ToClight.externalSignature [RuntimeHeaderClight.objectPointerType LP64ClightContext.context]
      ScalarClight.uint64Type Clight.defaultCallingConvention)

private def stringRead (read : String → Nat → Option Value) : Operation where
  rule := StringRead read
  unique := StringRead.det
  check _
    | [.pointer b o, .long w], m => do
      if z : o = Offset.zero then
        let ⟨s, hs⟩ ← stringAt m b
        let n := w.toNat / 2
        if pos : w = taggedWord n ∧ n < Source.Model.bound then
          let ⟨v, h⟩ ← (read s n).attach
          return ⟨(v, m), .pointer b Offset.zero, s, n, by rw [z, pos.1],
            stringRep_object hs, pos.2, h, rfl⟩
        else none
      else none
    | _, _ => none

open RefCountRuntimeLayer

/-- Lean 4.37 `object.cpp:404-406` frees an exclusive string without a field loop, with the size
that it computes from the capacity (`sized`).
Keep every ordinary reference-count transition and add this leaf case. -/
inductive Leaf (m : Memory.State) (b : Block) : Memory.State → Prop
  | ordinary (h : DecRefRuntimeLayer.Release m b m') : Leaf m b m'
  | string (count : DecRef.CountAt m b Offset.zero 1)
      (tag : headerField? m b 24 8 = some (CertiLean.Runtime.SpecialTag.encode .string))
      (sized : SizedBlock .string m b) (freed : m.mallocFree b = some m') : Leaf m b m'

/-- The dispatcher now covers scalar releases directly. -/
theorem Leaf.release {m b m'} (h : Leaf m b m') : DecRefRuntimeLayer.Release m b m' := by
  cases h with
  | ordinary old => exact old
  | string count tag sized freed =>
    exact .cold count (by decide) (by decide) (.released count (by decide)
      (.scalar (.intro (.inl rfl) (headerField?_sound tag) sized freed) .done))

/-- Both leaf cases follow the dispatcher’s release relation, which fixes the final memory. -/
theorem Leaf.unique {m b m' m''} (h : Leaf m b m') (h' : Leaf m b m'') : m' = m'' :=
  h.release.functional h'.release

/-- The runtime returns the target word size in bits as a tagged Nat. The LP64
model fixes the target, independently of the host running the checker. The unit
argument is boxed zero. This call leaves memory unchanged. -/
private def platformBits : Operation where
  rule := PlatformBits
  unique := by
    rintro _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  check _ vs m := do
    if unit : vs = [.long (taggedWord 0)] then
      return ⟨platformBitsModel RuntimeLimits.lean64.wordBytes m, unit, rfl, rfl⟩
    else none

/-- Replay a target query only on boxed unit, preserving the symbolic platform flag. -/
private def platformFlag (q : Source.Model.PlatformFlag) : Operation where
  rule := Flag.Call q
  unique := by
    rintro _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  check _ vs m := do
    if unit : vs = [.long (taggedWord 0)] then
      return ⟨Flag.model q.value m, unit ▸ Flag.model_call q m⟩
    else none

private def nonNumericOperation (ef : Clight.ExternalFunction) : Option Operation :=
  if ef = LiteralCallExecution.stringExternal LP64ClightContext.context then some stringAlloc
  else if ef = stringUtf8ByteSizeEntry.external then some (measure String.utf8ByteSize)
  else if ef = stringLengthEntry.external then some (measure String.length)
  else if ef = stringDecodeCharEntry.external then some (stringRead stringCharRead)
  else if ef = stringGetByteEntry.external then some (stringRead stringByteRead)
  else if ef = stringNextFastEntry.external then some (stringRead stringNextFastRead)
  else if ef = stringAtEndEntry.external then some (stringRead stringAtEndRead)
  else if ef = convertExternal "lean_string_to_utf8" then some toUTF8
  else if ef = convertExternal "lean_string_from_utf8_unchecked" then some fromUTF8
  else if ef = hashExternal "lean_byte_array_hash" then
    some (byteRead fun xs args => if args.isEmpty then some (.long (hashBytes xs)) else none)
  else if ef = hashExternal "lean_string_hash" then some (stringHash false)
  else if ef = hashExternal "lean_slice_hash" then some (stringHash true)
  else if ef = stringDecEqEntry.external then some stringEquality
  else if ef = stringComparisonExternal "lean_name_eq" 2 then
    some (nameEquality fun m b => (stringAt m b).map Subtype.val)
  else if ef = LiteralCallExecution.cstrExternal LP64ClightContext.context then some decimalNat
  else if ef = stringAppendEntry.external then some (stringPair appendString)
  else if ef = stringComparisonExternal "lean_string_dec_lt" 2 then
    some (stringPair (stringCmp ltCode false))
  else if ef = stringComparisonExternal "lean_string_compare" 2 then
    some (stringPair (stringCmp orderingCode false))
  else if ef = stringComparisonExternal "lean_string_memcmp" 5 then
    some (stringPair (stringCmp eqCode true))
  else if ef = stringComparisonExternal "lean_string_memcmp_lt" 5 then
    some (stringPair (stringCmp ltCode true))
  else if ef = stringComparisonExternal "lean_string_memcmp_compare" 5 then
    some (stringPair (stringCmp orderingCode true))
  else if ef = stringCharExternal "lean_string_push" then some stringPush
  else if ef = stringCharExternal "lean_string_posof" then some positionOf
  else if ef = platformBitsEntry.external then some platformBits
  else wideBoxOperation ef <|> arrayOperation ef <|>
    (Source.Model.PlatformFlag.all.find? fun q => decide (ef = (Flag.entry q).external)).map
      platformFlag

/-- Select a replay operation, giving nonnumeric signatures priority. -/
def operation (ef : Clight.ExternalFunction) : Option Operation :=
  nonNumericOperation ef <|> numericOperation ef

/-- The dispatcher with the literal models at their declared Clight signatures. -/
@[expose] def literalRuntime (p : CheckedProgram) : Runtime.Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall ef vs m t v m' := match operation ef with
    | some op => op.rule vs m v m'
    | none => (dispatcher p).externalCall ef vs m t v m'

/-- All release calls use the dispatcher, including releases under literal replay. -/
theorem releaseCall {p : CheckedProgram} {ef vs m v m'} {t : Unit} (release : ReleaseExternal ef)
    (call : (dispatcher p).externalCall ef vs m t v m') :
    (literalRuntime p).externalCall ef vs m t v m' := by
  rcases release with rfl | rfl | rfl <;> exact call

/--
The handler of `literalRuntime p`: a call whose external function has a literal operation is
answered by that operation's checker with the budget `fuel`, every other call by the heap
handler `heap p fuel` of the dispatcher.
-/
def literals (p : CheckedProgram) (fuel : Nat) : Handler (literalRuntime p) := fun ef vs m => do
  match h : operation ef with
  | some op =>
    let ⟨out, call⟩ ← op.check fuel vs m
    return ⟨out, by
      refine ⟨⟨(), ?_⟩, ?_⟩
      · simpa only [literalRuntime, h] using call
      · intro _ v m' other
        exact op.unique (by simpa only [literalRuntime, h] using other) call⟩
  | none =>
    let ⟨out, effect⟩ ← heap p fuel ef vs m
    return ⟨out, by
      refine ⟨?_, ?_⟩
      · obtain ⟨t,call⟩ := effect.call
        exact ⟨t, by simpa only [literalRuntime, h] using call⟩
      · intro t v m' other
        exact effect.unique (t := t) (by simpa only [literalRuntime, h] using other)⟩

/-- A call outside the literal table inherits the heap checker's certificate. -/
theorem literals_of_heap {p : CheckedProgram} {fuel ef vs m}
    (ordinary : operation ef = none) (ok : (heap p fuel ef vs m).isSome = true) :
    (literals p fuel ef vs m).isSome = true := by
  obtain ⟨out, found⟩ := Option.isSome_iff_exists.mp ok
  rw [literals]
  split <;> rename_i eq <;> rw [ordinary] at eq <;> cases eq
  rw [found]
  rfl

/-- The literal table selects either a numeric operation or the ordinary
heap handler here. Check the priority of the actual table before admitting
a numeric signature, since the same name could otherwise be shadowed. -/
def numericOrHeap (ef : Clight.ExternalFunction) : Bool :=
  (nonNumericOperation ef).isNone

/-- Lift the numeric and ordinary completeness proofs through literal dispatch.
The proof of the ordinary branch is only required when no numeric row applies. -/
theorem literals_complete_of_numeric {p : CheckedProgram} {ef vs m t v m'}
    (selected : numericOrHeap ef = true)
    (numeric : ∀ op, numericOperation ef = some op → op.Complete)
    (ordinary : numericOperation ef = none → (dispatcher p).externalCall ef vs m t v m' →
      ∃ bound, ∀ n ≥ bound, (heap p n ef vs m).isSome = true)
    (call : (literalRuntime p).externalCall ef vs m t v m') :
    ∃ bound, ∀ n ≥ bound, (literals p n ef vs m).isSome = true := by
  have eq : operation ef = numericOperation ef := by
    have absent : nonNumericOperation ef = none := Option.isNone_iff_eq_none.mp selected
    rw [operation, absent]
    rfl
  cases found : numericOperation ef with
  | none =>
    have missing := eq.trans found
    obtain ⟨bound, ok⟩ := ordinary found (by simpa only [literalRuntime, missing] using call)
    exact ⟨bound, fun n large => literals_of_heap missing (ok n large)⟩
  | some op =>
    have hit := eq.trans found
    have rule : op.rule vs m v m' := by simpa only [literalRuntime, hit] using call
    obtain ⟨bound, ok⟩ := numeric op found rule
    refine ⟨bound, fun n large => ?_⟩
    rw [literals]
    split <;> rename_i h <;> rw [hit] at h <;> cases h
    rw [ok n large]
    rfl

end CertiLean.EndToEnd.Replay
