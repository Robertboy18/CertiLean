/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.ReplayNat
import CertiLean.Runtime.Contract.StringDecEq
import CertiLean.Runtime.Contract.StringByte
import CertiLean.Runtime.Contract.StringByteSize

/-!
# Literal operations for closed replay

Keep the dispatcher for calls it implements. A literal operation specifies a functional
memory transition and provides a partial checker for it. Decimal numerals and numeric
runtime operations use the same allocator as word literals.
-/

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

/-- Decimal replay refines the existing literal-call layer on its actual memory. -/
theorem decimalCall (base : Runtime.Interface) {vs m v m'} (h : decimalNat.rule vs m v m') :
    CstrToNatRuntimeLayer.Call base (LiteralCallExecution.cstrExternal LP64ClightContext.context)
      vs m base.emptyTrace v m' := by
  obtain ⟨b, _, _, n, rfl, _, _, big, rfl, alloc⟩ := h
  exact .mpz n.property big rfl rfl rfl rfl (mpzMemory_sound alloc).2.1

/-- A generated string literal fixes the allocated memory, even at the two machine
size arguments of the external call. -/
theorem stringCall_unique {base : Runtime.Interface} {ef vs m t t' v m' w m''}
    (h : StringModelRuntimeLayer.Call base ef vs m t v m')
    (h' : StringModelRuntimeLayer.Call base ef vs m t' w m'') : v = w ∧ m' = m'' := by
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
  rule vs m v m' := StringModelRuntimeLayer.Call Runtime.Interface.empty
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

private def stringEquality : Operation where
  rule := StringDecEq
  unique := by
    rintro _ _ _ _ _ _ ⟨x, y, s, t, rfl, hs, ht, rfl, rfl⟩
      ⟨x', y', s', t', eq, hs', ht', rfl, rfl⟩
    cases eq
    cases stringRep.functional _ _ _ _ hs hs'
    cases stringRep.functional _ _ _ _ ht ht'
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer a o, .pointer b p], m => do
      if z : o = Offset.zero ∧ p = Offset.zero then
        let ⟨s, hs⟩ ← stringAt m a
        let ⟨t, ht⟩ ← stringAt m b
        return ⟨(.int (if s = t then 1 else 0), m), .pointer a Offset.zero,
          .pointer b Offset.zero, s, t, by rw [z.1, z.2], hs, ht, rfl, rfl⟩
      else none
    | _, _ => none

private def measure (f : String → Nat) : Operation where
  rule := StringMeasure f
  unique := by
    rintro _ _ _ _ _ _ ⟨x, s, rfl, hs, _, rfl, rfl⟩ ⟨y, t, eq, ht, _, rfl, rfl⟩
    cases eq
    cases stringRep.functional _ _ _ _ hs ht
    exact ⟨rfl, rfl⟩
  check _
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨s, hs⟩ ← stringAt m b
        if small : f s < Source.Model.bound then
          return ⟨(.long (taggedWord (f s)), m), _, s, rfl, z.symm ▸ hs, small, rfl, rfl⟩
        else none
      else none
    | _, _ => none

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
          return ⟨(v, m), .pointer b Offset.zero, s, n, by rw [z, pos.1], hs, pos.2, h, rfl⟩
        else none
      else none
    | _, _ => none

open RefCountRuntimeLayer

/-- Lean 4.37 `object.cpp:404-406` frees an exclusive string without a field loop.
Keep every ordinary reference-count transition and add this leaf case. -/
inductive Leaf (m : Memory.State) (b : Block) : Memory.State → Prop
  | ordinary (h : DecRefRuntimeLayer.Release m b m') : Leaf m b m'
  | string (count : DecRef.CountAt m b Offset.zero 1)
      (tag : headerField? m b 24 8 = some (CertiLean.Runtime.SpecialTag.encode .string))
      (freed : m.mallocFree b = some m') : Leaf m b m'

/-- An ordinary transition at an exclusive string frees its block: the string case of the
release cascade (`Cascade.scalar`) is the only one that reads the string tag. -/
private theorem stringFree {m m' : Memory.State} {b : Block}
    (count : DecRef.CountAt m b Offset.zero 1)
    (tag : headerField? m b 24 8 = some (CertiLean.Runtime.SpecialTag.encode .string))
    (old : DecRefRuntimeLayer.Release m b m') : m.mallocFree b = some m' := by
  have read := headerField?_sound tag
  unfold Memory.dereference at read
  cases old with
  | decrement hc above _ =>
    cases DecRef.CountAt.unique hc count
    exact (above (by decide)).elim
  | persistent hc => exact absurd (DecRef.CountAt.unique hc count) (by decide)
  | cold _ _ _ h =>
    cases h with
    | retained hc cold | counted hc cold =>
      cases DecRef.CountAt.unique hc count
      contradiction
    | released _ _ cascade =>
      cases cascade with
      | next release _ =>
        cases release with
        | intro got fit =>
          unfold Memory.dereference at got
          have small : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
          have same := ofNat_inj_of_lt (Nat.lt_of_le_of_lt fit (by rw [small]; decide))
            (by decide) (Value.int.inj (Option.some.inj (got.symm.trans read)))
          rw [same] at fit
          exact absurd fit (by decide)
      | mpz release _ | closure release _ | array release _ =>
        cases release with
        | intro got =>
          unfold Memory.dereference at got
          exact absurd (Value.int.inj (Option.some.inj (got.symm.trans read))) (by decide)
      | scalar release rest =>
        cases release with
        | intro _ _ freed =>
          cases rest
          exact freed

theorem Leaf.unique {m b m' m''} (h : Leaf m b m') (h' : Leaf m b m'') : m' = m'' := by
  cases h with
  | ordinary old =>
    cases h' with
    | ordinary old' => exact old.functional old'
    | string count tag freed' =>
      exact Option.some.inj ((stringFree count tag old).symm.trans freed')
  | string count tag freed =>
    cases h' with
    | ordinary old => exact Option.some.inj (freed.symm.trans (stringFree count tag old))
    | string _ _ freed' => exact Option.some.inj (freed.symm.trans freed')

private def leaf (fuel : Nat) (m : Memory.State) (b : Block) :
    Option {m' // Leaf m b m'} := do
  if h : countAt? m b = some 1 ∧
      headerField? m b 24 8 = some (CertiLean.Runtime.SpecialTag.encode .string) then
    let ⟨m', freed⟩ ← (m.mallocFree b).attach
    return ⟨m', .string (countAt?_sound h.1) h.2 freed⟩
  else
    let ⟨m', old⟩ ← release fuel m b
    return ⟨m', .ordinary old⟩

private def known : Operation where
  rule vs m v m' := ∃ (b : Block) (n : UInt32), vs = [.pointer b Offset.zero, .int n] ∧ v = .undefined ∧
    (if countAt? m b = some 1 then
      ∃ mid, Fields Leaf b 0 n.toNat m mid ∧ ConstructorFree mid b m'
    else DecRefRuntimeLayer.Release m b m')
  unique := by
    rintro _ _ _ _ _ _ ⟨b, n, rfl, rfl, h⟩ ⟨b', n', he, rfl, h'⟩
    cases he
    refine ⟨rfl, ?_⟩
    split at h <;> simp only [*, ↓reduceIte] at h'
    · obtain ⟨_, drops, hf⟩ := h
      obtain ⟨_, drops', hf'⟩ := h'
      cases Fields.unique (drop := Leaf) Leaf.unique drops drops'
      exact hf.functional hf'
    · exact h.functional h'
  check fuel
    | [.pointer b o, .int n], m => do
      if z : o = Offset.zero then
        if h : countAt? m b = some 1 then
          let ⟨mid, hd⟩ ← drops (leaf fuel) b 0 m n.toNat
          let ⟨m', hf⟩ ← free mid b
          return ⟨(.undefined, m'), b, n, by rw [z], rfl, by rw [ite_eq_left h]; exact ⟨mid, hd, hf⟩⟩
        else
          let ⟨m', hr⟩ ← release fuel m b
          return ⟨(.undefined, m'), b, n, by rw [z], rfl, by rw [ite_eq_right h]; exact hr⟩
      else none
    | _, _ => none

private def decrement (tagged : Bool) : Operation where
  rule vs m v m' := v = .undefined ∧ match vs with
    | [.pointer b o] => o = Offset.zero ∧ Leaf m b m'
    | [.long w] => tagged = true ∧ w % 2 = 1 ∧ m' = m
    | _ => False
  unique := by
    rintro vs m _ _ _ _ ⟨rfl, h⟩ ⟨rfl, h'⟩
    refine ⟨rfl, ?_⟩
    split at h <;> simp_all only
    · exact h.2.unique h'.2
  check fuel
    | [.pointer b o], m => do
      if z : o = Offset.zero then
        let ⟨m', h⟩ ← leaf fuel m b
        return ⟨(.undefined, m'), rfl, z, h⟩
      else none
    | [.long w], m =>
      if h : tagged = true ∧ w % 2 = 1 then some ⟨(.undefined, m), rfl, h.1, h.2, rfl⟩
      else none
    | _, _ => none

private def operation (ef : Clight.ExternalFunction) : Option Operation :=
  if ef = knownExternal LP64ClightContext.context then some known
  else if ef = unaryExternal LP64ClightContext.context "lean_dec" then some (decrement true)
  else if ef = unaryExternal LP64ClightContext.context "lean_dec_ref" then some (decrement false)
  else if ef = LiteralCallExecution.stringExternal LP64ClightContext.context then some stringAlloc
  else if ef = stringUtf8ByteSizeEntry.external then some (measure String.utf8ByteSize)
  else if ef = stringLengthEntry.external then some (measure String.length)
  else if ef = stringDecodeCharEntry.external then some (stringRead stringCharRead)
  else if ef = stringGetByteEntry.external then some (stringRead stringByteRead)
  else if ef = stringDecEqEntry.external then some stringEquality
  else if ef = LiteralCallExecution.cstrExternal LP64ClightContext.context then some decimalNat
  else numericOperation ef

/-- The dispatcher with the literal models at their declared Clight signatures. -/
def literalRuntime (p : CheckedProgram) : Runtime.Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall ef vs m t v m' := match operation ef with
    | some op => op.rule vs m v m'
    | none => (dispatcher p).externalCall ef vs m t v m'

/-- Every known-layout release in the original dispatcher is still admitted with
literal support, including the order of all object-field decrements. -/
private theorem knownCall (p : CheckedProgram) {m b n m'} (effect : KnownEffect m b n m') :
    (literalRuntime p).externalCall (knownExternal LP64ClightContext.context)
      [.pointer b Offset.zero, .int n] m () .undefined m' := by
  change known.rule _ _ _ _
  refine ⟨b, n, rfl, rfl, ?_⟩
  rcases effect with ⟨rc, count, shared, release⟩ | ⟨mid, count, drops, free⟩
  · rw [ite_eq_right (fun h => shared (DecRef.CountAt.unique count (countAt?_sound h)))]
    exact release
  · have one : countAt? m b = some 1 := by
      unfold countAt?
      rw [count]
      rfl
    rw [ite_eq_left one]
    refine ⟨mid, ?_, free⟩
    suffices ∀ {i k m m'}, KnownDrops b i k m m' → Fields Leaf b i k m m' from this drops
    intro i k m m' h
    induction h with
    | done => exact .done
    | scalar read odd _ ih => exact .scalar read odd ih
    | heap read dec _ ih => exact .heap read (.ordinary dec) ih

private theorem releaseOfCall (p : CheckedProgram) {base : Runtime.Interface}
    {ef vs m v m'} {t : base.Trace} (release : ReleaseExternal ef)
    (call : RefCountRuntimeLayer.Call base ef vs m t v m') :
    (literalRuntime p).externalCall ef vs m () v m' := by
  cases call with
  | taggedDec odd => exact ⟨rfl, rfl, odd, rfl⟩
  | heapDec eq h =>
    rcases eq with rfl | rfl <;> exact ⟨rfl, rfl, Leaf.ordinary h⟩
  | heapDecKnownShared count shared h => exact knownCall p (.inl ⟨_, count, shared, h⟩)
  | heapDecKnownExclusive count drops free => exact knownCall p (.inr ⟨_, count, drops, free⟩)
  | heapInc eq _ | heapIncN eq _ =>
    rcases eq with rfl | rfl <;> simp [ReleaseExternal, unaryExternal, countedExternal,
      knownExternal, ToClight.externalFunction_eq] at release
  | _ => simp [ReleaseExternal, unaryExternal, countedExternal, knownExternal,
      ToClight.externalFunction_eq] at release

/-- Adding literal leaves preserves all dispatcher releases. A replayed step
cannot choose a different outcome for a call that the dispatcher already modeled. -/
theorem releaseCall {p : CheckedProgram} {ef vs m v m'} {t : Unit} (release : ReleaseExternal ef)
    (call : (dispatcher p).externalCall ef vs m t v m') :
    (literalRuntime p).externalCall ef vs m t v m' := by
  cases t
  exact releaseOfCall p release (refCountCall_of_dispatcher_release release call)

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

end CertiLean.EndToEnd.Replay
