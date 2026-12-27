/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.CanonicalAnswer
public import CertiLean.Contract.Exact.Counts
public import CertiLean.Source.Claim.FreshBytes

import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.UInt.BasicAux
import all Init.Meta.Defs
import all Init.Prelude

/-! # Runtime calls for fresh strings and UTF-8 byte arrays

A call reads a text from its argument or computes it, and returns one new object with it (`answer`). The
contract asks for this object in a new block and for no change to an earlier one (`Returned`). It does not say
which block the object gets or which other blocks the C++ code allocates and frees for the bytes of the text.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.FreshBytes

open CertiLean.EmitC CertiLean.Source.Claim
open CertiLean.Source.Model (Answer FreshBytesOp)

/-- The borrowed reads of Lean 4.37.0 object.cpp:2301–2311. On LP64 the
boxed UInt32 at field zero is immediate. The tail is field one. -/
def Walk (m : Memory.State) : List Char → Value → Prop
  | [], v => v = .long (taggedWord 0)
  | c :: cs, v => ∃ b tail, v = .pointer b Offset.zero ∧
      m.load .int64 b 8 = some (.long (taggedWord c.toNat)) ∧
      m.load .int64 b 16 = some tail ∧ Walk m cs tail

/-- The text read or computed before any reference is consumed. A witness
for decode supplies precisely the valid bytes required by the unchecked call.
Encode requires the unmarked string header (m_other = 0), excluding strings
marked linear by lean.h:1461–1479. Decode uses only size and element loads.
This read relation alone checks neither the scalar-array header nor capacity.
Even with a persistent count an empty read need not describe a valid C object. -/
def Read : FreshBytesOp → Memory.State → Value → String → Prop
  | .decimal, _, v, t => ∃ n : UInt64, v = .long n ∧ t = USize.repr n.toUSize
  | .encode, m, v, t => stringObjectRep.holds m t v
  | .decode, m, v, t => byteArrayRep.holds m t.toByteArray.data.toList v
  | .chars, m, v, t => ∃ cs, Walk m cs v ∧ t = String.ofList cs

def Drop (enabled : Bool) (v : Value) (m out : Memory.State) : Prop :=
  if enabled then DecrementWord m v out else out = m

/-- The new object of a call: the bytes of the text for the encoding (`lean_alloc_sarray` with exactly
their number), and the text itself for the others. Only the array has no terminating zero. -/
def answer : FreshBytesOp → String → Answer
  | .encode, t => .bytes t.toByteArray.data.toList.length t.toByteArray.data.toList
  | .decimal, t | .decode, t | .chars, t => .text t

/-- Lean 4.37.0 object.cpp:2605 (decimal), 2175 (encode), 2164 (decode)
and 2301 (list), using the string allocator at 2118. The list is dropped once
its characters are buffered. The two UTF-8 conversions drop their argument
after copying. The decimal word requires no count operation. -/
def Call (op : FreshBytesOp) (ghost : MpzGhost) (args : List Value) (m : Memory.State) (r : Value)
    (out : Memory.State) : Prop :=
  ∃ v t mid made, args = [v] ∧ Read op m v t ∧
    stringDataOffset + (t.utf8ByteSize + 1) < UInt64.size ∧
    Drop (op == .chars) v m mid ∧ Returned ghost args (answer op t) mid r made ∧
    Drop op.afterDrop v made out

def entry (op : FreshBytesOp) : Entry where
  spec := ⟨op.symbol, [if op = .decimal then ScalarClight.sizeType LP64ClightContext.context
    else RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule := Call op

/-! ## The new object -/

/-- An array of the bytes of a text fits wherever its string does. -/
theorem answer_fits {op : FreshBytesOp} {t : String}
    (fits : stringDataOffset + (t.utf8ByteSize + 1) < UInt64.size) : (answer op t).Fits := by
  cases op with
  | encode =>
    refine ⟨Nat.le_refl _, ?_⟩
    rw [Array.length_toList, ByteArray.size_data, String.size_toByteArray]
    unfold stringDataOffset at fits
    omega
  | _ => exact fits

/-- The source step allocates the same object. -/
theorem answer_run (op : FreshBytesOp) (t : String) (args : List CertiLean.Runtime.Value)
    (s : CertiLean.Runtime.State) : (answer op t).run args s = s.allocate (op.object t) := by
  cases op <;> rfl

/-! ## The memory fixes what a call reads and releases -/

theorem Walk.unique {m : Memory.State} {cs ds : List Char} {v : Value} (first : Walk m cs v)
    (second : Walk m ds v) : cs = ds := by
  induction cs generalizing ds v with
  | nil =>
    cases ds with
    | nil => rfl
    | cons =>
      obtain ⟨_, _, rfl, -⟩ := second
      cases first
  | cons c cs ih =>
    obtain ⟨b, tail, rfl, char, next, rest⟩ := first
    cases ds with
    | nil => cases second
    | cons d ds =>
      obtain ⟨b', tail', same, char', next', rest'⟩ := second
      cases same
      have small (c : Char) : c.toNat < Source.Model.bound := by
        have : c.val.toNat < 2 ^ 32 := c.val.toNat_lt
        have bound : Source.Model.bound = 2 ^ 63 := rfl
        show c.val.toNat < _
        omega
      have words := taggedWord_injective (small c) (small d)
        (Value.long.inj (Option.some.inj (char.symm.trans char')))
      obtain rfl := Option.some.inj (next.symm.trans next')
      rw [Char.toNat_inj.mp words, ih rest rest']

theorem Read.unique {m : Memory.State} {op : FreshBytesOp} {v : Value} {t t' : String}
    (first : Read op m v t) (second : Read op m v t') : t = t' := by
  cases op with
  | decimal =>
    obtain ⟨n, rfl, rfl⟩ := first
    obtain ⟨n', same, rfl⟩ := second
    cases same
    rfl
  | encode => exact stringObjectRep.functional _ _ _ _ first second
  | decode =>
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp
      (byteArrayRep.functional _ _ _ _ first second)))
  | chars =>
    obtain ⟨cs, walk, rfl⟩ := first
    obtain ⟨cs', walk', rfl⟩ := second
    rw [walk.unique walk']

theorem Drop.functional {m out out' : Memory.State} {enabled : Bool} {v : Value}
    (first : Drop enabled v m out) (second : Drop enabled v m out') : out = out' := by
  cases enabled with
  | false =>
    have first : out = m := by simpa [Drop] using first
    have second : out' = m := by simpa [Drop] using second
    exact first.trans second.symm
  | true =>
    have first : DecrementWord m v out := by simpa [Drop] using first
    have second : DecrementWord m v out' := by simpa [Drop] using second
    exact first.functional second

/-! ## Calls of the contract -/

/-- The family admits a decimal call in every memory, including at zero. -/
theorem decimal (ghost : MpzGhost) (m : Memory.State) (n : UInt64)
    (fits : stringDataOffset + ((USize.repr n.toUSize).utf8ByteSize + 1) < UInt64.size) :
    ∃ r out, Call .decimal ghost [.long n] m r out := by
  obtain ⟨_, _, -, returned⟩ := Returned.printed (ghost := ghost) (args := [.long n]) m _ fits
  exact ⟨_, _, _, _, m, _, rfl, ⟨n, rfl, rfl⟩, fits, rfl, returned, rfl⟩

theorem emptyList (ghost : MpzGhost) (m : Memory.State) :
    ∃ r out, Call .chars ghost [.long (taggedWord 0)] m r out := by
  have fits : stringDataOffset + ((String.ofList []).utf8ByteSize + 1) < UInt64.size := by decide
  obtain ⟨_, _, -, returned⟩ :=
    Returned.printed (ghost := ghost) (args := [.long (taggedWord 0)]) m _ fits
  exact ⟨_, _, _, _, m, _, rfl, ⟨[], rfl, rfl⟩, fits,
    .inl ⟨_, rfl, taggedWord_mod_two 0, rfl⟩, returned, rfl⟩

/-- Allocation preserves the zero count of a persistent input. -/
private theorem persistentDrop {m out : Memory.State} {b : Block}
    (live : m.validBlock b) (zero : DecRef.CountAt m b Offset.zero 0)
    (keeps : m.PreservesExistingBlocks out) :
    DecrementWord out (.pointer b Offset.zero) out := by
  refine .inr ⟨b, rfl, .persistent ?_⟩
  unfold DecRef.CountAt
  rw [← (keeps.agrees b live).load]
  exact zero

/-- A persistent LP64 object with a zero count and the given remaining fields. -/
private def sample (header : UInt32) (fields : List UInt64) (bytes : List UInt8) : Memory.State :=
  let cells := Memory.encode .int32 (.int 0) ++ Memory.encode .int32 (.int header) ++
    fields.flatMap (fun w => Memory.encode .int64 (.long w)) ++ Memory.injectBytes bytes
  let (m, b) := Memory.empty.allocate 0 cells.length
  (m.storeBytes b 0 cells).getD Memory.empty

/-- Every row admits a successful call, at every ghost. The conversions use the string "A" and
its one-byte encoding. The list input is a cons with the same character. -/
theorem exists_call (op : FreshBytesOp) (ghost : MpzGhost) :
    ∃ v m r out, Call op ghost [v] m r out := by
  have fits : stringDataOffset + ("A".utf8ByteSize + 1) < UInt64.size := by decide
  have printed (v : Value) (m : Memory.State) := Returned.printed (ghost := ghost) (args := [v]) m _ fits
  cases op with
  | decimal => exact ⟨_, _, decimal ghost Memory.empty 0 (by decide)⟩
  | chars =>
    let m := sample (setHeaderTagOther 0 1 2) [taggedWord 65, taggedWord 0] []
    obtain ⟨_, _, -, returned⟩ := printed (.pointer .one Offset.zero) m
    exact ⟨.pointer .one Offset.zero, m, _, _, _, "A", m, _, rfl,
      ⟨['A'], ⟨.one, .long (taggedWord 0), rfl, rfl, rfl, rfl⟩, rfl⟩, fits,
      .inr ⟨.one, rfl, .persistent rfl⟩, returned, rfl⟩
  | encode =>
    let m := sample stringHeaderWord [2, 2, 1] [65, 0]
    have read : stringRep.holds m "A" (.pointer .one Offset.zero) :=
      ⟨.one, rfl, fits, rfl, rfl, ⟨2, rfl, by decide⟩, rfl, rfl, rfl⟩
    obtain ⟨out, made⟩ := ByteWrite.reserve m (xs := "A".toByteArray.data.toList) (Nat.le_refl _) (by decide)
    exact ⟨_, m, _, out, _, "A", m, out, rfl, stringRep_object read, fits, rfl, .reserved made,
      persistentDrop (m := m) (by unfold Memory.State.validBlock; decide) rfl made.old⟩
  | decode =>
    let m := sample (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1) [1, 1] [65]
    have read : byteArrayRep.holds m "A".toByteArray.data.toList (.pointer .one Offset.zero) := by
      refine ⟨.one, rfl, by decide, rfl, ?_⟩
      intro i x h
      change ([65] : List UInt8)[i]? = some x at h
      cases i with
      | zero => cases h; rfl
      | succ => simp at h
    obtain ⟨_, out, -, returned⟩ := printed (.pointer .one Offset.zero) m
    exact ⟨_, m, _, out, _, "A", m, out, rfl, read, fits, rfl, returned,
      persistentDrop (m := m) (by unfold Memory.State.validBlock; decide) rfl returned.kept⟩

attribute [contract_family FreshBytesOp.all exists_call FreshBytesOp.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.FreshBytes
