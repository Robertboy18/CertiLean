/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.FreshArray
import CertiLean.Contract.Panic
import CertiLean.Contract.PrintBuffer
import CertiLean.Source.Claim.FreshBytes

/-! # Runtime calls for fresh strings and UTF-8 byte arrays -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.FreshBytes

open CertiLean.EmitC CertiLean.Source.Claim
open CertiLean.Source.Model (FreshBytesOp)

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

/-- The string case uses a private buffer for the computed bytes. Its block is
released before returning. Only the array case omits the terminating zero. -/
def Make (op : FreshBytesOp) (t : String) (m : Memory.State) (r : Value)
    (out : Memory.State) : Prop :=
  if op = .encode then
    r = .pointer m.nextBlock Offset.zero ∧ array m t.toByteArray.data.toList = some out
  else PrintBuffer.run m t = some (r, out)

/-- Lean 4.37.0 object.cpp:2605 (decimal), 2175 (encode), 2164 (decode)
and 2301 (list), using the string allocator at 2118. The list is dropped once
its characters are buffered. The two UTF-8 conversions drop their argument
after copying. The decimal word requires no count operation. -/
def Call (op : FreshBytesOp) (args : List Value) (m : Memory.State) (r : Value)
    (out : Memory.State) : Prop :=
  ∃ v t mid made, args = [v] ∧ Read op m v t ∧
    stringDataOffset + (t.utf8ByteSize + 1) < UInt64.size ∧
    Drop (op == .chars) v m mid ∧ Make op t mid r made ∧ Drop op.afterDrop v made out

def entry (op : FreshBytesOp) : Entry where
  spec := ⟨op.symbol, [if op = .decimal then ScalarClight.sizeType LP64ClightContext.context
    else RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := Call op

/-- The family admits a decimal call in every memory, including at zero. -/
theorem decimal (m : Memory.State) (n : UInt64)
    (fits : stringDataOffset + ((USize.repr n.toUSize).utf8ByteSize + 1) < UInt64.size) :
    ∃ r out, Call .decimal [.long n] m r out := by
  obtain ⟨_, _, _, run, -⟩ := PrintBuffer.exists_run m _ fits
  exact ⟨_, _, _, _, m, _, rfl, ⟨n, rfl, rfl⟩, fits, rfl, run, rfl⟩

theorem emptyList (m : Memory.State) : ∃ r out, Call .chars [.long (taggedWord 0)] m r out := by
  have fits : stringDataOffset + ((String.ofList []).utf8ByteSize + 1) < UInt64.size := by decide
  obtain ⟨_, _, _, run, -⟩ := PrintBuffer.exists_run m _ fits
  exact ⟨_, _, _, _, m, _, rfl, ⟨[], rfl, rfl⟩, fits,
    .inl ⟨_, rfl, taggedWord_mod_two 0, rfl⟩, run, rfl⟩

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

/-- Every row admits a successful call. The conversions use the string "A" and
its one-byte encoding. The list input is a cons with the same character. -/
theorem exists_call (op : FreshBytesOp) : ∃ v m r out, Call op [v] m r out := by
  have fits : stringDataOffset + ("A".utf8ByteSize + 1) < UInt64.size := by decide
  cases op with
  | decimal => exact ⟨_, _, decimal Memory.empty 0 (by decide)⟩
  | chars =>
    let m := sample (setHeaderTagOther 0 1 2) [taggedWord 65, taggedWord 0] []
    obtain ⟨_, _, _, run, -⟩ := PrintBuffer.exists_run m _ fits
    exact ⟨.pointer .one Offset.zero, m, _, _, _, "A", m, _, rfl,
      ⟨['A'], ⟨.one, .long (taggedWord 0), rfl, rfl, rfl, rfl⟩, rfl⟩, fits,
      .inr ⟨.one, rfl, .persistent rfl⟩, run, rfl⟩
  | encode =>
    let m := sample stringHeaderWord [2, 2, 1] [65, 0]
    have read : stringRep.holds m "A" (.pointer .one Offset.zero) :=
      ⟨.one, rfl, fits, rfl, rfl, ⟨2, rfl, by decide⟩, rfl, rfl, rfl⟩
    obtain ⟨out, made, alloc, -⟩ := array_exists m "A".toByteArray.data.toList (by decide)
    exact ⟨_, m, _, out, _, "A", m, out, rfl, stringRep_object read, fits, rfl,
      ⟨rfl, made⟩, persistentDrop (m := m) (by unfold Memory.State.validBlock; decide) rfl alloc.preservesExistingBlocks⟩
  | decode =>
    let m := sample (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1) [1, 1] [65]
    have read : byteArrayRep.holds m "A".toByteArray.data.toList (.pointer .one Offset.zero) := by
      refine ⟨.one, rfl, by decide, rfl, ?_⟩
      intro i x h
      change ([65] : List UInt8)[i]? = some x at h
      cases i with
      | zero => cases h; rfl
      | succ => simp at h
    obtain ⟨_, out, _, run, keeps, -⟩ := PrintBuffer.exists_run m _ fits
    exact ⟨_, m, _, out, _, "A", m, out, rfl, read, fits, rfl, run,
      persistentDrop (m := m) (by unfold Memory.State.validBlock; decide) rfl keeps⟩

attribute [contract_family FreshBytesOp.all exists_call FreshBytesOp.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.FreshBytes
