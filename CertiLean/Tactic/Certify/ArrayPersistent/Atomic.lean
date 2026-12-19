/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.ArrayPersistent.Cold

namespace CertiLean.Tactic.Certify.ArrayCall
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim CertiLean.EmitC

/-- Clearing counts preserves the data, tag, lengths and terminator of every
represented string, including strings shared between several containers. -/
theorem MarkRun.keepsString {input : Clight.ProgramInput} {xs ys : List Value}
    {m n : Memory.State} {text : String} {v : Value} (run : MarkRun input xs m ys n)
    (holds : stringRep.holds m text v) : stringRep.holds n text v := by
  have effect := run.effect
  clear run
  induction effect with
  | done => exact holds
  | mark _ store _ ih => exact ih (stringRep_holds_store_count store holds)

/-- A represented string has the atomic tag required by the target walk. -/
theorem stringHeader {m : Memory.State} {text : String} {b : Block}
    (holds : stringRep.holds m text (.pointer b Offset.zero)) :
    m.load .int32 b 4 = some (.int stringHeaderWord) ∧ atomTag stringHeaderWord := by
  obtain ⟨_, eq, _, read, _⟩ := holds
  cases eq
  exact ⟨read, .inr (.inl (by decide))⟩

/-- Use the existing string representation directly on mixed heaps. -/
theorem Traversable.string {m : Memory.State} {a : SourceAddress}
    {s : CertiLean.Runtime.State} {allocation : BlockAllocation}
    {o : CertiLean.Runtime.HeapObject} {size cap len bytes}
    (tie : StringCall.StringTie allocation s m) (lookup : s.heap a = some o)
    (payload : o.payload = .string size cap len bytes) :
    Traversable allocation o m (allocation.embedding a) := by
  obtain ⟨_, _, holds⟩ := tie a o size cap len bytes lookup payload
  exact .inr (.inr ⟨by rw [payload]; rfl, _, stringHeader holds⟩)

/-- A generated string literal allocates an object with a writable nonzero
count. Clearing that count leaves the string readable and every later visit
is read-only, independently of the string length and contents. -/
theorem markLiteral {input : Clight.ProgramInput} {memory : Memory.State}
    {arg : Value} {text : String}
    (literal : LiteralStringArgumentMemory memory arg text)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    (fresh : ∀ id, (Global.ofProgram input).findSymbol id ≠ some memory.nextBlock) :
    ∃ b allocated marked, arg = .pointer b Offset.zero ∧
      stringAllocationMemory memory b 0 text.utf8ByteSize text.length = some allocated ∧
      let ptr := Value.pointer memory.nextBlock Offset.zero
      MarkRun input [ptr] allocated [] marked ∧ stringRep.holds marked text ptr ∧
      MarkPersistentMemoryRun input [ptr] marked [] marked := by
  obtain ⟨b, allocated, argEq, alloc, holds, _, eq, _, _, _, nz, read⟩ :=
    stringAllocationMemory_fresh literal fits
  cases eq
  obtain ⟨marked, store⟩ := allocated.store_exists_of_validAccess _ _ _ (.int 0)
    (stringAllocationMemory_countWritable alloc)
  obtain ⟨header, tag⟩ := stringHeader holds
  refine ⟨b, allocated, marked, argEq, alloc, .tail (.atom read nz fresh header tag store)
    (.refl _ _), stringRep_holds_store_count store holds, .tail (.persistent ?_) (.refl _ _)⟩
  rw [Memory.State.load_store_same store]
  rfl

end CertiLean.Tactic.Certify.ArrayCall
