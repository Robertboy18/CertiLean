/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.MixHash
import CertiLean.Runtime.Contract.NumberScalar
import CertiLean.EndToEnd.ReplayNat
import CertiLean.Tactic.Header.SignedWord
import CertiLean.Tactic.Axioms

/-!
# Number contracts and replay

Pin the registered helpers, tagged boundaries and rejections of malformed words. The two
hash contracts admit no word of another size, no other result and no write.
-/

namespace CertiLeanTest.Runtime.Number

open CertiLean.CompCert.V318.Concrete.Runtime

example : contract_rows% [Int.trailingZeros] = Contract.Number.trailing.entries := rfl
example : contract_rows% [Nat.trailingZeros] = Contract.Number.trailing.entries := rfl
example : contract_rows% [Int64.toInt] = Contract.IntArith.family.entries := rfl
example : contract_rows% [Int8.toInt, Int16.toInt, Int32.toInt, ISize.toInt] =
    Contract.IntArith.family.entries := rfl
example : contract_rows% [Int.negSucc] = Contract.Number.negative.entries := rfl
example : contract_rows% [UInt64.ofNatLT] = Contract.Number.bigNats ++ [Contract.unboxEntry] := rfl
example : contract_rows% [USize.ofNatLT] = Contract.Number.bigNats ++ [Contract.unboxEntry] := rfl
/-- A word below 64 bits holds no big number, so its conversion has no contract for the helper. -/
example : contract_rows% [UInt8.ofNatLT, UInt16.ofNatLT, UInt32.ofNatLT, Char.ofNatAux] =
    [Contract.unboxEntry] := rfl
example : contract_rows% [mixHash] = Contract.MixHash.entries := rfl
example : contract_rows% [mixHash32] = Contract.MixHash.entries := rfl

open CertiLean.CompCert.V318.Concrete

/-- The step of a signed conversion returns the integer of the Lean function: at the word of an `Int8`,
and on the 64-bit runtime at the word of an `ISize`. -/
example (x : Int8) : CertiLean.Source.Model.signedInt .uint8 x.toUInt8 = x.toInt := rfl
example (size : System.Platform.numBits = 64) (x : ISize) :
    CertiLean.Source.Model.signedInt .usize x.toUSize.toUInt64 = x.toInt := by
  rw [CertiLean.Tactic.Header.ISize.toUSize_toUInt64 size]
  exact ISize.toInt_toInt64 x

/-- The last fully tagged intermediate and the first one that needs an MPZ.
The latter can still have a small negative result. -/
example :
    Contract.Number.negativeFast (.long (taggedWord (2 ^ 31 - 2))) =
      some (.long (taggedWord (2 ^ 31 + 1))) ∧
    Contract.Number.negativeFast (.long (taggedWord (2 ^ 31 - 1))) = none := ⟨rfl, rfl⟩

variable (ghost : MpzGhost) (m m' : Memory.State)

/-- An even word has no integer tag, so neither trailing-zero counter can read it. -/
theorem untaggedInt (domain : Contract.NumberDomain) (n : Nat) :
    ¬ Contract.Number.trailing.Domain domain ghost m [.long 0] n := by
  rintro ⟨x, i, h, read, -⟩
  cases h
  cases domain <;> cases read

/-- The large signed-word helper rejects a pointer where it expects raw bits. -/
theorem pointerWord (b : Block) (i : Int) :
    ¬ Contract.IntArith.family.Domain .int64ToInt ghost m [.pointer b Offset.zero] i := by
  rintro ⟨w, h, -⟩
  cases h

/-- The constructor consumes a represented natural, never an untagged word. -/
theorem untaggedNat (i : Int) :
    ¬ Contract.Number.negative.Domain () ghost m [.long 0] i := by
  rintro ⟨x, n, h, read, -⟩
  cases h
  cases read

/-- The unsigned conversion cannot send an MPZ pointer to the scalar helper. -/
theorem unboxPointer (b : Block) (v : Value) :
    ¬ Contract.unboxEntry.rule ghost [.pointer b Offset.zero] m v m' := by
  rintro ⟨w, h, -⟩
  cases h

/-- The heap helpers reject every raw word, including tagged naturals. -/
theorem bigWord (kind : CertiLean.Source.ScalarKind) (w : UInt64) (v : Value) :
    ¬ (Contract.Number.bigNat kind).rule ghost [.long w] m v m' := by
  rintro ⟨b, n, h, -⟩
  cases h

/-- `lean_uint64_mix_hash` takes no 32-bit word. -/
theorem narrowHash (w : UInt32) (x v : Value) :
    ¬ (Contract.MixHash.entry .w64).rule ghost [.int w, x] m v m' := by
  rintro ⟨a, b, h, -⟩
  cases h

/-- The hash contracts fix the result: no call returns another word. -/
theorem wrongHash {a b r : UInt64} (wrong : r ≠ CertiLean.EmitC.ToClight.mixHash64 a b) :
    ¬ (Contract.MixHash.entry .w64).rule ghost [.long a, .long b] m (.long r) m' := by
  rintro ⟨c, d, h, result, -⟩
  cases h
  cases result
  exact wrong rfl

/-- The hash contracts write no memory. -/
theorem hashKeepsMemory {w : CertiLean.Source.Model.HashWord} {arguments : List Value} {v : Value}
    (call : (Contract.MixHash.entry w).rule ghost arguments m v m') : m' = m := by
  obtain ⟨-, -, -, -, same⟩ := call
  exact same

/-- The C body of `lean_uint32_mix_hash`, over the identifiers of a certify program, returns the
result that the contract gives, in every program and every runtime. -/
example (program : CheckedProgram) (runtime : Runtime.Interface) (a b : UInt32) :
    CertiLean.Runtime.Header.Inline.Computes program runtime
      (Contract.MixHash.body CertiLean.EmitC.LP64ClightContext.sourceIdentifier .w32)
      [.int a, .int b] (.int (CertiLean.EmitC.ToClight.mixHash32 a b)) :=
  (Contract.MixHash.Call.computes CertiLean.EmitC.LP64ClightContext.sourceIdentifier_injective
    (w := .w32) (memory := m) (finalMemory := m) ⟨a, b, rfl, rfl, rfl⟩).1

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms untaggedInt pointerWord untaggedNat unboxPointer bigWord narrowHash wrongHash
  hashKeepsMemory Contract.MixHash.Call.computes

/-- The reverse shift detects wraparound to zero. A count of 64 never
reaches the word shift, and zero still returns for very large counts. -/
private def shifted (a b : Nat) : Option UInt64 := do
  let .long w ← Contract.NatCall.shiftFast (.long (taggedWord a)) (.long (taggedWord b)) | none
  return w >>> 1

/-- info: [some 4611686018427387904, none, none, none, some 0] -/
#guard_msgs in
#eval [shifted 1 62, shifted 1 63, shifted (2 ^ 62) 2, shifted 1 64, shifted 0 (2 ^ 32)]

/-- Above UINT_MAX the runtime short-circuits powers of zero and one.
The evaluator must reject every other base before computing the power. -/
private def power (a : Nat) : Option UInt64 := do
  let result ← (CertiLean.EndToEnd.Replay.natCall .pow).check 0
    [.long (taggedWord a), .long (taggedWord (2 ^ 32))] Memory.empty
  let .long w := result.val.1 | none
  return w >>> 1

/-- info: [some 0, some 1, none] -/
#guard_msgs in
#eval [0, 1, 2].map power

end CertiLeanTest.Runtime.Number
