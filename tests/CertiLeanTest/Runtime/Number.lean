/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.NumberScalar
import CertiLean.EndToEnd.ReplayNat
import CertiLean.Tactic.Axioms

/-!
# Number contracts and replay

Pin the registered helpers, tagged boundaries and rejections of malformed words.
-/

namespace CertiLeanTest.Runtime.Number

open CertiLean.CompCert.V318.Concrete.Runtime

example : contract_rows% [Int.trailingZeros] = Contract.Number.trailing.entries := rfl
example : contract_rows% [Int64.toInt] = Contract.IntArith.family.entries := rfl
example : contract_rows% [Int.negSucc] = Contract.Number.negative.entries := rfl
example : contract_rows% [UInt64.ofNatLT] = [Contract.Number.bigNat, Contract.unboxEntry] := rfl

open CertiLean.CompCert.V318.Concrete

/-- The last fully tagged intermediate and the first one that needs an MPZ.
The latter can still have a small negative result. -/
example :
    Contract.Number.negativeFast (.long (taggedWord (2 ^ 31 - 2))) =
      some (.long (taggedWord (2 ^ 31 + 1))) ∧
    Contract.Number.negativeFast (.long (taggedWord (2 ^ 31 - 1))) = none := ⟨rfl, rfl⟩

variable (ghost : MpzGhost) (m m' : Memory.State)

/-- An even word has no integer tag, so the trailing-zero counter cannot read it. -/
theorem untaggedInt (n : Nat) :
    ¬ Contract.Number.trailing.Domain () ghost m [.long 0] n := by
  rintro ⟨x, i, h, read, -⟩
  cases h
  cases read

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

/-- The heap helper rejects every raw word, including tagged naturals. -/
theorem bigWord (w : UInt64) (v : Value) :
    ¬ Contract.Number.bigNat.rule ghost [.long w] m v m' := by
  rintro ⟨b, n, h, -⟩
  cases h

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms untaggedInt pointerWord untaggedNat unboxPointer bigWord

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
