/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.IntArith
import CertiLean.Runtime.Contract.NatArith
import CertiLean.Source.Claim.NumberCall

/-!
# Runtime contracts for unary integer operations

The consuming negative successor and the borrowed trailing-zero counter
are external calls. The two word conversions have internal Clight bodies.
They use the usual signed arithmetic contracts, unbox, and a read of a
heap natural.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Model (NumberOp)

/-- The signed conversion calls `lean_big_int64_to_int` on overflow of
the tagged range. Reuse the existing integer family for that dependency. -/
def signedConversions : List NumberOp := [.toInt]

attribute [contract_family_of IntArith.domain_exists called_by signedConversions NumberOp.name]
  IntArith.family

/-- `lean_int_neg_succ_of_nat` releases its input precisely on the MPZ path. -/
def negativeEffect : List Value → Effect
  | [x@(.pointer ..)] => .consumed x
  | _ => .built

/-- The consuming constructor uses the allocation and release rules of
signed arithmetic. It computes negative successor on every represented Nat. -/
def negative : Family Unit Int where
  all := [()]
  mem_all _ := by simp
  spec _ := ⟨NumberOp.negSucc.symbol,
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain _ ghost m args i :=
    ∃ x n, args = [x] ∧ ghost.natOf m x = some n ∧ i = Int.negSucc n
  effect _ := negativeEffect
  Returns := IntArith.Returns
  domain_unique := by
    intro _ _ _ _ _ _ a b
    obtain ⟨x, n, rfl, read, rfl⟩ := a
    obtain ⟨y, k, h, read', rfl⟩ := b
    cases h
    exact congrArg Int.negSucc (Option.some.inj (read.symm.trans read'))
  result_eq := IntArith.Returns.result_eq
  returns_exists := by
    intro ghost op m args i satisfiable _ ready
    exact satisfiable.outcome_exists ready (IntArith.builds_exists · i)
      (Outcome := (IntArith.Returns ghost m · i)) id
      (fun retained => by
        unfold negativeEffect at retained
        split at retained <;> cases retained)
      fun releases builds => ⟨_, releases, builds⟩

/-- Tagged zero witnesses the constructor domain without any heap conditions. -/
theorem negative_exists (op : Unit) :
    ∃ m args i, negative.Domain op MpzGhost.ofExtent m args i :=
  ⟨Memory.empty, _, _, _, 0, rfl, MpzGhost.natOf_taggedWord _ _ (by decide), rfl⟩

/-- The source callee of the consuming constructor. -/
def negativeName (_ : Unit) : Lean.Name := NumberOp.negSucc.name

attribute [contract_family_of negative_exists negativeName] negative

/-- The trailing-zero counter borrows its integer argument. The runtime count
fits `size_t` and its result uses the usual natural-number representation. -/
def trailing : Family Unit Nat where
  all := [()]
  mem_all _ := by simp
  spec _ := ⟨NumberOp.trailingZeros.symbol,
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain _ ghost m args n :=
    ∃ x i, args = [x] ∧ ghost.intOf m x = some i ∧ i.trailingZeros < 2 ^ 64 ∧ n = i.trailingZeros
  effect _ _ := .built
  Returns := NatArith.Returns
  domain_unique := by
    intro _ _ _ _ _ _ a b
    obtain ⟨x, i, rfl, read, -, rfl⟩ := a
    obtain ⟨y, j, h, read', -, rfl⟩ := b
    cases h
    exact congrArg Int.trailingZeros (Option.some.inj (read.symm.trans read'))
  result_eq := NatArith.Returns.result_eq
  returns_exists := fun satisfiable _ _ => NatArith.builds_exists satisfiable.allocates _

/-- The tagged zero belongs to the trailing-zero domain. -/
theorem trailing_exists (op : Unit) :
    ∃ m args n, trailing.Domain op MpzGhost.ofExtent m args n := by
  exact ⟨Memory.empty, _, _, _, 0, rfl, IntArith.intOf_tagged _ _ (by decide), by decide, rfl⟩

/-- The single integer-to-natural operation in this family. -/
def trailingName (_ : Unit) : Lean.Name := NumberOp.trailingZeros.name

attribute [contract_family_of trailing_exists trailingName] trailing
attribute [contract_row "lean_unbox" unbox_rule called_by UInt64.ofNatLT] unboxEntry

/-- The large branch of `lean_uint64_of_nat` borrows a heap natural and
returns its low 64 bits, with no memory changes. -/
def bigNat : Entry where
  spec := ⟨"lean_uint64_of_big_nat",
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context], ScalarClight.uint64Type⟩
  rule ghost args m rv m' :=
    ∃ block n, args = [.pointer block Offset.zero] ∧
      ghost.natOf m (.pointer block Offset.zero) = some n ∧
      rv = .long (UInt64.ofNat n) ∧ m' = m

/-- A heap natural has the specified conversion at any ghost that reads it. -/
theorem bigNat_rule {ghost : MpzGhost} {m : Memory.State} {block : Block} {n : Nat}
    (read : ghost.natOf m (.pointer block Offset.zero) = some n) :
    bigNat.rule ghost [.pointer block Offset.zero] m (.long (UInt64.ofNat n)) m :=
  ⟨_, n, rfl, read, rfl, rfl⟩

attribute [contract_row "lean_uint64_of_big_nat" bigNat_rule called_by UInt64.ofNatLT] bigNat

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number
