/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.IntArith
import CertiLean.Runtime.Contract.NatArith
import CertiLean.Runtime.Contract.OfNat
import CertiLean.Source.Claim.NumberCall

/-!
# Runtime contracts for unary integer operations

The consuming negative successor and the borrowed trailing-zero counters of
`Nat` and `Int` are external calls. The word conversions have internal Clight
bodies. They use the usual signed arithmetic contracts, unbox, and at the two
kinds of 64 bits (`wideKinds`) a read of a heap natural (`bigNat`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Model (BoundedWord NumberOp)

/-- The signed conversions share `lean_int64_to_int`, which calls `lean_big_int64_to_int` on overflow
of the tagged range. Reuse the existing integer family for that dependency. -/
def signedConversions : List NumberOp := OfNat.kinds.map .toInt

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

/-- The trailing-zero counter of each number domain. -/
def trailingOp : NumberDomain → NumberOp
  | .nat => .natTrailingZeros
  | .int => .trailingZeros

/-- A trailing-zero counter borrows its argument, a number of its domain. The runtime count
fits `size_t` and its result uses the usual natural-number representation. -/
def trailing : Family NumberDomain Nat where
  all := [.nat, .int]
  mem_all domain := by cases domain <;> simp
  spec domain := ⟨(trailingOp domain).symbol,
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain domain ghost m args n :=
    ∃ x i, args = [x] ∧ domain.read ghost m x = some i ∧ i.trailingZeros < 2 ^ 64 ∧
      n = i.trailingZeros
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

/-- The tagged zero belongs to both trailing-zero domains. -/
theorem trailing_exists (domain : NumberDomain) :
    ∃ m args n, trailing.Domain domain MpzGhost.ofExtent m args n := by
  cases domain with
  | nat =>
    exact ⟨Memory.empty, _, _, .long (taggedWord 0), Int.ofNat 0, rfl,
      congrArg (Option.map Int.ofNat)
        (MpzGhost.natOf_taggedWord MpzGhost.ofExtent Memory.empty (n := 0) (by decide)),
      by decide, rfl⟩
  | int =>
    exact ⟨Memory.empty, _, _, .long (taggedWord (Source.Model.intPayload 0)), 0, rfl,
      IntArith.intOf_tagged MpzGhost.ofExtent Memory.empty (i := 0) (by decide), by decide, rfl⟩

/-- The Lean function that a counter implements. -/
def trailingName (domain : NumberDomain) : Lean.Name := (trailingOp domain).name

attribute [contract_family_of trailing_exists trailingName] trailing
attribute [contract_row "lean_unbox" unbox_rule called_by UInt8.ofNatLT UInt16.ofNatLT
  UInt32.ofNatLT UInt64.ofNatLT USize.ofNatLT USize.ofNat32 Char.ofNatAux] unboxEntry

/-- The kinds of 64 bits. Only at these does `lean_uintN_of_nat` call its helper on a number that
fits in the word (`OfNatClight.Kind.wide`). -/
def wideKinds : List Source.ScalarKind := [.uint64, .usize]

/-- The kinds of 64 bits are listed. -/
theorem mem_wideKinds {kind : Source.ScalarKind} (large : (OfNat.clightKind kind).wide = true) :
    kind ∈ wideKinds := by
  cases kind <;> first | exact absurd large Bool.false_ne_true | simp [wideKinds]

/-- The large branch of `lean_uintN_of_nat` borrows a heap natural and
returns its low bits, with no memory changes. -/
def bigNat (kind : Source.ScalarKind) : Entry where
  spec := ⟨(OfNat.clightKind kind).bigSymbol,
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    (OfNat.clightKind kind).width.type⟩
  rule ghost args m rv m' :=
    ∃ block n, args = [.pointer block Offset.zero] ∧
      ghost.natOf m (.pointer block Offset.zero) = some n ∧
      rv = OfNat.resultValue kind n ∧ m' = m

/-- A heap natural has the specified conversion at any ghost that reads it. -/
theorem bigNat_rule {kind : Source.ScalarKind} {ghost : MpzGhost} {m : Memory.State} {block : Block}
    {n : Nat} (read : ghost.natOf m (.pointer block Offset.zero) = some n) :
    (bigNat kind).rule ghost [.pointer block Offset.zero] m (OfNat.resultValue kind n) m :=
  ⟨_, n, rfl, read, rfl, rfl⟩

/-- The Lean function with a bound whose C function calls the helper of a kind. -/
def bigNatCaller (kind : Source.ScalarKind) : Lean.Name := (BoundedWord.word kind).name

attribute [contract_family wideKinds bigNat_rule called_by bigNatCaller] bigNat

/-- The helpers of the kinds of 64 bits. The others are not called on a number in range. -/
def bigNats : List Entry := wideKinds.map bigNat

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number
