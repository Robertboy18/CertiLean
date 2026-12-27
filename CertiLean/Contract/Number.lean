/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.IntArith
public import CertiLean.Contract.Nat.Arith
public import CertiLean.Contract.Of.Nat
public import CertiLean.Source.Claim.NumberCall

import all CertiLean.Contract.IntArith
import all CertiLean.Simulation.Contract

/-!
# Runtime contracts for unary integer operations

The consuming negative successor and the borrowed trailing-zero counters of
`Nat` and `Int` are external calls. The word conversions have internal Clight
bodies. They use the usual signed arithmetic contracts, unbox, and at the two
kinds of 64 bits (`wideKinds`) a read of a heap natural (`bigNat`).
-/

@[expose] public section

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

open CertiLean.Source.Model (IntSmall)

/-- The positive intermediate of negation occupies a block when it does not fit a signed
word. A general ghost need only support one allocation. At a ghost admitting allocation
on the next frontier, the result must come after the intermediate. Every table of digits
admits that second allocation, as proved by `negativeFrontier_of_table`. -/
noncomputable def negativeFrontier (ghost : MpzGhost) (block : Block) (i : Int) : Block := by
  classical
  exact if ¬IntSmall (-i) ∧ (∀ m : Memory.State, m.nextBlock = FrontendHelpers.positiveSucc block →
      ∀ j, ∃ v after, Allocates ghost m j v after)
    then FrontendHelpers.positiveSucc block else block

/-- A freed temporary leaves no live bytes. Record its effect on the block frontier
before constructing the result, keeping every block live when the argument was released. -/
def NegativeBuild (ghost : MpzGhost) (m : Memory.State) (i : Int) (v : Value) (out : Memory.State) :
    Prop :=
  ∃ before : Memory.State, m.PreservesExistingBlocks before ∧
    before.nextBlock = negativeFrontier ghost m.nextBlock i ∧ IntArith.Builds ghost before i v out

/-- The positive temporary and negative result can both be placed when the reading admits
allocation at the next frontier. At a one-allocation reading the original construction suffices. -/
theorem negativeBuild_exists {ghost : MpzGhost} {m : Memory.State}
    (allocates : ∀ j, ∃ v after, Allocates ghost m j v after) (i : Int) :
    ∃ v out, NegativeBuild ghost m i v out := by
  by_cases large : ¬IntSmall (-i) ∧ (∀ later : Memory.State,
      later.nextBlock = FrontendHelpers.positiveSucc m.nextBlock →
        ∀ j, ∃ v after, Allocates ghost later j v after)
  · obtain ⟨v, out, made⟩ := IntArith.builds_exists (large.2 (m.allocate 0 0).1 rfl) i
    exact ⟨v, out, _, (Memory.State.PreservesExistingBlocks.refl m).allocate 0 0,
      (ite_eq_left large).symm, made⟩
  · obtain ⟨v, out, made⟩ := IntArith.builds_exists allocates i
    exact ⟨v, out, m, .refl _, (ite_eq_right large).symm, made⟩

/-- A scalar is already consumed. An owned pointer needs one release before the result
is built. The call never retains a borrowed argument. -/
def NegativeReturns (ghost : MpzGhost) (m : Memory.State) :
    Effect → Int → Value → Memory.State → Prop
  | .built, i, v, out => NegativeBuild ghost m i v out
  | .retained _, _, _, _ => False
  | .consumed x, i, v, out => ∃ dropped, Releases ghost m x dropped ∧ NegativeBuild ghost dropped i v out

/-- Releasing the input does not move the frontier. The positive intermediate moves it by
the same amount for all outcomes, so the result pointer or tagged word is fixed. -/
theorem NegativeReturns.result_eq {ghost : MpzGhost} {m out out' : Memory.State}
    {effect : Effect} {i : Int} {v v' : Value}
    (left : NegativeReturns ghost m effect i v out)
    (right : NegativeReturns ghost m effect i v' out') : v = v' := by
  have unique {a b : Memory.State} (same : a.nextBlock = b.nextBlock)
      (one : NegativeBuild ghost a i v out) (two : NegativeBuild ghost b i v' out') : v = v' := by
    obtain ⟨_, -, pos, made⟩ := one
    obtain ⟨_, -, pos', made'⟩ := two
    rw [same] at pos
    exact IntArith.Builds.result_eq (pos.trans pos'.symm) made made'
  cases effect with
  | retained => exact False.elim left
  | built => exact unique (a := m) (b := m) rfl left right
  | consumed =>
    obtain ⟨_, first, one⟩ := left
    obtain ⟨_, second, two⟩ := right
    exact unique (first.nextBlock_eq.trans second.nextBlock_eq.symm) one two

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
  Returns := NegativeReturns
  domain_unique := by
    intro _ _ _ _ _ _ a b
    obtain ⟨x, n, rfl, read, rfl⟩ := a
    obtain ⟨y, k, h, read', rfl⟩ := b
    cases h
    exact congrArg Int.negSucc (Option.some.inj (read.symm.trans read'))
  result_eq := NegativeReturns.result_eq
  returns_exists := by
    intro ghost op m args i satisfiable _ ready
    exact satisfiable.outcome_exists ready (negativeBuild_exists · i)
      (Outcome := (NegativeReturns ghost m · i)) id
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
