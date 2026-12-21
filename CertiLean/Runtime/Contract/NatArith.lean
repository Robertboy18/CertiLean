/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.Extent

/-!
# The `Nat` arithmetic of `lean.h` under the contracts of its runtime calls

One family, `Contract.NatArith`, for the `Nat` arithmetic externs `Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight`, whose C
functions (`lean_nat_add`, …, `lean_nat_shiftr`, lean.h:1708-1919 of
Lean 4.37.0) return a `lean_object *`: a tagged word or a big number. Every statement is made once
over the family:

* `NatArith.fastPath`: the scalar path of the inline `lean.h` function on two words, the word it
  returns when it calls no runtime function (`none` when it calls one: the sum of `lean_nat_add`
  above `LEAN_MAX_SMALL_NAT`, which goes to `lean_big_usize_to_nat` through `lean_usize_to_nat`,
  and the product of `lean_nat_mul` that overflows, which goes to `lean_nat_overflow_mul`).
* `NatArith.fastPath_tagged`: **the fast paths against the Lean definitions.** On the tagged
  words of every `a` and `b` below `2 ^ 63`, the fast path returns the tagged word of
  `op.apply a b` (the Lean `a + b`, `a - b`, …, `a >>> b`) exactly when that result is below
  `2 ^ 63`; otherwise it calls the runtime. This holds for every pair
  of small arguments, not for one example.
* `NatArith.Slow`, `NatArith.family`: the runtime functions the family calls as a
  `Contract.Family` (`Runtime.Contract.Extent`), contracts of the contract layer
  (`family.entries`) with one rule for all of them (`Family.Rule`): on the domain on which
  `lean.h` calls it and on which it returns (`Slow.Domain`; `Guard`: `lean_nat_big_shiftr` does
  not return the Lean result on some exponents) the function returns the number of the Lean
  definition (`Returns`): its tagged word when it is below `2 ^ 63`, with the memory unchanged,
  otherwise one fresh MPZ object (`Allocates`; both `Builds`, which preserves every existing block,
  `Builds.preservesExistingBlocks`), except the remainder of a big number by the tagged zero, which
  returns that number's object with one more reference (`Effect.remainder`, `Retains`). The
  contracts are premises (`ContractLayer.IncludesOf family.entries`), never axioms. `Returns` also
  states the outcome of a runtime function that consumes its argument first (`Effect.consumed`,
  `Releases`), which no member of the family does: `lean_big_int_to_nat`, which `lean_nat_abs`
  calls, has a family of its own (`Contract.NatAbs.family`, Runtime/Contract/NatAbs.lean), so the
  claims that call only the functions of this family do not assume its contract.
* `NatArith.domain_exists`: **non-vacuity.** Every domain is inhabited at the model ghost
  `MpzGhost.ofExtent`, which admits every call of every domain whose effect is ready
  (`Effect.Ready`: a retained argument has a writable count; `Family.ofExtent_admits`).
* `NatArith.Inline`, `NatArith.inline_returns`: **the meaning of the inline functions.** At every
  runtime that includes the contracts at a ghost that admits them, on two values that the ghost
  reads as `a` and `b` on which the runtime returns (`Guard`) and whose effect is ready, the
  inline function (its fast path, or the call of its runtime function) has an outcome that
  returns `op.apply a b` with the effect of its call (`Returns`, `effect`), which the ghost reads
  back (`natOf_of_returns`).
* `NatArith.prim_inv`, `NatArith.inline_of_prim`: **the link to the source steps.** For the
  operations with a source step (`Stepped`: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
  `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftRight`, `Source.Model.Prim.natAdd`, `natSub`,
  `natMul`, `natDiv`, `natLand`, `natLor`, `natXor`, `natShiftRight`), at a ghost that ties the
  source heap, the number the source step evaluates (`LiteralEvaluation`) is the number the inline
  function returns; the step of `Nat.shiftRight` holds only on the pairs of `Guard`. The relation of
  the two results (the source MPZ object and the fresh block) is not stated here.

These statements are at the level of the C meaning of each `lean.h` function (its words and its
calls), not of a Clight execution of its body; the Clight executions of the small paths of
`lean_nat_add` and `lean_nat_sub` are `computes_natAdd_small` and `computes_natSub_small` of
`Tactic.Header`. The premises of `inline_returns` hold at the extension of every runtime by the
contracts at `ofExtent` (`Family.includes_ofExtent`, `Family.ofExtent_admits`). The contract
route calls the contracts of the slow paths of `lean_nat_add` and `lean_nat_sub` and of
`lean_big_usize_to_nat` (`EndToEnd.NatArithCallRefines` and `EndToEnd.HeaderNatArithCallRefines`);
no route calls those of the other operations yet.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace Contract

/--
The `Nat` arithmetic externs whose C functions return a `lean_object *`, one family over the
operation: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor`,
`Nat.xor` and `Nat.shiftRight`. `Nat.shiftLeft`, whose C function `lean_nat_shiftl` (a
`static inline` wrapper of `lean.h` over the exported runtime function `lean_nat_big_shiftl`, not
a header row) the checked program calls as an external on every pair, is a member of
`Contract.NatCall.family`.
-/
inductive NatArith
  | add
  | sub
  | mul
  | div
  | mod
  | land
  | lor
  | xor
  | shiftRight
  deriving Repr, DecidableEq

namespace NatArith

/-- The members of the family, in the order of their constructors. -/
def all : List NatArith :=
  [.add, .sub, .mul, .div, .mod, .land, .lor, .xor, .shiftRight]

/-- Every operation is a member of `all`. -/
theorem mem_all (op : NatArith) : op ∈ all := by
  cases op <;> simp [all]

/-- The source extern of the operation. -/
def source : NatArith → Lean.Name
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .div => ``Nat.div
  | .mod => ``Nat.mod
  | .land => ``Nat.land
  | .lor => ``Nat.lor
  | .xor => ``Nat.xor
  | .shiftRight => ``Nat.shiftRight

/-- The Lean definition of the operation. -/
def apply : NatArith → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .land, a, b => a &&& b
  | .lor, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftRight, a, b => a >>> b

/--
A domain sufficient for the runtime function to return the Lean result (object.cpp, Lean 4.37.0),
not the exact set on which it returns: `lean_nat_big_shiftr` returns on an exponent at most
`UINT_MAX` (`2 ^ 32 - 1`) or a result `0`. On a non-scalar exponent it returns `lean_box(0)` at
once (object.cpp:1614-1617), which is not the Lean result when the shifted number is at least
`2 ^ b`; the domain excludes such pairs. The other operations return on every pair.
-/
def Guard : NatArith → Nat → Nat → Prop
  | .shiftRight, a, b => b < 2 ^ 32 ∨ a >>> b = 0
  | _, _, _ => True

/-- The effect of the runtime call of the operation on `x` and `y`: `lean_nat_big_mod` retains a
big `x` on the tagged zero (`Effect.remainder`); every other call builds its result. -/
def effect (op : NatArith) (x y : Value) : Effect :=
  match op with
  | .mod => Effect.remainder x y
  | _ => .built

/-- Every operation builds its result on two words. -/
theorem effect_long (op : NatArith) (wx wy : UInt64) : op.effect (.long wx) (.long wy) = .built :=
  by cases op <;> rfl

/-- The C symbol of the runtime function of the operation on arguments that are not both tagged
words (lean.h:1691-1703, :1878): `lean_nat_big_add`, …, `lean_nat_big_xor` and
`lean_nat_big_shiftr`. -/
def symbol : NatArith → String
  | .add => "lean_nat_big_add"
  | .sub => "lean_nat_big_sub"
  | .mul => "lean_nat_big_mul"
  | .div => "lean_nat_big_div"
  | .mod => "lean_nat_big_mod"
  | .land => "lean_nat_big_land"
  | .lor => "lean_nat_big_lor"
  | .xor => "lean_nat_big_xor"
  | .shiftRight => "lean_nat_big_shiftr"

/-- `LEAN_MAX_SMALL_NAT` on LP64, `SIZE_MAX >> 1` (lean.h:1688). -/
def maxSmall : UInt64 := 0x7FFFFFFFFFFFFFFF

/--
The scalar path of the inline function on the words `x` and `y` of two `lean_object *`, the
word it returns when it calls no runtime function, with `n1 = lean_unbox(a1)` and
`n2 = lean_unbox(a2)` the words shifted right by one and `lean_box(r)` the tagged word of `r`:

* `lean_nat_add` (lean.h:1731-1736): `lean_usize_to_nat(n1 + n2)`, the tagged sum when it is at
  most `LEAN_MAX_SMALL_NAT` (lean.h:1708-1713), else a call of `lean_big_usize_to_nat`;
* `lean_nat_sub` (:1665-1676): `n1 < n2 ? lean_box(0) : lean_box(n1 - n2)`;
* `lean_nat_mul` (:1678-1692): `a1` when `n1 == 0`, else with `r = n1 * n2` the tagged `r` when
  `r <= LEAN_MAX_SMALL_NAT && r / n1 == n2`, else a call of `lean_nat_overflow_mul(n1, n2)`;
* `lean_nat_div` (:1694-1705): `n2 == 0 ? lean_box(0) : lean_box(n1 / n2)`;
* `lean_nat_mod` (:1721-1732): `n2 == 0 ? lean_box(n1) : lean_box(n1 % n2)`;
* `lean_nat_land`, `lean_nat_lor` (:1780-1794): the words `a1 & a2`, `a1 | a2`;
* `lean_nat_lxor` (:1796-1802): `lean_box(n1 ^ n2)`;
* `lean_nat_shiftr` (:1813-1822): `lean_box(n2 < 64 ? n1 >> n2 : 0)`.
-/
def fastPath (op : NatArith) (x y : UInt64) : Option UInt64 :=
  let n1 := x >>> 1
  let n2 := y >>> 1
  match op with
  | .add => if n1 + n2 ≤ maxSmall then some (taggedWord (n1 + n2).toNat) else none
  | .sub => some (taggedWord (if n1 < n2 then 0 else (n1 - n2).toNat))
  | .mul =>
      if n1 = 0 then some x
      else if n1 * n2 ≤ maxSmall ∧ n1 * n2 / n1 = n2 then some (taggedWord (n1 * n2).toNat)
      else none
  | .div => some (taggedWord (if n2 = 0 then 0 else (n1 / n2).toNat))
  | .mod => some (taggedWord (if n2 = 0 then n1.toNat else (n1 % n2).toNat))
  | .land => some (x &&& y)
  | .lor => some (x ||| y)
  | .xor => some (taggedWord (n1 ^^^ n2).toNat)
  | .shiftRight => some (taggedWord (if n2 < 64 then (n1 >>> n2).toNat else 0))

/-- The low bit of `2 a + 1` is set and its other bits are those of `a`. -/
theorem testBit_two_mul_add_one (a i : Nat) :
    (2 * a + 1).testBit i = (i == 0 || a.testBit (i - 1)) := by
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
      rw [Nat.testBit_succ]
      simp only [Nat.add_one_sub_one]
      have half : (2 * a + 1) / 2 = a := by omega
      rw [half]
      simp

/-- The bitwise `and` and `or` of two tagged words are the tagged words of the `and` and `or`. -/
theorem tagged_bitwise (a b : Nat) :
    (2 * a + 1) &&& (2 * b + 1) = 2 * (a &&& b) + 1 ∧
      (2 * a + 1) ||| (2 * b + 1) = 2 * (a ||| b) + 1 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_two_mul_add_one] <;>
    cases i <;> simp

/--
**The fast paths against the Lean definitions.** On the tagged words of `a` and `b` below
`2 ^ 63`, the scalar path of the inline function of `op` returns the tagged word of the Lean
`op.apply a b` when that result is below `2 ^ 63`, and calls the
runtime otherwise.
-/
theorem fastPath_tagged (op : NatArith) {a b : Nat} (fa : a < Source.Model.bound)
    (fb : b < Source.Model.bound) :
    op.fastPath (taggedWord a) (taggedWord b) =
      if op.apply a b < Source.Model.bound then
        some (taggedWord (op.apply a b))
      else none := by
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  have ua := MpzGhost.taggedWord_shiftRight_toNat fa
  have ub := MpzGhost.taggedWord_shiftRight_toNat fb
  have maxSmall_toNat : maxSmall.toNat = 2 ^ 63 - 1 := rfl
  cases op <;> simp only [fastPath] <;> generalize taggedWord a >>> 1 = n1 at ua ⊢ <;>
    generalize taggedWord b >>> 1 = n2 at ub ⊢ <;> rw [apply]
  case add =>
    have sum : (n1 + n2).toNat = a + b := by
      rw [UInt64.toNat_add, ua, ub]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [UInt64.le_iff_toNat_le, sum, maxSmall_toNat]
    by_cases small : a + b < 2 ^ 63
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  case sub =>
    have below : a - b < Source.Model.bound := by omega
    simp only [ite_eq_left below,
      UInt64.lt_iff_toNat_lt, ua, ub]
    by_cases lt : a < b
    · rw [ite_eq_left lt, Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]
    · rw [ite_eq_right lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), ua, ub]
  case mul =>
    by_cases zero : n1 = 0
    · have : a = 0 := by rw [← ua, zero]; rfl
      subst this
      rw [ite_eq_left zero, Nat.zero_mul, ite_eq_left (by omega)]
    · rw [ite_eq_right zero]
      have a_pos : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · exact absurd (UInt64.toNat_inj.mp (by rw [ua, h]; rfl)) zero
        · exact h
      have product : (n1 * n2).toNat = a * b % 2 ^ 64 := by
        rw [UInt64.toNat_mul, ua, ub]
      have quotient : (n1 * n2 / n1).toNat = a * b % 2 ^ 64 / a := by
        rw [UInt64.toNat_div, product, ua]
      simp only [UInt64.le_iff_toNat_le, maxSmall_toNat, product]
      by_cases small : a * b < 2 ^ 63
      · have exact : a * b % 2 ^ 64 = a * b := Nat.mod_eq_of_lt (by omega)
        have divides : n1 * n2 / n1 = n2 := by
          apply UInt64.toNat_inj.mp
          rw [quotient, exact, ub, Nat.mul_div_cancel_left b a_pos]
        rw [exact, ite_eq_left ⟨by omega, divides⟩, ite_eq_left (by rw [bound_eq]; exact small)]
      · have notFast : ¬ (a * b % 2 ^ 64 ≤ 2 ^ 63 - 1 ∧ n1 * n2 / n1 = n2) := by
          intro fast
          have back := congrArg UInt64.toNat fast.2
          rw [quotient, ub] at back
          have below := Nat.div_mul_le_self (a * b % 2 ^ 64) a
          rw [back, Nat.mul_comm b a] at below
          have le := fast.1
          generalize a * b = p at below le small
          omega
        rw [ite_eq_right notFast,
          ite_eq_right (show ¬ (a * b < Source.Model.bound) by rw [bound_eq]; exact small)]
  case div =>
    have below : a / b < Source.Model.bound := Nat.lt_of_le_of_lt (Nat.div_le_self a b) fa
    simp only [ite_eq_left below]
    by_cases zero : n2 = 0
    · have : b = 0 := by rw [← ub, zero]; rfl
      rw [ite_eq_left zero, this, Nat.div_zero]
    · rw [ite_eq_right zero, UInt64.toNat_div, ua, ub]
  case mod =>
    have below : a % b < Source.Model.bound := Nat.lt_of_le_of_lt (Nat.mod_le a b) fa
    simp only [ite_eq_left below]
    by_cases zero : n2 = 0
    · have : b = 0 := by rw [← ub, zero]; rfl
      rw [ite_eq_left zero, this, Nat.mod_zero, ua]
    · rw [ite_eq_right zero, UInt64.toNat_mod, ua, ub]
  case land =>
    have below : a &&& b < Source.Model.bound := Nat.lt_of_le_of_lt Nat.and_le_left fa
    simp only [ite_eq_left below]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, MpzGhost.taggedWord_toNat fa, MpzGhost.taggedWord_toNat fb,
      MpzGhost.taggedWord_toNat below]
    exact (tagged_bitwise a b).1
  case lor =>
    have below : a ||| b < Source.Model.bound := Nat.or_lt_two_pow fa fb
    simp only [ite_eq_left below]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, MpzGhost.taggedWord_toNat fa, MpzGhost.taggedWord_toNat fb,
      MpzGhost.taggedWord_toNat below]
    exact (tagged_bitwise a b).2
  case xor =>
    have below : a ^^^ b < Source.Model.bound := Nat.xor_lt_two_pow fa fb
    simp only [ite_eq_left below,
      UInt64.toNat_xor, ua, ub]
  case shiftRight =>
    have below : a >>> b < Source.Model.bound :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) fa
    simp only [ite_eq_left below,
      UInt64.lt_iff_toNat_lt, ub]
    by_cases small : b < 64
    · rw [ite_eq_left (by simpa using small), UInt64.toNat_shiftRight, ua, ub]
      rw [Nat.mod_eq_of_lt small]
    · rw [ite_eq_right (by simpa using small)]
      have zero : a >>> b = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_eq_of_lt
        exact Nat.lt_of_lt_of_le fa
          (by rw [bound_eq]; exact Nat.pow_le_pow_right (by decide) (by omega))
      rw [zero]

/-! ## The runtime functions as contracts -/

/--
A result `result` and final memory `finalMemory` built from `memory` as Lean's runtime builds the
`Nat` `n` (normalized): the tagged word of `n` with the memory unchanged when `n` is below
`2 ^ 63`, otherwise a pointer at offset zero to the fresh block `memory.nextBlock`, the memory
changed only by allocating it (`ObjectAllocationMemory`), the ghost reading `n` there and every
existing block as before (`Allocates`).
-/
def Builds (ghost : MpzGhost) (memory : Memory.State) (n : Nat) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  (n < Source.Model.bound ∧ result = .long (taggedWord n) ∧ finalMemory = memory) ∨
    (Source.Model.bound ≤ n ∧ Allocates ghost memory n result finalMemory)

/-- The ghost reads a built result back as its number. -/
theorem Builds.natOf {ghost : MpzGhost} {memory finalMemory : Memory.State} {n : Nat}
    {result : Value} (builds : Builds ghost memory n result finalMemory) :
    ghost.natOf finalMemory result = some n := by
  rcases builds with ⟨fits, rfl, -⟩ | ⟨large, rfl, -, fresh, -⟩
  · exact MpzGhost.natOf_taggedWord ghost finalMemory fits
  · simp only [MpzGhost.natOf, ite_true, fresh]
    exact ite_eq_left large

/-- A built result is determined by the number and the frontier of the memory it is built
from. -/
theorem Builds.result_eq {ghost ghost' : MpzGhost}
    {memory memory' finalMemory finalMemory' : Memory.State} {n : Nat} {result result' : Value}
    (frontier : memory.nextBlock = memory'.nextBlock)
    (builds : Builds ghost memory n result finalMemory)
    (builds' : Builds ghost' memory' n result' finalMemory') : result = result' := by
  rcases builds with ⟨fits, rfl, -⟩ | ⟨large, rfl, -⟩ <;>
    rcases builds' with ⟨fits', rfl, -⟩ | ⟨large', rfl, -⟩
  · rfl
  · omega
  · omega
  · rw [frontier]

/-- A build preserves every block of the memory it is built from: it changes the memory at most
by allocating the fresh block. -/
theorem Builds.preservesExistingBlocks {ghost : MpzGhost} {memory finalMemory : Memory.State}
    {n : Nat} {result : Value} (builds : Builds ghost memory n result finalMemory) :
    memory.PreservesExistingBlocks finalMemory := by
  rcases builds with ⟨-, -, rfl⟩ | ⟨-, -, allocation, -⟩
  · exact Memory.State.PreservesExistingBlocks.refl _
  · exact allocation.preservesExistingBlocks

/-- Every number has a built outcome from a memory in which every integer has a fresh MPZ
object (`Satisfiable.allocates`, `Satisfiable.releases`). -/
theorem builds_exists {ghost : MpzGhost} {memory : Memory.State}
    (allocates : ∀ i : Int, ∃ result finalMemory, Allocates ghost memory i result finalMemory)
    (n : Nat) : ∃ result finalMemory, Builds ghost memory n result finalMemory := by
  by_cases fits : n < Source.Model.bound
  · exact ⟨_, _, .inl ⟨fits, rfl, rfl⟩⟩
  · obtain ⟨result, finalMemory, allocates⟩ := allocates n
    exact ⟨result, finalMemory, .inr ⟨Nat.le_of_not_lt fits, allocates⟩⟩

/--
The result `result` and final memory `finalMemory` of a runtime function that returns the
natural number `n` from `memory` with the effect `effect`: a built result (`Builds`); a retained
argument `v`, read as `n` and returned with one more reference (`Retains`); or, for a consumed
argument `v`, the release of `v` (`Releases`) followed by a result built from the memory it
leaves.
-/
def Returns (ghost : MpzGhost) (memory : Memory.State) :
    Effect → Nat → Value → Memory.State → Prop
  | .built, n, result, finalMemory => Builds ghost memory n result finalMemory
  | .retained v, n, result, finalMemory =>
      ghost.natOf memory v = some n ∧ Retains ghost memory v result finalMemory
  | .consumed v, n, result, finalMemory =>
      ∃ middle, Releases ghost memory v middle ∧ Builds ghost middle n result finalMemory

/-- The ghost reads the result of `Returns` back as its number. -/
theorem natOf_of_returns {ghost : MpzGhost} {memory finalMemory : Memory.State} {effect : Effect}
    {n : Nat} {result : Value} (returns : Returns ghost memory effect n result finalMemory) :
    ghost.natOf finalMemory result = some n := by
  cases effect with
  | built => exact Builds.natOf returns
  | retained v => rw [returns.2.natOf_eq, returns.1]
  | consumed v =>
      obtain ⟨_, _, builds⟩ := returns
      exact Builds.natOf builds

/-- The result value of `Returns` is determined by the memory, the effect and the number. -/
theorem Returns.result_eq {ghost ghost' : MpzGhost} {memory finalMemory finalMemory' : Memory.State}
    {effect : Effect} {n : Nat} {result result' : Value}
    (returns : Returns ghost memory effect n result finalMemory)
    (returns' : Returns ghost' memory effect n result' finalMemory') : result = result' := by
  cases effect with
  | built => exact Builds.result_eq rfl returns returns'
  | retained v => exact returns.2.1.trans returns'.2.1.symm
  | consumed v =>
      obtain ⟨_, releases, builds⟩ := returns
      obtain ⟨_, releases', builds'⟩ := returns'
      exact Builds.result_eq (releases.nextBlock_eq.trans releases'.nextBlock_eq.symm) builds
        builds'

/--
The runtime functions that the inline functions of the family call: the slow path `op.symbol`
of an operation (`big op`), on two `lean_object *`, `lean_big_usize_to_nat` (lean.h:1706), which
`lean_usize_to_nat` calls on the sum of `lean_nat_add` above `LEAN_MAX_SMALL_NAT`, and
`lean_nat_overflow_mul` (lean.h:1694), which `lean_nat_mul` calls on an overflowing product.
-/
inductive Slow
  | big (op : NatArith)
  | usizeToNat
  | overflowMul

namespace Slow

/-- The C symbol and signature of the runtime function. -/
def spec : Slow → RuntimeHeaderClight.ExternalSpec
  | .big op =>
      ⟨op.symbol,
        [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
          RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  | .usizeToNat =>
      ⟨"lean_big_usize_to_nat", [InitializationHeaderClight.sizeType LP64ClightContext.context],
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  | .overflowMul =>
      ⟨"lean_nat_overflow_mul",
        [InitializationHeaderClight.sizeType LP64ClightContext.context,
          InitializationHeaderClight.sizeType LP64ClightContext.context],
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩

/--
The domain on which `lean.h` calls the runtime function, with the number `n` it must return:

* `big op`: two values that the ghost reads as `a` and `b`, that are not both tagged words
  and on which the runtime function returns (`Guard`),
  `n = op.apply a b`;
* `usizeToNat`: a word `w` at or above `2 ^ 63`, `n = w`;
* `overflowMul`: two words below `2 ^ 63` whose product is at or above `2 ^ 63`, `n` the product.
-/
def Domain : Slow → MpzGhost → Memory.State → List Value → Nat → Prop
  | .big op, ghost, memory, arguments, n =>
      ∃ x y a b, arguments = [x, y] ∧ ¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
        ghost.natOf memory x = some a ∧ ghost.natOf memory y = some b ∧ op.Guard a b ∧
          n = op.apply a b
  | .usizeToNat, _, _, arguments, n =>
      ∃ w : UInt64, arguments = [.long w] ∧ Source.Model.bound ≤ w.toNat ∧ n = w.toNat
  | .overflowMul, _, _, arguments, n =>
      ∃ w₁ w₂ : UInt64, arguments = [.long w₁, .long w₂] ∧ w₁.toNat < Source.Model.bound ∧
        w₂.toNat < Source.Model.bound ∧ Source.Model.bound ≤ w₁.toNat * w₂.toNat ∧
        n = w₁.toNat * w₂.toNat

/-- The arguments of a call of the domain fix its number. -/
theorem Domain.unique {s : Slow} {ghost : MpzGhost} {memory : Memory.State}
    {arguments : List Value} {n n' : Nat} (domain : s.Domain ghost memory arguments n)
    (domain' : s.Domain ghost memory arguments n') : n = n' := by
  cases s with
  | big op =>
      obtain ⟨x, y, a, b, rfl, -, hx, hy, -, rfl⟩ := domain
      obtain ⟨x', y', a', b', same, -, hx', hy', -, rfl⟩ := domain'
      obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
      rw [Option.some.inj (hx.symm.trans hx'), Option.some.inj (hy.symm.trans hy')]
  | usizeToNat =>
      obtain ⟨w, rfl, -, rfl⟩ := domain
      obtain ⟨w', same, -, rfl⟩ := domain'
      cases same
      rfl
  | overflowMul =>
      obtain ⟨w₁, w₂, rfl, -, -, -, rfl⟩ := domain
      obtain ⟨w₁', w₂', same, -, -, -, rfl⟩ := domain'
      cases same
      rfl

/-- The effect of a call of the runtime function: that of the operation for `big op`
(`NatArith.effect`), otherwise a built result. -/
def effect : Slow → List Value → Effect
  | .big op, [x, y] => op.effect x y
  | _, _ => .built

/-- A call of the domain that retains its argument `v` reads `v` as its number: the remainder of a
number by the tagged zero is that number. -/
theorem Domain.retained {s : Slow} {ghost : MpzGhost} {memory : Memory.State}
    {arguments : List Value} {n : Nat} {v : Value} (domain : s.Domain ghost memory arguments n)
    (retained : s.effect arguments = .retained v) : ghost.natOf memory v = some n := by
  cases s with
  | big op =>
      obtain ⟨x, y, a, b, rfl, -, hx, hy, -, rfl⟩ := domain
      cases op
      case mod =>
        obtain ⟨rfl, rfl⟩ := Effect.remainder_retained retained
        rw [MpzGhost.natOf_taggedWord ghost memory (n := 0) (by decide)] at hy
        cases hy
        simpa [apply] using hx
      all_goals cases retained
  | usizeToNat | overflowMul => cases retained

end Slow

/-- At a satisfiable ghost every call of a domain whose effect is ready has an outcome of
`Returns`: the tagged word, the fresh block of `Satisfiable.allocates`, or the retained argument
with its count incremented (`Satisfiable.retains`), by `Satisfiable.outcome_exists`. -/
theorem returns_exists {ghost : MpzGhost} {s : Slow} {memory : Memory.State}
    {arguments : List Value} {n : Nat} (satisfiable : Satisfiable ghost memory)
    (domain : s.Domain ghost memory arguments n) (ready : (s.effect arguments).Ready memory) :
    ∃ result finalMemory, Returns ghost memory (s.effect arguments) n result finalMemory :=
  satisfiable.outcome_exists ready (builds_exists · n) (Outcome := (Returns ghost memory · n)) id
    (fun retained retains => ⟨domain.retained retained, retains⟩) fun releases builds =>
      ⟨_, releases, builds⟩

/-- The runtime functions of the family as a `Contract.Family`: the slow path of every
operation, `lean_big_usize_to_nat` and `lean_nat_overflow_mul`, with the domains `Slow.Domain`,
the effects `Slow.effect` and the outcomes `Returns`. Its contracts are `family.entries`. -/
def family : Family Slow Nat where
  all := all.map .big ++ [.usizeToNat, .overflowMul]
  mem_all s := by
    cases s with
    | big op => exact List.mem_append_left _ (List.mem_map_of_mem (mem_all op))
    | usizeToNat => simp
    | overflowMul => simp
  spec := Slow.spec
  Domain := Slow.Domain
  effect := Slow.effect
  Returns := Returns
  domain_unique := Slow.Domain.unique
  result_eq := Returns.result_eq
  returns_exists := returns_exists

/-- **The domains are inhabited.** Every runtime function of the family has a call of its domain
at `MpzGhost.ofExtent`: for `big op`, the big number `2 ^ 63` of the block of
`MpzGhost.ofExtent_allocate` and the tagged `0`. -/
theorem domain_exists (s : Slow) :
    ∃ memory arguments n, s.Domain MpzGhost.ofExtent memory arguments n := by
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  cases s with
  | big op =>
      let memory := (Memory.empty.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
      have big : MpzGhost.ofExtent.natOf memory (.pointer Memory.empty.nextBlock Offset.zero) =
          some (2 ^ 63) := by
        simp only [MpzGhost.natOf, ite_true, memory, MpzGhost.ofExtent_allocate]
        exact ite_eq_left (Nat.le_refl _)
      refine ⟨memory, [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 0)], _,
        _, _, _, _, rfl, fun tagged => tagged.1, big,
        MpzGhost.natOf_taggedWord _ _ (by rw [bound_eq]; decide), ?_, rfl⟩
      cases op <;> simp [Guard]
  | usizeToNat =>
      exact ⟨Memory.empty, [.long (UInt64.ofNat (2 ^ 63))], _, _, rfl, by decide, rfl⟩
  | overflowMul =>
      exact ⟨Memory.empty, [.long (UInt64.ofNat (2 ^ 62)), .long (UInt64.ofNat (2 ^ 62))], _, _,
        _, rfl, by decide, by decide, by decide, rfl⟩

-- The row of the family: the `Nat` arithmetic externs of the table (`all.map source`) call its
-- runtime functions from their inline `lean.h` functions (`slowCall`).
attribute [contract_family_of domain_exists called_by all source] family

/-! ## The inline functions -/

/-- The runtime function and arguments of the call that the inline function of `op` makes on
`x` and `y` when its fast path does not return: `lean_big_usize_to_nat` on the sum of the
unboxed words for `add` and `lean_nat_overflow_mul` on the unboxed words for `mul` when both are
tagged words, otherwise the slow path `op.symbol` on `x` and `y`. -/
def slowCall (op : NatArith) (x y : Value) : Slow × List Value :=
  match x, y with
  | .long wx, .long wy =>
      if wx % 2 = 1 ∧ wy % 2 = 1 then
        match op with
        | .add => (.usizeToNat, [.long ((wx >>> 1) + (wy >>> 1))])
        | .mul => (.overflowMul, [.long (wx >>> 1), .long (wy >>> 1)])
        | op => (.big op, [x, y])
      else (.big op, [x, y])
  | _, _ => (.big op, [x, y])

/-- The effect of the call of `slowCall` is the effect of the operation. -/
theorem slowCall_effect (op : NatArith) (x y : Value) :
    (op.slowCall x y).1.effect (op.slowCall x y).2 = op.effect x y := by
  unfold slowCall
  split
  · split
    · cases op <;> rfl
    · rfl
  · rfl

/--
The meaning of the inline function of `op` (lean.h:1731-1919) on the arguments `x`, `y` at
`runtime` from `memory`: on two tagged words whose fast path returns (`fastPath`) that word with
the memory unchanged, otherwise a call of the runtime function of `slowCall` with the empty trace.
-/
def Inline (runtime : Runtime.Interface) (op : NatArith) (x y : Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  (∃ wx wy w, x = .long wx ∧ y = .long wy ∧ wx % 2 = 1 ∧ wy % 2 = 1 ∧
      op.fastPath wx wy = some w ∧ result = .long w ∧ finalMemory = memory) ∨
    ((∀ wx wy, x = .long wx → y = .long wy → wx % 2 = 1 → wy % 2 = 1 →
        op.fastPath wx wy = none) ∧
      runtime.externalCall (family.entry (op.slowCall x y).1).external (op.slowCall x y).2 memory
        runtime.emptyTrace result finalMemory)

/-- A word that the ghost reads as `a` with its low bit set is the tagged word of `a`, and
`a < 2 ^ 63`. -/
theorem tagged_of_natOf {ghost : MpzGhost} {memory : Memory.State} {w : UInt64} {a : Nat}
    (odd : w % 2 = 1) (read : ghost.natOf memory (.long w) = some a) :
    a < Source.Model.bound ∧ w = taggedWord a := by
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  simp only [MpzGhost.natOf, odd, ite_true, Option.some.injEq] at read
  have oddNat : w.toNat % 2 = 1 := by simpa [UInt64.toNat_mod] using congrArg UInt64.toNat odd
  have below := w.toNat_lt
  refine ⟨by omega, UInt64.toNat_inj.mp ?_⟩
  rw [MpzGhost.taggedWord_toNat (by omega)]
  omega

/-- The fast path of every operation, when it is taken on two words with their low bit set, is
taken on the tagged words of two numbers below `2 ^ 63` and returns the tagged word of the Lean
result, which is below `2 ^ 63`. -/
theorem fastPath_some {op : NatArith} {wx wy w : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1)
    (fast : op.fastPath wx wy = some w) :
    ∃ a b, a < Source.Model.bound ∧ b < Source.Model.bound ∧ wx = taggedWord a ∧
      wy = taggedWord b ∧ op.apply a b < Source.Model.bound ∧ w = taggedWord (op.apply a b) := by
  obtain ⟨fa, sameX⟩ := tagged_of_natOf (ghost := MpzGhost.ofWord) (memory := Memory.empty)
    (a := wx.toNat / 2) oddX (by simp only [MpzGhost.natOf, oddX, ite_true])
  obtain ⟨fb, sameY⟩ := tagged_of_natOf (ghost := MpzGhost.ofWord) (memory := Memory.empty)
    (a := wy.toNat / 2) oddY (by simp only [MpzGhost.natOf, oddY, ite_true])
  refine ⟨_, _, fa, fb, sameX, sameY, ?_⟩
  rw [sameX, sameY, op.fastPath_tagged fa fb] at fast
  by_cases taken : op.apply (wx.toNat / 2) (wy.toNat / 2) < Source.Model.bound
  · rw [ite_eq_left taken] at fast
    exact ⟨taken, (Option.some.inj fast).symm⟩
  · rw [ite_eq_right taken] at fast
    cases fast

/--
**The meaning of the inline functions under the contracts.** At every runtime that includes the
contracts of the family at `ghost` (`ContractLayer.IncludesOf family.entries`), where `ghost`
admits every call of their domains from `memory` (`family.Admits`; `MpzGhost.ofExtent` does,
`Family.ofExtent_admits`, and so does the route ghost `MpzGhost.withWord`,
`Family.withWord_admits`), the inline function of every operation `op` on two values that the
ghost reads as `a` and `b`, on which the runtime returns (`Guard`) and whose effect is ready
(`Effect.Ready`: always for a built result), has an outcome that returns the Lean `op.apply a b`
with the effect of its call (`Returns`, `effect`): its fast path on two tagged words, or the call
of its runtime function.
-/
theorem inline_returns {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf family.entries runtime ghost) {memory : Memory.State}
    (admits : family.Admits ghost memory)
    (op : NatArith) {x y : Value} {a b : Nat} (readX : ghost.natOf memory x = some a)
    (readY : ghost.natOf memory y = some b) (guard : op.Guard a b)
    (ready : (op.effect x y).Ready memory) :
    ∃ result finalMemory, op.Inline runtime x y memory result finalMemory ∧
      Returns ghost memory (op.effect x y) (op.apply a b) result finalMemory := by
  have call : ∀ {s : Slow} {arguments : List Value},
      s.Domain ghost memory arguments (op.apply a b) → (s.effect arguments).Ready memory →
        ∃ result finalMemory,
          runtime.externalCall (family.entry s).external arguments memory runtime.emptyTrace result
            finalMemory ∧ Returns ghost memory (s.effect arguments) (op.apply a b) result
              finalMemory :=
    fun domain ready => family.call_returns includes admits domain ready
  by_cases tagged : IsTaggedWord x ∧ IsTaggedWord y
  · obtain ⟨wx, rfl, oddX⟩ := tagged.1.exists_long
    obtain ⟨wy, rfl, oddY⟩ := tagged.2.exists_long
    obtain ⟨fa, rfl⟩ := tagged_of_natOf oddX readX
    obtain ⟨fb, rfl⟩ := tagged_of_natOf oddY readY
    have fast := op.fastPath_tagged fa fb
    by_cases taken : op.apply a b < Source.Model.bound
    · rw [ite_eq_left taken] at fast
      rw [effect_long]
      exact ⟨_, _, .inl ⟨_, _, _, rfl, rfl, oddX, oddY, fast, rfl, rfl⟩,
        .inl ⟨taken, rfl, rfl⟩⟩
    · rw [ite_eq_right taken] at fast
      have notFast : ∀ wx wy, Value.long (taggedWord a) = .long wx →
          Value.long (taggedWord b) = .long wy → wx % 2 = 1 → wy % 2 = 1 →
            op.fastPath wx wy = none := by
        intro wx wy sameX sameY _ _
        cases sameX
        cases sameY
        exact fast
      have unboxA := MpzGhost.taggedWord_shiftRight_toNat fa
      have unboxB := MpzGhost.taggedWord_shiftRight_toNat fb
      have domain : (op.slowCall (.long (taggedWord a)) (.long (taggedWord b))).1.Domain ghost
          memory (op.slowCall (.long (taggedWord a)) (.long (taggedWord b))).2 (op.apply a b) := by
        simp only [slowCall, oddX, oddY, and_self, ite_true]
        cases op
        case add =>
          have sum : ((taggedWord a >>> 1) + (taggedWord b >>> 1)).toNat = a + b := by
            rw [UInt64.toNat_add, unboxA, unboxB]
            exact Nat.mod_eq_of_lt (by have : Source.Model.bound = 2 ^ 63 := rfl; omega)
          refine ⟨_, rfl, ?_, by rw [sum]; rfl⟩
          rw [sum]
          simp only [apply] at taken
          omega
        case mul =>
          simp only [apply] at taken
          refine ⟨_, _, rfl, by rw [unboxA]; exact fa, by rw [unboxB]; exact fb, ?_, ?_⟩ <;>
            rw [unboxA, unboxB]
          · omega
          · rfl
        all_goals
          exfalso
          apply taken
          simp only [apply]
          first
            | exact Nat.lt_of_le_of_lt (Nat.sub_le a b) fa
            | exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) fa
            | exact Nat.lt_of_le_of_lt (Nat.mod_le a b) fa
            | exact Nat.lt_of_le_of_lt Nat.and_le_left fa
            | exact Nat.or_lt_two_pow fa fb
            | exact Nat.xor_lt_two_pow fa fb
            | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) fa
      obtain ⟨result, finalMemory, external, returns⟩ :=
        call domain (by rw [slowCall_effect, effect_long]; trivial)
      rw [slowCall_effect] at returns
      exact ⟨result, finalMemory, .inr ⟨notFast, external⟩, returns⟩
  · have slow : op.slowCall x y = (.big op, [x, y]) := by
      unfold slowCall
      split
      · rename_i wx wy
        rw [ite_eq_right (fun odd => tagged ⟨odd.1, odd.2⟩)]
      · rfl
    have notFast : ∀ wx wy, x = .long wx → y = .long wy → wx % 2 = 1 → wy % 2 = 1 →
        op.fastPath wx wy = none := by
      intro wx wy sameX sameY oddX oddY
      subst sameX sameY
      exact absurd ⟨oddX, oddY⟩ tagged
    obtain ⟨result, finalMemory, external, returns⟩ :=
      call (s := .big op) (arguments := [x, y])
        ⟨x, y, a, b, rfl, tagged, readX, readY, guard, rfl⟩ ready
    exact ⟨result, finalMemory, .inr ⟨notFast, by rw [slow]; exact external⟩, returns⟩


/-! ## The link to the source steps -/

/-- The operations of the family with a source step that builds its result: `add`, `sub`, `mul`,
`div`, `land`, `lor`, `xor` and `shiftRight` (`Source.Model.Prim.natAdd`, `natSub`, `natMul`,
`natDiv`, `natLand`, `natLor`, `natXor`, `natShiftRight`). `mod`, whose slow path returns a big
first argument on a zero divisor (`Effect.remainder`), is not one. -/
def Stepped (op : NatArith) : Prop :=
  op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .land ∨ op = .lor ∨ op = .xor ∨
    op = .shiftRight

/-- A source step of an operation with one: two arguments representing natural numbers `a` and
`b` on which the runtime returns (`Guard`), and the literal evaluation of `op.apply a b` from the
state to the final state and result. -/
theorem prim_inv {op : NatArith} (stepped : op.Stepped) {va vb result : SourceValue}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.source [va, vb] state finalState result) :
    ∃ a b, Source.Model.NatRep state a va ∧ Source.Model.NatRep state b vb ∧ op.Guard a b ∧
      CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
        (.nat (op.apply a b)) state finalState result := by
  generalize named : op.source = name at step
  cases step with
  | natAdd ha hb hr | natSub ha hb hr | natMul ha hb hr =>
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd named (by decide)
        | exact ⟨_, _, ha, hb, trivial, hr⟩
  | row call =>
      subst named
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias canonical ne _ =>
      subst named canonical
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (by decide +kernel) ne
  | intArith =>
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | natDiv ha hb hr | natLand ha hb hr | natLor ha hb hr | natXor ha hb hr =>
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd named (by decide)
        | exact ⟨_, _, ha, hb, trivial, hr⟩
  | natShiftRight ha hb guard hr =>
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd named (by decide)
        | exact ⟨_, _, ha, hb, guard, hr⟩
  | _ =>
      rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd named (by decide)

/--
**The link to the source steps.** At every runtime that includes the contracts of the family at
a ghost that ties the source heap and admits every call of their domains, a source step of
`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.land`, `Nat.lor`, `Nat.xor` or `Nat.shiftRight`
on two values related to `x` and `y` returns the number
`op.apply a b` of its arguments (`LiteralEvaluation`), and the inline function on `x` and `y` has
an outcome that builds that number (`Returns`).
-/
theorem inline_of_prim {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf family.entries runtime ghost)
    {allocation : BlockAllocation} {state finalState : CertiLean.Runtime.State}
    {memory : Memory.State}
    (ties : ghost.Ties allocation state.heap memory)
    (admits : family.Admits ghost memory)
    {op : NatArith} (stepped : op.Stepped) {va vb result : SourceValue} {x y : Value}
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (relatedX : allocation.ValueRelation va x) (relatedY : allocation.ValueRelation vb y) :
    ∃ a b, CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
        (.nat (op.apply a b)) state finalState result ∧
      ∃ target finalMemory, op.Inline runtime x y memory target finalMemory ∧
        Returns ghost memory .built (op.apply a b) target finalMemory := by
  obtain ⟨a, b, ha, hb, guard, evaluation⟩ := prim_inv stepped step
  have inline := inline_returns includes admits op (MpzGhost.natOf_of_natRep ties ha relatedX)
    (MpzGhost.natOf_of_natRep ties hb relatedY) guard
    (by rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
  rcases stepped with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨a, b, evaluation, inline⟩

end NatArith

end Contract

end CertiLean.CompCert.V318.Concrete.Runtime
