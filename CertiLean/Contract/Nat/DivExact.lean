/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Arith

/-!
# The contract of `lean_nat_big_div_exact`

`Nat.divExact x y h` (`@[extern "lean_nat_div_exact"]`, `x / y` under the proof `h : y ∣ x`, which
the compiler erases) calls the inline `lean_nat_div_exact` (lean.h:1780-1792 of Lean 4.37.0). Its
text is that of `lean_nat_div` except for the slow path: on two arguments that are not both
tagged words it calls the runtime function `lean_nat_big_div_exact` (lean.h:1696), which
"assumes that a1 % a2 = 0" (lean.h:1780).

* `Slow`, `family`: the contract of `lean_nat_big_div_exact` as a `Contract.Family` of its own,
  apart from `Contract.NatArith.family`, so that only the claims of functions that call
  `Nat.divExact` assume it, and no claim that calls only the members of `Contract.NatArith.family`
  gains a premise. On two values that are not both tagged words and that the ghost reads as `a`
  and `b` with `b ∣ a` (`family.Domain`), the function keeps its borrowed arguments
  (`Effect.built`) and returns `a / b`: the tagged word of `a / b` below `2 ^ 63` with the memory
  unchanged, otherwise one fresh MPZ object (`Contract.NatArith.Returns`, `NatArith.Builds`). The
  guard `b ∣ a` is sufficient, not exact: nothing is stated about a call outside it. The contract
  is a premise (`ContractLayer.IncludesOf family.entries`), never an axiom.
* `domain_exists`: **non-vacuity**, the domain is inhabited at `MpzGhost.ofExtent`: the big
  number `2 ^ 63` of the block of `MpzGhost.ofExtent_allocate` by the tagged `1`, which divides
  it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatDivExact

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The runtime function that `lean_nat_div_exact` (lean.h:1780-1792) calls when its arguments
are not both tagged words: `lean_nat_big_div_exact` (lean.h:1696). -/
inductive Slow
  | bigDivExact

/-- The runtime functions of `family`. -/
def Slow.all : List Slow := [.bigDivExact]

/-- The extern Lean function whose `lean.h` function calls the runtime function:
`Nat.divExact` (`lean_nat_div_exact`). -/
def Slow.source : Slow → Lean.Name
  | .bigDivExact => ``Nat.divExact

/--
The contract of `lean_nat_big_div_exact` as a `Contract.Family`: on two values `x` and `y` that
are not both tagged words and that the ghost reads as `a` and `b` with `b ∣ a`, the function
keeps its borrowed arguments (`Effect.built`) and returns `a / b`, built by
`Contract.NatArith.Returns`. Its contract is `family.entries`.
-/
def family : Family Slow Nat where
  all := Slow.all
  mem_all s := by cases s; simp [Slow.all]
  spec _ :=
    ⟨"lean_nat_big_div_exact",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain _ ghost memory arguments n :=
    ∃ x y a b, arguments = [x, y] ∧ ¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
      ghost.natOf memory x = some a ∧ ghost.natOf memory y = some b ∧ b ∣ a ∧ n = a / b
  effect _ _ := .built
  Returns := NatArith.Returns
  domain_unique := by
    intro _ _ _ _ _ _ domain domain'
    obtain ⟨x, y, a, b, rfl, -, hx, hy, -, rfl⟩ := domain
    obtain ⟨x', y', a', b', same, -, hx', hy', -, rfl⟩ := domain'
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
    rw [Option.some.inj (hx.symm.trans hx'), Option.some.inj (hy.symm.trans hy')]
  result_eq := NatArith.Returns.result_eq
  returns_exists := by
    intro ghost _ memory _ n satisfiable _ ready
    exact satisfiable.outcome_exists ready (NatArith.builds_exists · n)
      (Outcome := (NatArith.Returns ghost memory · n)) id (fun retained => by cases retained)
      fun releases builds => ⟨_, releases, builds⟩

/-- **The domain is inhabited.** The block of `MpzGhost.ofExtent_allocate`, read at
`MpzGhost.ofExtent` as the number `2 ^ 63`, and the tagged `1`, which divides it, are a call of
the domain with the quotient `2 ^ 63`. -/
theorem domain_exists (s : Slow) :
    ∃ memory arguments, family.Domain s MpzGhost.ofExtent memory arguments (2 ^ 63) := by
  let memory := (Memory.empty.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
  have big : MpzGhost.ofExtent.natOf memory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (2 ^ 63) := by
    simp only [MpzGhost.natOf, ite_true, memory, MpzGhost.ofExtent_allocate]
    exact ite_eq_left (Nat.le_refl _)
  exact ⟨memory, [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)],
    _, _, _, _, rfl, fun tagged => tagged.1, big, MpzGhost.natOf_taggedWord _ _ (by decide),
    Nat.one_dvd _, (Nat.div_one _).symm⟩

-- The row of the family: `lean_nat_div_exact`, the `lean.h` function of `Nat.divExact`, calls
-- its runtime function on its slow path.
attribute [contract_family_of domain_exists called_by Slow.all Slow.source] family

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatDivExact
