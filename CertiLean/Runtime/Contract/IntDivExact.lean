/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.IntArith

/-!
# The contract of `lean_int_big_div_exact`

`Int.divExact x y h` (`@[extern "lean_int_div_exact"]`, `x / y` under the proof `h : y ∣ x`, which
the compiler erases) calls the inline `lean_int_div_exact` (lean.h:2052-2074 of Lean 4.37.0). Its
text is that of `lean_int_div` except for the slow path: on two arguments that are not both
tagged words it calls the runtime function `lean_int_big_div_exact` (lean.h:1930). On two tagged
words it runs the fast path of `lean_int_div`, whose `int64_t` quotient of `-2 ^ 31` by `-1` goes
to `lean_big_int64_to_int`, the member `int64ToInt` of `Contract.IntArith.family`.

* `Slow`, `family`: the contract of `lean_int_big_div_exact` as a `Contract.Family` of its own,
  apart from `Contract.IntArith.family`, so that only the claims of functions that call
  `Int.divExact` assume it, and no claim that calls only the members of `Contract.IntArith.family`
  gains a premise. On two values that are not both tagged words and that the ghost reads as `a`
  and `b` with `b ∣ a` (`family.Domain`), the function keeps its borrowed arguments
  (`Effect.built`) and returns `a / b`: the tagged word of a small `a / b` with the memory
  unchanged, otherwise one fresh MPZ object (`Contract.IntArith.Returns`, `IntArith.Builds`). The
  guard `b ∣ a` is sufficient, not exact: nothing is stated about a call outside it. The contract
  is a premise (`ContractLayer.IncludesOf family.entries`), never an axiom.
* `domain_exists`: **non-vacuity**, the domain is inhabited at `MpzGhost.ofExtent`: the big
  integer `-2 ^ 40` of the block of `MpzGhost.ofExtent_allocate` by the tagged `-1`, which divides
  it, with the quotient `2 ^ 40`.
* The rows: that of `family`, called by `Int.divExact`, and a second row of
  `Contract.IntArith.family` called by `Int.divExact`, since the fast path calls its member
  `lean_big_int64_to_int`. `callEntries`, the contracts of the calls of `lean_int_div_exact`, is
  generated from them (`contract_rows% [Int.divExact]`): those of `Contract.IntArith.family` and
  those of `family` (`callEntries_eq`).
* `ContractLayer.IncludesOf.append`: a runtime that includes the contracts of two lists includes
  those of their concatenation (the converse is `IncludesOf.mono`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntDivExact

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Model (intPayload)

/-- The runtime function that `lean_int_div_exact` (lean.h:2052-2074) calls when its arguments
are not both tagged words: `lean_int_big_div_exact` (lean.h:1930). -/
inductive Slow
  | intBigDivExact

/-- The runtime functions of `family`. -/
def Slow.all : List Slow := [.intBigDivExact]

/-- The extern Lean function whose `lean.h` function calls the runtime function:
`Int.divExact` (`lean_int_div_exact`). -/
def Slow.source : Slow → Lean.Name
  | .intBigDivExact => ``Int.divExact

/--
The contract of `lean_int_big_div_exact` as a `Contract.Family`: on two values `x` and `y` that
are not both tagged words and that the ghost reads as `a` and `b` with `b ∣ a`, the function
keeps its borrowed arguments (`Effect.built`) and returns `a / b`, built by
`Contract.IntArith.Returns`. Its contract is `family.entries`.
-/
def family : Family Slow Int where
  all := Slow.all
  mem_all s := by cases s; simp [Slow.all]
  spec _ :=
    ⟨"lean_int_big_div_exact",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain _ ghost memory arguments i :=
    ∃ x y a b, arguments = [x, y] ∧ ¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
      ghost.intOf memory x = some a ∧ ghost.intOf memory y = some b ∧ b ∣ a ∧ i = a / b
  effect _ _ := .built
  Returns := IntArith.Returns
  domain_unique := by
    intro _ _ _ _ _ _ domain domain'
    obtain ⟨x, y, a, b, rfl, -, hx, hy, -, rfl⟩ := domain
    obtain ⟨x', y', a', b', same, -, hx', hy', -, rfl⟩ := domain'
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
    rw [Option.some.inj (hx.symm.trans hx'), Option.some.inj (hy.symm.trans hy')]
  result_eq := IntArith.Returns.result_eq
  returns_exists := by
    intro ghost _ memory _ i satisfiable _ ready
    exact satisfiable.outcome_exists ready (IntArith.builds_exists · i)
      (Outcome := (IntArith.Returns ghost memory · i)) id (fun retained => by cases retained)
      fun releases builds => ⟨_, releases, builds⟩

/-- **The domain is inhabited.** The block of `MpzGhost.ofExtent_allocate`, read at
`MpzGhost.ofExtent` as the integer `-2 ^ 40`, and the tagged `-1`, which divides it, are a call of
the domain with the quotient `2 ^ 40`. -/
theorem domain_exists (s : Slow) :
    ∃ memory arguments, family.Domain s MpzGhost.ofExtent memory arguments (2 ^ 40) := by
  let memory := (Memory.empty.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1
  have big : MpzGhost.ofExtent.intOf memory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (-2 ^ 40) := by
    simp only [MpzGhost.intOf, ite_true, memory, MpzGhost.ofExtent_allocate]
    exact ite_eq_right (by decide)
  exact ⟨memory,
    [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord (intPayload (-1)))], _, _, _, _,
    rfl, fun tagged => tagged.1, big, IntArith.intOf_tagged _ _ (by decide),
    ⟨2 ^ 40, by decide⟩, by decide⟩

-- The row of the family: `lean_int_div_exact`, the `lean.h` function of `Int.divExact`, calls
-- its runtime function on its slow path.
attribute [contract_family_of domain_exists called_by Slow.all Slow.source] family

-- The second row of `Contract.IntArith.family`: on two tagged words `lean_int_div_exact` runs the
-- fast path of `lean_int_div`, whose quotient `2 ^ 31` of `-2 ^ 31` by `-1` goes to
-- `lean_big_int64_to_int` (lean.h:1943) through `lean_int64_to_int` (lean.h:1954-1959).
attribute [contract_family_of IntArith.domain_exists called_by Slow.all Slow.source] IntArith.family

/-- The contracts of the runtime functions that `lean_int_div_exact` calls, generated from the
rows that name `Int.divExact` (`contract_rows%`). -/
def callEntries : List Entry :=
  contract_rows% [Int.divExact]

/-- `callEntries` are the contracts of `Contract.IntArith.family`, whose member
`lean_big_int64_to_int` the fast path calls, and those of `family`, the slow path. -/
theorem callEntries_eq : callEntries = IntArith.family.entries ++ family.entries :=
  rfl

/-- A runtime that includes the contracts of `first` and those of `second` includes those of
`first ++ second`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.IncludesOf.append
    {first second : List Entry} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (left : ContractLayer.IncludesOf first runtime ghost)
    (right : ContractLayer.IncludesOf second runtime ghost) :
    ContractLayer.IncludesOf (first ++ second) runtime ghost := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact (List.mem_append.1 member).elim
        (fun member => left.call (.entry member external_eq trace_eq rule))
        fun member => right.call (.entry member external_eq trace_eq rule)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntDivExact
