/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Certify.Forged

/-!
# Tests for the order of `certified_decide`: Lean's kernel decision, then the C code

* `10 < 2 ^ 5` is proved by Lean's kernel decision, which `+verbose` and the trace
  `CertiLean.decide` report. The proof is by `of_decide_eq_true`, has no axiom and uses no
  certificate of C code, and no C code is compiled for it.
* `turns 1 2 = 7` is proved by the run route only. `turns` terminates by a lexicographic order,
  and the kernel gets stuck on that proof of termination, so `decide +kernel` fails and the kernel
  route has no evaluation of `decide p` either. `certify` proves the C function of `turns` correct
  for every input by induction, and the kernel checks one run of it.
* `(List.range 100000).length = 100000` with 1 percent of `maxHeartbeats 20000`: the kernel
  decision stops at 200 thousand steps, and the C code of the goal, simplified to the comparison of
  two numbers, proves it.
* `count 1000 = 1000` with 1 percent of `maxHeartbeats 1000`: the kernel decision stops at 10
  thousand steps and the routes from C code stop at the heartbeat limit. The kernel decision with
  all of `maxHeartbeats` then proves the goal. At `maxHeartbeats 20` it stops too, and the error
  names its limit. With `+verbose` the proof comes with the reasons of both steps before it.
* A decision whose instance uses the forbidden axiom from the forgery tests is no proof on any route.
* `Decide.routeOf` gives the route of each proof (`by_route`), also for a goal about a theorem that C
  code proves.
* With `(share := 0)` the kernel decision does not run, and the proof is from certified C code.
-/

namespace CertiLean.Tactic.DecideTests.KernelDecision

open Lean

/-- Run a tactic, and fail unless `Decide.routeOf` gives this route for it. -/
elab "by_route " route:ident tac:tactic : tactic => do
  let found := ((← Decide.routeOf (Elab.Tactic.evalTactic tac)).map toString).getD "none"
  unless found == route.getId.toString do throwError "the route is {found}"

/--
info: certified_decide: proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
---
trace: [CertiLean.decide] proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
theorem pow_lt : 10 < 2 ^ 5 := by by_route decide certified_decide +verbose

/-- info: 'CertiLean.Tactic.DecideTests.KernelDecision.pow_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms pow_lt

/-- A function on two bytes that terminates by a lexicographic order; not inlined. -/
@[noinline] def turns (x y : UInt8) : UInt8 :=
  if h : y = 0 then (if h' : x = 0 then 7 else turns (x - 1) 3) else turns x (y - 1)
termination_by (x.toNat, y.toNat)
decreasing_by
  · have : x.toNat ≠ 0 := fun e => h' (UInt8.toNat_inj.mp (by simpa using e))
    apply Prod.Lex.left
    rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega
  · have : y.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
    apply Prod.Lex.right
    rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

/--
info: certified_decide: no proof by Lean's kernel decision (`decide +kernel`): the kernel does not reduce the decision to `true`
---
info: certified_decide: proved from the level-3 claim of the decision function and a checked run of its C code
-/
#guard_msgs in
theorem turns_fact : turns 1 2 = 7 := by
  fail_if_success decide +kernel
  by_route run certified_decide +verbose

/--
info: 'CertiLean.Tactic.DecideTests.KernelDecision.turns_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms turns_fact

/--
error: certified_decide: the proposition is false: the C function of its decision function CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1, certified at level 3, returns false on its literals (the kernel checks the run `CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.run`)
-/
#guard_msgs in
example : turns 1 2 = 8 := by certified_decide

/--
trace: [CertiLean.decide] no proof by Lean's kernel decision (`decide +kernel`): the kernel did not finish within 200 thousand steps (option `maxHeartbeats`)
[CertiLean.decide] proved by the kernel route, where the kernel evaluates the decision; the run route: the proposition has no fixed-width integer literal to make a parameter
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
set_option maxHeartbeats 20000 in
theorem range_fact : (List.range 100000).length = 100000 := by
  by_route kernel certified_decide (share := 1)

/-- `n`, by recursion on `n`, so that the kernel takes some steps for each number up to `n`. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

/--
trace: [CertiLean.decide] no proof by Lean's kernel decision (`decide +kernel`): the kernel did not finish within 10 thousand steps (option `maxHeartbeats`)
[CertiLean.decide] no proof from certified C code:
(deterministic) timeout at `isDefEq`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
the run route: the proposition has no fixed-width integer literal to make a parameter
For details, use `certified_decide +verbose`.
[CertiLean.decide] proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
-/
#guard_msgs (whitespace := lax) in
set_option trace.CertiLean.decide true in
set_option maxHeartbeats 1000 in
theorem count_fact : count 1000 = 1000 := by by_route decide certified_decide (share := 1)

/--
info: certified_decide: no proof by Lean's kernel decision (`decide +kernel`): the kernel did not finish within 10 thousand steps (option `maxHeartbeats`)
---
info: certified_decide: no proof from certified C code:
(deterministic) timeout at `isDefEq`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
the run route: the proposition has no fixed-width integer literal to make a parameter
---
info: certified_decide: proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
-/
#guard_msgs in
set_option maxHeartbeats 1000 in
example : count 1000 = 1000 := by certified_decide +verbose (share := 1)

/-- Lean's kernel decision: the kernel did not finish within 20 thousand steps (option `maxHeartbeats`) -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20 in
example : count 1000 = 1000 := by certified_decide

theorem c_fact : 10 < 2 ^ 5 := by by_route kernel certified_decide (share := 0)

/-- A decision about the theorem `c_fact`, whose own proof is from C code. -/
instance : Decidable (c_fact = c_fact) := .isTrue rfl

/-- Lean's kernel decision proves this goal, whose proposition and instance name a theorem that C
code proves. The proof is the auxiliary lemma that the instance already has for the proposition,
so its term does not tell the route. -/
theorem c_refl : c_fact = c_fact := by by_route decide certified_decide

-- A proof before the tactic, of another part of the goal, is not its route.
example : 10 < 2 ^ 5 ∧ True := by
  constructor
  · certified_decide
  · by_route none trivial

-- The route of each proof, from the constants of its term. A kernel decision is one auxiliary
-- lemma by `of_decide_eq_true`, and no root of its goal is in the environment.
run_meta do
  let env ← getEnv
  for (fact, route) in [(``pow_lt, ``of_decide_eq_true), (``count_fact, ``of_decide_eq_true),
      (``turns_fact, ``EndToEnd.Replay.of_checkRounds),
      (``range_fact, ``Source.Claim.TotalCorrect.of_totalCorrect_true),
      (``c_fact, ``Source.Claim.TotalCorrect.of_totalCorrect_true)] do
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    let decided := route == ``of_decide_eq_true
    let .const head _ := info.value.getAppFn | throwError "the proof of {fact} has no head constant"
    let used := if decided then ((env.find? head).bind (·.value? (allowOpaque := true))).map
        (·.getAppFn) else some info.value.getAppFn
    unless used.any (·.isConstOf route) do
      throwError "the proof of {fact} is not by {route}"
    if env.contains (fact ++ `certified_decide_1_1) == decided then
      throwError "{fact}: the root {fact ++ `certified_decide_1_1} is {if decided then "" else "not "}\
        in the environment"

/-- A false decision supplied by the same forbidden axiom as the forged certificates. -/
abbrev Two := 2 = 3
instance : Decidable Two := .isTrue (False.elim CertiLean.Tactic.ForgedTests.bogus)

/--
error: certified_decide: certify rejects the root CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.total: [CertiLean.Tactic.ForgedTests.bogus], CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.returnsValue: [CertiLean.Tactic.F…
closed replay of the root: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.total: [CertiLean.Tactic.ForgedTests.bogus]]
the run route: the proposition has no fixed-width integer literal to make a parameter
For details, use `certified_decide +verbose`.
---
trace: [CertiLean.decide] no proof by Lean's kernel decision (`decide +kernel`): A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example._proof_1: [CertiLean.Tactic.ForgedTests.bogus]]
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
example : Two := by certified_decide

end CertiLean.Tactic.DecideTests.KernelDecision
