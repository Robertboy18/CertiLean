/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Decide.ByRoute
import CertiLeanTest.Certify.Forged

/-!
# Tests for the order of `certified_decide`: the attempts in Lean, then the C code

* `10 < 2 ^ 5` is proved by the direct check, which `+verbose` and the trace `CertiLean.decide`
  report. The proof is by `of_decide_eq_true`, has no axiom and uses no certificate of C code, and
  no C code is compiled for it.
* `turns 1 2 = 7` is proved by symbolic evaluation. `turns` terminates by a lexicographic order,
  and the kernel gets stuck on that proof of termination, so `decide +kernel` fails. With
  `(share := 0)` only the run route proves it: `certify` proves the C function of `turns` correct for
  every input by induction, and the kernel checks one run of it. The default mode takes this route
  too, after all others, where symbolic evaluation may not unfold `turns`.
* The sum of the numbers below 1000 and the length of a `String.splitOn`, at `maxHeartbeats 25000`: the
  kernel stops at `String.splitOn` only after the sum, which costs most of what one attempt may
  allocate, and symbolic evaluation still has a budget of its own to prove the goal.
* `(List.range 100000).length = 100000` is proved by rewriting, which comes first for a container.
  With `(share := 0)` the C code of the goal, simplified to the comparison of two numbers, proves it.
* Rewriting first on range lists, signed machine-word conversions and string hashes.
* `count 1000 = 1000` with 1 percent of `maxHeartbeats 2000`: each attempt in Lean stops at its
  limit. The direct check with all of `maxHeartbeats` then proves the goal, before any C code. At
  `maxHeartbeats 20` every attempt stops twice, and the C code gives no proof either; the error has
  a line for each. With `+verbose` the proof comes with the reasons of all attempts before it.
* Two goals are proved only by the second try of symbolic evaluation and of rewriting.
* A call has heartbeats of its own, with the limit that is set where it stands.
* With `maxHeartbeats 0` each attempt in Lean has a limit of its own and proves its goal.
* Each attempt in Lean proves a goal with universe parameters, and a false one is refuted.
* A decision whose instance uses the forbidden axiom from the forgery tests is no proof on any
  route, and no refutation. Nor does rewriting refute a goal by a rule that uses this axiom.
* A theorem of the file with the name of a rule does not replace the rule.
* A restart (`Decide.restartPoint`) forgets the types of the constants that the last attempt added.
* An instance among the hypotheses of a goal is not used.
* `Decide.routeOf` gives the route of each proof (`by_route`), also for a goal about a theorem that C
  code proves.

`CertiLeanTest.Decide.Reasons` has the goals that are refuted or not proved.
-/

namespace CertiLean.Tactic.DecideTests.KernelDecision

open Lean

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
info: certified_decide: direct check: stopped at `turns`, which is defined by well-founded recursion
---
info: certified_decide: proved by checked symbolic evaluation, with no claim about C code
-/
#guard_msgs in
example : turns 1 2 = 7 := by
  fail_if_success decide +kernel
  by_route symbolic certified_decide +verbose

theorem turns_fact : turns 1 2 = 7 := by by_route run certified_decide (share := 0)

/--
info: 'CertiLean.Tactic.DecideTests.KernelDecision.turns_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms turns_fact

/--
error: certified_decide: the proposition is false: the C function of its decision function CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1, certified with total correctness, returns false on its literals (the kernel checks the run `CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.run`)
-/
#guard_msgs in
example : turns 1 2 = 8 := by certified_decide (share := 0)

attribute [local cbv_opaque] turns in
example : turns 1 2 = 7 := by by_route run certified_decide

/--
error: certified_decide: the proposition is false: the C function of its decision function CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1, certified with total correctness, returns false on its literals (the kernel checks the run `CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.run`)
-/
#guard_msgs in
attribute [local cbv_opaque] turns in
example : turns 1 2 = 8 := by certified_decide

/--
info: certified_decide: rewriting: no rule applies
  Tactic `rfl` failed: The left-hand side
    List.foldl (fun x1 x2 => x1 + x2) 0 (List.range 1000) + ("a,b".splitOn ",").length
  is not definitionally equal to the right-hand side
    499502

  ⊢ List.foldl (fun x1 x2 => x1 + x2) 0 (List.range 1000) + ("a,b".splitOn ",").length = 499502
---
info: certified_decide: direct check: stopped at `String.splitOnAux`, which is defined by well-founded recursion
---
info: certified_decide: proved by checked symbolic evaluation, with no claim about C code
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 25000 in
example : (List.range 1000).foldl (· + ·) 0 + ("a,b".splitOn ",").length = 499502 := by
  by_route symbolic certified_decide +fast +verbose

set_option maxHeartbeats 25000 in
example : (List.range 1000).foldl (· + ·) 0 + ("a,b".splitOn ",").length = 499502 := by
  by_route symbolic certified_decide

/-- trace: [CertiLean.decide] proved by rewriting, with no claim about C code -/
#guard_msgs in
set_option trace.CertiLean.decide true in
example : (List.range 100000).length = 100000 := by by_route rewriting certified_decide

/--
trace: [CertiLean.decide] proved by the root route: the certified C code of the whole decision returns `true`, which the kernel checks by evaluating the decision; the run route: the proposition has no fixed-width integer literal to make a parameter
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
theorem range_fact : (List.range 100000).length = 100000 := by
  by_route root certified_decide (share := 0)

-- Each equation has a checked rewrite before symbolic evaluation. A wrong
-- endpoint and a wrong conversion still reach the refutation of that decision.
theorem interval : ((-2 : ISize)...=2).toList = [-2, -1, 0, 1, 2] := by
  by_route rewriting certified_decide

example : ((7 : UInt16)...3).toList = [] := by by_route symbolic certified_decide +fast
example : ((7 : USize)...3).toList = [] := by by_route rewriting certified_decide +fast

example : (*...* : Std.Rii USize).size = 2 ^ System.Platform.numBits := by
  by_route rewriting certified_decide

example : 2 ^ System.Platform.numBits = (*...* : Std.Rii ISize).size := by
  by_route rewriting certified_decide +fast

theorem extendWord : (-12 : Int8).toISize = -12 := by by_route rewriting certified_decide

example : (23 : Int8) = (279 : ISize).toInt8 := by by_route rewriting certified_decide +fast

-- The first answer is right for 32-bit words and the second for 64-bit words.
example : (2147483648 : ISize).toInt64 = -2147483648 ∨
    (2147483648 : ISize).toInt64 = 2147483648 := by
  by_route rewriting certified_decide +fast

-- One correct width is insufficient.
example : True := by
  fail_if_success
    have : (2147483648 : ISize).toInt64 = 0 ∨
        (2147483648 : ISize).toInt64 = 2147483648 := by certified_decide +fast
  trivial

theorem sliceHash : hash "hello" = hash ("xhello".toSlice.drop 1) := by
  by_route rewriting certified_decide

example : hash "café".toSlice = hash "café" := by by_route rewriting certified_decide

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms interval extendWord sliceHash

/-- error: certified_decide: the proposition is false: symbolic evaluation proves that its decision is `false` -/
#guard_msgs in
example : ((-2 : ISize)...=2).toList = [-2, -1, 0, 1] := by certified_decide +fast

/-- error: certified_decide: the proposition is false: symbolic evaluation proves that its decision is `false` -/
#guard_msgs in
example : (-12 : Int8).toISize = -13 := by certified_decide +fast

/-- `n`, by recursion on `n`, so that the kernel takes some steps for each number up to `n`. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

/--
trace: [CertiLean.decide] direct check: the kernel did not finish within 20 thousand steps (option `maxHeartbeats`)
[CertiLean.decide] symbolic evaluation: more than 20 heartbeats (option `maxHeartbeats`)
[CertiLean.decide] rewriting: more than 20 heartbeats (option `maxHeartbeats`)
[CertiLean.decide] proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
set_option maxHeartbeats 2000 in
theorem count_fact : count 1000 = 1000 := by by_route decide certified_decide (share := 1)

/--
info: certified_decide: direct check: the kernel did not finish within 20 thousand steps (option `maxHeartbeats`)
---
info: certified_decide: symbolic evaluation: more than 20 heartbeats (option `maxHeartbeats`)
---
info: certified_decide: rewriting: more than 20 heartbeats (option `maxHeartbeats`)
---
info: certified_decide: proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : count 1000 = 1000 := by certified_decide +verbose (share := 1)

/--
error: certified_decide could not prove `count 1000 = 1000`.
  direct check: the kernel did not finish within 2 thousand steps (option `maxHeartbeats`)
  symbolic evaluation: more than 2 heartbeats (option `maxHeartbeats`)
  rewriting: more than 2 heartbeats (option `maxHeartbeats`)
  direct check: the kernel did not finish within 20 thousand steps (option `maxHeartbeats`)
  symbolic evaluation: more than 20 heartbeats (option `maxHeartbeats`)
  rewriting: more than 20 heartbeats (option `maxHeartbeats`)
  C: certify rejects the root CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1: R (record): evalConst CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.record: internal exception #3
For the full reasons, use `certified_decide +verbose`.
-/
#guard_msgs in
set_option maxHeartbeats 20 in
example : count 1000 = 1000 := by certified_decide

/-- Ackermann's function, by well-founded recursion on a lexicographic order. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

-- The direct check counts to 300 before it stops at `ack`, and symbolic evaluation needs between
-- 100 and 200 thousand allocations.
/--
trace: [CertiLean.decide] direct check: the kernel did not finish within 5 thousand steps (option `maxHeartbeats`)
[CertiLean.decide] symbolic evaluation: more than 5 heartbeats (option `maxHeartbeats`)
[CertiLean.decide] rewriting: more than 5 heartbeats (option `maxHeartbeats`)
[CertiLean.decide] direct check: stopped at `ack`, which is defined by well-founded recursion
[CertiLean.decide] proved by checked symbolic evaluation, with no claim about C code
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
set_option maxHeartbeats 500 in
example : count 300 + ack 2 2 = 307 := by by_route symbolic certified_decide (share := 1)

-- Rewriting needs between 100 and 200 thousand allocations. The other attempts build the array, for
-- which `maxHeartbeats` is not enough.
/--
trace: [CertiLean.decide] rewriting: more than 30 heartbeats (option `maxHeartbeats`)
[CertiLean.decide] direct check: the kernel did not finish within 30 thousand steps (option `maxHeartbeats`)
[CertiLean.decide] symbolic evaluation: more than 30 heartbeats (option `maxHeartbeats`)
[CertiLean.decide] direct check: the kernel did not finish within 1000 thousand steps (option `maxHeartbeats`)
[CertiLean.decide] proved by rewriting, with no claim about C code
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
set_option maxHeartbeats 1000 in
example : (Array.replicate 100000 0).size = 99700 + count 300 := by
  by_route rewriting certified_decide (share := 3)

-- Each of the two calls takes more than half of the limit. The rest of the proof still has all of
-- it.
set_option maxHeartbeats 500 in
example : count 300 + ack 2 2 = 307 ∧ count 301 + ack 2 2 = 308 ∧ ∀ n : Nat, n + 0 = n := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · by_route symbolic certified_decide (share := 1)
  · by_route symbolic certified_decide (share := 1)
  · simp

-- Symbolic evaluation needs between 500 and 1000 thousand allocations, more than the command has.
set_option maxHeartbeats 250 in
example : count 2000 + ack 2 2 = 2007 := by
  set_option maxHeartbeats 2500 in by_route symbolic certified_decide

set_option maxHeartbeats 0 in
example : 10 < 2 ^ 5 := by by_route decide certified_decide

set_option maxHeartbeats 0 in
example : ack 2 2 = 7 := by by_route symbolic certified_decide

set_option maxHeartbeats 0 in
example : (List.range 100000).length = 100000 := by by_route rewriting certified_decide

theorem lifted.{v, w} :
    (ULift.up.{v} 1 : ULift Nat).down = (ULift.up.{w} 1 : ULift Nat).down := by
  by_route decide certified_decide

example : (ULift.up.{0} 1 : ULift Nat).down = (ULift.up.{3} 1 : ULift Nat).down := lifted.{0, 3}

theorem lifted_ack.{v} : (ULift.up.{v} (ack 2 2)).down = 7 := by
  by_route symbolic certified_decide

theorem lifted_size.{v} : (Array.replicate 100000 (ULift.up.{v} 0)).size = 100000 := by
  by_route rewriting certified_decide

/--
error: certified_decide: the proposition is false: Lean's kernel evaluates its decision to `false`
-/
#guard_msgs in
theorem lifted_false.{v} : (ULift.up.{v} 1 : ULift Nat).down = 2 := by certified_decide

theorem no_hypothesis [Decidable (2 + 2 = 4)] : 2 + 2 = 4 := by by_route decide certified_decide

theorem c_fact : 10 < 2 ^ 5 := by by_route root certified_decide (share := 0)

/-- A decision about the theorem `c_fact`, whose own proof is from C code. -/
instance : Decidable (c_fact = c_fact) := .isTrue rfl

/-- The direct check proves this goal, whose proposition and instance name a theorem that C code
proves. The file already has an auxiliary lemma for the proposition, from the instance. The proof is
a new one, by the direct check. -/
theorem c_refl : c_fact = c_fact := by by_route decide certified_decide

-- A proof before the tactic, of another part of the goal, is not its route.
example : 10 < 2 ^ 5 ∧ True := by
  constructor
  · certified_decide
  · by_route none trivial

-- The route of each proof, from the constants of its term. A direct check is one auxiliary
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
error: certified_decide could not prove `Two`.
  direct check: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example._proof_1: [CertiLean.Tactic.ForgedTests.bogus]]
  symbolic evaluation: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example._proof_1: [CertiLean.Tactic.ForgedTests.bogus]]
  rewriting: no rule applies
  C: certify rejects the root CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.total: [CertiLean.Tactic.ForgedTests.bogus], CertiL…
For the full reasons, use `certified_decide +verbose`.
-/
#guard_msgs in
example : Two := by certified_decide

/--
error: certified_decide: certify rejects the root CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.total: [CertiLean.Tactic.ForgedTests.bogus], CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.returnsValue: [CertiLean.Tactic.F…
closed replay of the root: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.total: [CertiLean.Tactic.ForgedTests.bogus]]
the run route: the proposition has no fixed-width integer literal to make a parameter
For details, use `certified_decide +verbose`.
-/
#guard_msgs in
example : Two := by certified_decide (share := 0)

/-- A true proposition that its instance decides to be false, by the forbidden axiom. -/
def Small : Prop := 3 < 5
instance : Decidable Small := .isFalse (False.elim CertiLean.Tactic.ForgedTests.bogus)

/--
error: certified_decide could not prove `Small`.
  direct check: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example._proof_1: [CertiLean.Tactic.ForgedTests.bogus]]
  symbolic evaluation: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example._proof_1: [CertiLean.Tactic.ForgedTests.bogus]]
  rewriting: no rule applies
  C: certify rejects the root CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example.certified_decide_1.certified.total: [CertiLean.Tactic.ForgedTests.bogus], CertiL…
For the full reasons, use `certified_decide +verbose`.
-/
#guard_msgs in
example : Small := by certified_decide

/-- A type whose `==` is always `false`, although the forbidden axiom proves it reflexive. -/
structure Unequal where
  n : Nat
instance : BEq Unequal := ⟨fun _ _ => false⟩
instance : ReflBEq Unequal := ⟨False.elim CertiLean.Tactic.ForgedTests.bogus⟩

-- Rewriting comes first and turns the goal into `true = false` by this axiom. The goal is true.
/--
trace: [CertiLean.decide] rewriting: A (audit): axioms outside [propext, Classical.choice, Quot.sound]: [CertiLean.Tactic.DecideTests.KernelDecision._example._proof_8: [CertiLean.Tactic.ForgedTests.bogus]]
[CertiLean.decide] proved by Lean's kernel decision (`decide +kernel`), with no claim about C code
-/
#guard_msgs in
set_option trace.CertiLean.decide true in
example : ((⟨0⟩ : Unequal) == ⟨0⟩) = false := by by_route decide certified_decide

namespace Shadow

/-- From this namespace, `List.length_range` is this theorem and not the rule of rewriting. -/
theorem List.length_range : 0 = 0 := rfl

example : (List.range 100000).length = 100000 := by by_route rewriting certified_decide

end Shadow

-- A restart forgets the types of the constants of the branch that it leaves, also when it goes to
-- another branch and not back to an earlier state.
run_elab do
  let define (type value : Expr) : CoreM Unit := addDecl <| .defnDecl {
    name := `twice, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let first ← Decide.restartPoint
  define (mkConst ``Nat) (mkNatLit 0)
  let second ← Decide.restartPoint
  first
  define (mkConst ``Bool) (mkConst ``Bool.true)
  unless (← Meta.inferType (mkConst `twice)).isConstOf ``Bool do throwError "not the new type"
  second
  unless (← Meta.inferType (mkConst `twice)).isConstOf ``Nat do throwError "a stale type"
  first

-- The first witness or counterexample can occur near the start of a large
-- range. Mapping does not change the order in which the indices are checked.
theorem listWitness : (List.range 1000000).any (· == 13) = true := by
  by_route rewriting certified_decide

theorem listCounterexample : (List.range 1000000).all (· != 8) = false := by
  by_route rewriting certified_decide +fast

theorem arrayWitness : ((Array.range 1000000).map (fun i => 3 * i + 2)).any (· == 14) = true := by
  by_route rewriting certified_decide

theorem arrayCounterexample : (Array.range 1000000).all (· != 0) = false := by
  by_route rewriting certified_decide +fast

example : (List.range 0).all (· != 0) = true := by by_route rewriting certified_decide
example : (Array.range 0).any (· == 0) = false := by by_route rewriting certified_decide
example : ((List.range 10).map (· + 3)).any (· == 12) = true := by by_route rewriting certified_decide
example : (Array.range 10).all (· != 10) = true := by by_route rewriting certified_decide

-- A subarray can omit the only witness or counterexample.
example : (Array.range 10).any (· == 2) (start := 5) = false := by
  by_route rewriting certified_decide
example : (Array.range 10).all (· != 8) (stop := 5) = true := by
  by_route rewriting certified_decide

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms listWitness listCounterexample arrayWitness arrayCounterexample

/--
error: certified_decide: the proposition is false: rewriting turns it into `Decide.anyIndex 10 (fun x => x == 10) 10 =
  true`, and Lean's kernel evaluates its decision to `false`
-/
#guard_msgs (whitespace := lax) in
example : (List.range 10).any (· == 10) = true := by certified_decide +fast

/--
error: certified_decide: the proposition is false: rewriting turns it into `(!Decide.anyIndex (min 10 10) (fun x => !x != 9)
      (min 10 10 - 0)) =
  true`, and Lean's kernel evaluates its decision to `false`
-/
#guard_msgs (whitespace := lax) in
example : (Array.range 10).all (· != 9) = true := by certified_decide +fast

-- The projected equality fails. Restore the original decision and refute it.
/-- error: certified_decide: the proposition is false: Lean's kernel evaluates its decision to `false` -/
#guard_msgs in
example : (Array.range 32).reverse = Array.range 32 := by certified_decide +fast

end CertiLean.Tactic.DecideTests.KernelDecision
