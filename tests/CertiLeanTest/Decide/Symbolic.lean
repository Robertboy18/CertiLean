/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Decide.ByRoute
import Std.Data.HashMap

/-!
# Symbolic evaluation of loops and of machine words

Two things stop the kernel that symbolic evaluation gets past:
* a `while` or `repeat` loop, whose definition is partial. It is unfolded step by step, in every
  monad where a loop has a least fixed point (`Lean.Order.MonadTail`);
* the word size of the platform, of which Lean knows only that it is 32 or 64. The decision is
  evaluated at both. `CertiLeanTest.Decide.Reasons` has a goal whose two values differ.
-/

namespace CertiLean.Tactic.DecideTests.Symbolic

/-- How often `n` can be halved before it is at most 1. -/
def halvings (n : Nat) : Nat := Id.run do
  let mut n := n
  let mut k := 0
  while n > 1 do
    n := n / 2
    k := k + 1
  return k

theorem halvings_fact : halvings 1000 = 9 := by
  fail_if_success decide +kernel
  by_route symbolic certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Symbolic.halvings_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halvings_fact

/-- error: certified_decide: the proposition is false: symbolic evaluation proves that its decision is `false` -/
#guard_msgs in
example : halvings 1000 = 8 := by certified_decide

-- The rule for loops is one of `certified_decide` only. `cbv` does not have it after a proof.
example : halvings 5 = 2 ∧ halvings 5 = 2 := by
  constructor
  · certified_decide
  · fail_if_success decide_cbv
    certified_decide

/-- The least number from the state on whose square is at least `n`. -/
def root (n : Nat) : StateM Nat Nat := do
  while (← get) * (← get) < n do modify (· + 1)
  get

example : ((root 50).run 0).1 = 8 := by by_route symbolic certified_decide

/-- The first multiple of 7 from `n` on, or an exception where that is above 100. -/
def multiple (n : Nat) : Except String Nat := do
  let mut n := n
  repeat
    if n > 100 then throw "above 100"
    if n % 7 == 0 then break
    n := n + 1
  return n

example : (multiple 30).toOption = some 35 := by by_route symbolic certified_decide
example : (multiple 99).toOption = none := by by_route symbolic certified_decide

/-- The number of primes up to `n`: a loop in a loop. -/
def primes (n : Nat) : Nat := Id.run do
  let mut count := 0
  for k in [2:n+1] do
    let mut d := 2
    while k % d != 0 do d := d + 1
    if d == k then count := count + 1
  return count

example : primes 30 = 10 := by by_route symbolic certified_decide

-- The kernel is blocked, so symbolic evaluation has all of `maxHeartbeats`: this goal needs more than
-- the 500 thousand allocations of its share.
set_option maxHeartbeats 5000 in
example : primes 30 = 10 := by by_route symbolic certified_decide

/-- A loop that does not end. -/
def forever (n : Nat) : Nat := Id.run do
  let mut n := n
  while true do n := n + 1
  return n

/--
error: certified_decide +fast could not prove `forever 0 = 0`.
  direct check: stopped at `repeatM.impl✝`, a partial definition
  symbolic evaluation: more than 2000 heartbeats (option `maxHeartbeats`)
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : forever 0 = 0 := by certified_decide +fast

-- Without a limit of heartbeats, the depth of the recursion ends the evaluation.
/--
error: certified_decide +fast could not prove `forever 0 = 0`.
  direct check: stopped at `repeatM.impl✝`, a partial definition
  symbolic evaluation: the recursion is deeper than 65536
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
set_option maxHeartbeats 0 in
example : forever 0 = 0 := by certified_decide +fast

/-- Ackermann's function, by well-founded recursion on a lexicographic order. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

/-- `n`, by a recursion as deep as `n`. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

/-- Symbolic evaluation alone, at most `depth` deep. -/
elab "symbolic_within " depth:num : tactic => Tactic.Decide.closeGoal fun p inst => do
  let proof ← withTheReader Lean.Core.Context ({ · with maxRecDepth := depth.getNat }) <|
    Tactic.Decide.symbolicDecision p inst
  match proof with
  | .ok proof => return (proof, [])
  | .error why => Lean.throwError why.toMessageData

-- `count 1000` is too deep. The two sides are equal once their inputs are evaluated, and the kernel
-- cannot do that on either side.
example : count (ack 2 2 + 993) = count (ack 1 5 + 993) := by symbolic_within 1000

/-- error: the recursion is deeper than 1000 -/
#guard_msgs in
example : count (ack 2 2 + 993) = count (ack 1 5 + 994) := by symbolic_within 1000

/-- `Id` under a name for which Lean has no `MonadTail` instance. -/
def Plain (α : Type) : Type := α

instance : Monad Plain := inferInstanceAs (Monad Id)

/-- A loop in a monad for which Lean does not know that a loop has a value. -/
def plain (n : Nat) : Plain Nat := do
  let mut n := n
  while n > 1 do n := n / 2
  return n

instance : DecidableEq (Plain Nat) := inferInstanceAs (DecidableEq Nat)

/--
error: certified_decide +fast could not prove `plain 5 = pure 1`.
  direct check: stopped at `repeatM.impl✝`, a partial definition
  symbolic evaluation: stopped at `repeatM.impl✝`, a partial definition
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : plain 5 = pure 1 := by certified_decide +fast

theorem word_fact : (7 : USize) * 6 - 2 = 40 := by
  fail_if_success decide +kernel
  by_route symbolic certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Symbolic.word_fact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms word_fact

-- Debugging a surrounding symbolic proof must still allow a comparison at
-- both word sizes. Lean 4.37's standalone cbv can panic on this comparison.
set_option sym.debug true in
example : decide ((1 : USize) < 2) = true := by by_route symbolic certified_decide +fast

example : (-7 : ISize) / 2 = -3 := by by_route symbolic certified_decide
example : #[true].any id 0 USize.size = true := by by_route symbolic certified_decide
example : (Std.HashMap.ofList [(1, "one"), (2, "two")])[2]? = some "two" := by
  by_route symbolic certified_decide

/-- The sum of the numbers below `n`, by a loop over words. -/
def sumBelow (n : USize) : USize := Id.run do
  let mut i := 0
  let mut sum := 0
  while i < n do
    sum := sum + i
    i := i + 1
  return sum

example : sumBelow 10 = 45 := by by_route symbolic certified_decide

/-- error: certified_decide: the proposition is false: symbolic evaluation proves that its decision is `false` -/
#guard_msgs in
example : (7 : USize) * 6 = 40 := by certified_decide

/-- A structural loop with an arbitrary state space and update. -/
private def iterate {α : Type} (update : α → α) (initial : α) : Nat → α
  | 0 => initial
  | n + 1 => update (iterate update initial n)

/-- Collapse a fixed point and an identity loop in the same goal. The number of
iterations exceeds the reduction budget of both direct evaluation paths. -/
example : iterate (fun n => min (n + 1) 42) 42 100000000 =
    iterate id 42 200000000 := by
  by_route rewriting certified_decide

/-- The result may contain objects. A failed proof of the step for a different
loop must leave its value alone and restore ordinary evaluation. -/
example : iterate id ["ok"] 100000000 = ["ok"] ∧ iterate Nat.succ 3 2 = 5 := by
  fail_if_success have : iterate Nat.succ 3 2 = 3 := by certified_decide +fast
  by_route rewriting certified_decide +fast

end CertiLean.Tactic.DecideTests.Symbolic
