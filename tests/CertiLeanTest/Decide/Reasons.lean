/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Decide.ByRoute

/-!
# What `certified_decide` says about a goal that it does not prove

* A false goal is refuted in Lean in the default mode and with `+fast`: by the kernel, by symbolic
  evaluation where well-founded recursion stops the kernel, and by rewriting where the container is
  too large to build. No C code is compiled for it (`refutes`).
* For each kind of constant that stops the kernel, a goal that no attempt proves, with the reason of
  each attempt: well-founded recursion, a partial definition, the word size of the platform, another
  opaque constant, and an axiom.
* The error for a goal with a fixed-width integer literal has a line for each of the two routes from
  C code.
* An attempt that reaches its limit says so, and the next attempts run all the same.
* Rewriting says what its rules leave, and why that is not proved.

`CertiLeanTest.Decide.Options` has the reasons of the routes from C code.
-/

namespace CertiLean.Tactic.DecideTests.Reasons

open Lean

/-- Ackermann's function, by well-founded recursion on a lexicographic order. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

partial def search (n : Nat) : Nat := if n * n > 50 then n else search (n + 1)

opaque secret : Nat

/-- A proposition whose decision is an axiom. -/
def Even (n : Nat) : Prop := ∃ k, n = 2 * k

noncomputable instance (n : Nat) : Decidable (Even n) := Classical.propDecidable _

/-- Run `tac` on the goal. It must say that the goal is false, and leave no root of C code. -/
elab "refutes " tac:tactic : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  -- A handler of tactics would restore the environment.
  let failure ← show Elab.TermElabM _ from do
    try
      discard <| Elab.Tactic.run goal (Elab.Tactic.evalTactic tac)
      return none
    catch err => return some err
  let some err := failure | throwError "the goal is proved"
  let roots := (← getEnv).constants.map₂.foldl (init := #[]) fun roots name _ =>
    if name.components.any (·.toString.startsWith "certified_decide_") then roots.push name else roots
  unless roots.isEmpty do throwError "roots of C code: {roots}"
  unless err.toMessageData.hasTag (· == `CertiLean.refuted) do throwError "no refutation"
  throw err

/-- error: certified_decide: the proposition is false: Lean's kernel evaluates its decision to `false` -/
#guard_msgs in
example : 10 > 2 ^ 5 := by refutes certified_decide

/-- error: certified_decide: the proposition is false: Lean's kernel evaluates its decision to `false` -/
#guard_msgs in
example : 10 > 2 ^ 5 := by refutes certified_decide +fast

/-- error: certified_decide: the proposition is false: symbolic evaluation proves that its decision is `false` -/
#guard_msgs in
example : ack 2 2 = 8 := by refutes certified_decide

/-- error: certified_decide: the proposition is false: symbolic evaluation proves that its decision is `false` -/
#guard_msgs in
example : ack 2 2 = 8 := by refutes certified_decide +fast

/--
error: certified_decide: the proposition is false: rewriting turns it into `1000000 = 5`, and Lean's kernel evaluates its decision to `false`
-/
#guard_msgs (whitespace := lax) in
example : (List.range 1000000).length = 5 := by refutes certified_decide

/--
error: certified_decide: the proposition is false: rewriting turns it into `1000000 < 1000000`, and Lean's kernel evaluates its decision to `false`
-/
#guard_msgs (whitespace := lax) in
example : 1000000 ∈ List.range 1000000 := by refutes certified_decide +fast

/--
error: certified_decide could not prove `ack 3 9 = 4093`.
  direct check: stopped at `ack`, which is defined by well-founded recursion
  symbolic evaluation: more than 2000 heartbeats (option `maxHeartbeats`)
  rewriting: no rule applies
  C: certify rejects the root CertiLean.Tactic.DecideTests.Reasons._example.certified_decide_1: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.DecideTests.Reasons._example.certified_decide_1 (witness value (value (hole)), without node checks): let _x.17 := CertiLe…
For the full reasons, use `certified_decide +verbose`.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : ack 3 9 = 4093 := by certified_decide

/--
error: certified_decide +fast could not prove `ack 3 9 = 4093`.
  direct check: stopped at `ack`, which is defined by well-founded recursion
  symbolic evaluation: more than 2000 heartbeats (option `maxHeartbeats`)
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : ack 3 9 = 4093 := by certified_decide +fast

/--
error: certified_decide +fast could not prove `search 0 = 8`.
  direct check: stopped at `search`, a partial definition
  symbolic evaluation: stopped at `search`, a partial definition
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : search 0 = 8 := by certified_decide +fast

/--
error: certified_decide +fast could not prove `System.Platform.numBits = 64`.
  direct check: stopped at `System.Platform.numBits`, the word size of the platform (32 or 64)
  symbolic evaluation: the decision is `false` where a word has 32 bits, and `true` where it has 64
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : System.Platform.numBits = 64 := by certified_decide +fast

/--
error: certified_decide +fast could not prove `secret = 0`.
  direct check: stopped at `secret`, an opaque constant
  symbolic evaluation: stopped at `secret`, an opaque constant
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : secret = 0 := by certified_decide +fast

opaque byte : UInt8

/--
error: certified_decide could not prove `byte = 3`.
  direct check: stopped at `byte`, an opaque constant
  symbolic evaluation: stopped at `byte`, an opaque constant
  rewriting: no rule applies
  C: certify states no total correctness claim for the root CertiLean.Tactic.DecideTests.Reasons._example.certified_decide_1: the kernel rejects the statement: (kernel) application type mismatch…
  C, with the literals as parameters: the decision function has no total correctness certificate: calls: the body of CertiLean.Tactic.DecideTests.Reasons._example.certified_decide_1: the returned value is not that of the Lean function by definition, and there is no proof that the two are equal
For the full reasons, use `certified_decide +verbose`.
-/
#guard_msgs in
example : byte = 3 := by certified_decide

/--
error: certified_decide +fast could not prove `(List.range 100).length = 99 + secret`.
  rewriting: the rules leave `100 = 99 + secret` (direct check: stopped at `secret`, an opaque constant; symbolic evaluation: stopped at `secret`, an opaque constant)
  direct check: stopped at `secret`, an opaque constant
  symbolic evaluation: stopped at `secret`, an opaque constant
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : (List.range 100).length = 99 + secret := by certified_decide +fast

/--
error: certified_decide +fast could not prove `Even 4`.
  direct check: stopped at `instDecidableEven`, whose value comes from the axiom `Classical.choice`
  symbolic evaluation: stopped at `instDecidableEven`, whose value comes from the axiom `Classical.choice`
  rewriting: no rule applies
For the full reasons, use `certified_decide +fast +verbose`.
-/
#guard_msgs in
example : Even 4 := by certified_decide +fast

end CertiLean.Tactic.DecideTests.Reasons
