/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on roots that call a self-recursive function

The call route of `certify` (`Tactic.Certify.Calls`) proves the `Computes` theorem of each
function that the root reaches, callees first (`Calls.callOrder`), by a derivation that decides
every branch from the values of the arguments or splits on its conditions.

* `reachesZero` and `sumDown` call themselves in tail position, which Lean 4.37's emitter writes as
  assignments of the parameters and `goto _start` (`EmitC.Direct.emitTailCall`): their
  `Computes` theorems, for every argument, are by well-founded induction on the relation of the
  recursion (`Calls.computesLoopTheoremAt`, `Runtime.Header.Inline.computes_of_callsReturn_loop`),
  of one parameter (`WellFounded.Nat.fix`) and of two (`sumDown._unary`, `WellFounded.fix`);
* `swapDown` calls itself with its first two parameters swapped, so assigning the arguments in
  order would overwrite `x` before the assignment of `y` reads it: the emitter assigns them
  through `_tmp_` locals in a block (`EmitC.Direct.overwritesLaterParameter`), and the same
  induction, of three parameters, covers that block;
* `parity` calls itself outside tail position, so its C function calls itself. The decision
  function of `parity 3 = true`, with the literal `3` as a parameter, has no total correctness claim (its
  call graph is recursive), so `certified_decide` takes the root route: the root of the goal is
  certified on the closure route (`root.certified.closureComputes`), and `parity 4 = true` is
  rejected, its certified program returning `false`.
-/

namespace CertiLean.Tactic.DecideTests.SelfCalls

open Lean

/-- Whether counting down from `x` by one reaches `0` (always `true`), by a self call in tail
position; not inlined. -/
@[noinline] def reachesZero (x : UInt8) : Bool :=
  if h : x = 0 then true else reachesZero (x - 1)
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
  rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

set_option certified.kernelShare 0 in
example : reachesZero 3 = true := by certified_decide

/-- The sum `acc + x + (x - 1) + ... + 1` (modulo `2 ^ 8`), by a self call in tail position on two
parameters; not inlined. -/
@[noinline] def sumDown (x acc : UInt8) : UInt8 :=
  if _h : x = 0 then acc else sumDown (x - 1) (acc + x)
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun e => _h (UInt8.toNat_inj.mp (by simpa using e))
  rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

set_option certified.kernelShare 0 in
example : sumDown 3 1 = 7 := by certified_decide

/-- `x` when `n` is even and `y` when it is odd: `n` swaps of `x` and `y`, by a self call in tail
position that permutes its parameters; not inlined. -/
@[noinline] def swapDown (x y n : UInt8) : UInt8 :=
  if h : n = 0 then x else swapDown y x (n - 1)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
  rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

set_option certified.kernelShare 0 in
example : swapDown 3 5 3 = 5 := by certified_decide

/-- Whether `x` is odd, by a self call outside tail position; not inlined. -/
@[noinline] def parity (x : UInt8) : Bool :=
  if h : x = 0 then false else !parity (x - 1)
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
  rw [UInt8.toNat_sub_of_le] <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

set_option certified.kernelShare 0 in
/-- The root of this goal calls `parity`, which calls itself outside tail position. -/
theorem parity_fact : parity 3 = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.SelfCalls.parity_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms parity_fact

-- The total correctness claim and the observation of the root of `parity_fact` are on the closure route.
run_meta do
  for fact in [``parity_fact] do
    let root := fact ++ `certified_decide_1_1
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    for claim in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains claim do
        throwError "the proof of {fact} does not use {claim}"
      let .thmInfo claimInfo ← getConstInfo claim | throwError "{claim} is not a theorem"
      for used in [root ++ `certified ++ `closureComputes] do
        unless claimInfo.value.getUsedConstants.contains used do
          throwError "{claim} is not on the closure route: it does not use {used}"

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests.SelfCalls._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : parity 4 = true := by certified_decide (share := 0)

end CertiLean.Tactic.DecideTests.SelfCalls
