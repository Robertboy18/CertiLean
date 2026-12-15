/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Self calls in tail position over the Nat arithmetic with drops

`countDown` compares its `Nat` parameter with `0` by `Nat.decEq`, subtracts `1` by `Nat.sub`, a
function of the Nat arithmetic of `lean.h`, drops the parameter and calls itself on the
difference in tail position. Its body drops a local, so the self tail module route leaves it,
and its self call is no call target of the contract module route. That route takes the
definition alone (`Tactic.Certify.ContractModule.tailAlone`) over the function map
`Closing.Input.contractCellFunctions`, which has no function at its name: the search leaves a
`hole` at the self call, and `BodyProfile.checkSelfTails` certifies it. `f.certified.refines` is
`Closing.Input.CountedDropsNatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`, which holds for
every program whose body passes the kernel checks of the route; `countDown` is one example.

`evenSteps` compares with `2` by `Nat.decLt` and subtracts `2`, and `halvings` has two
parameters, divides the first by `2` (`Nat.shiftRight` in the compiled code), adds `1` to the
second by `Nat.add` and returns a `Nat`: the same claim holds for both.
-/

namespace CertiLeanTest.Certify.ContractTailNat

/-- Whether a count down from `n` reaches `0`: the self call on `n - 1` is in tail position. -/
def countDown : Nat → Bool
  | 0 => true
  | n + 1 => countDown n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countDown

example := (countDown.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines _ _ _ _ _)

/-- Whether `n` is even, by steps of `2`: the self call on `n - 2` is in tail position. -/
def evenSteps (n : Nat) : Bool := if n < 2 then n == 0 else evenSteps (n - 2)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean evenSteps

example := (evenSteps.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines _ _ _ _ _)

/-- `acc` plus the number of halvings of `n` down to `0`: the self call on `n / 2` and `acc + 1` is
in tail position. -/
def halvings (n acc : Nat) : Nat := if n = 0 then acc else halvings (n / 2) (acc + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean halvings

example := (halvings.certified.refines :
  CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines _ _ _ _ _)

end CertiLeanTest.Certify.ContractTailNat
