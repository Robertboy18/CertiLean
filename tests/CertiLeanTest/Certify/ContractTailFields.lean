/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Self calls in tail position that pass an object to themselves

`rangeLoop` is `List.range.loop` word for word: it compares its `Nat` parameter with `0`, subtracts
`1` by `Nat.sub`, a function of the Nat arithmetic of `lean.h`, puts the difference in front of its
accumulator by a `cons` and calls itself on the difference and the `cons` in tail position. The
`cons` is no big number, so its `let`s fail `countedBigLetsModule`; the module passes
`deepSetsModule` at the lists of `deepSetsOf`, which ask a big number only of the `Nat` parameter
and of the difference (depth `0`) and nothing of the accumulator or of the `cons`. The contract
module route takes the definition alone (`Tactic.Certify.ContractModule.tailAlone`) over the
function map `Closing.Input.contractCellFunctions`, with a `hole` at the self call, and
`f.certified.refines` is `EndToEnd.DeepSetsNatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked`, which holds for every
program whose body passes the kernel checks of the route; `rangeLoop` is one example.

`doubles` puts `n + n` (`Nat.add`) in front of its accumulator: the same claim holds.
-/

namespace CertiLeanTest.Certify.ContractTailFields

/-- `List.range.loop`: the self call on `n` and `n :: acc` is in tail position. -/
def rangeLoop : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => rangeLoop n (n :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean rangeLoop

example := (rangeLoop.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

/-- The doubles of the numbers below `n` in front of `acc`: the self call on `n` and
`(n + n) :: acc` is in tail position. -/
def doubles : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => doubles n ((n + n) :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean doubles

example := (doubles.certified.refines :
  CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines _ _ _ _ _ _)

end CertiLeanTest.Certify.ContractTailFields
