/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The contract module route with the `Int` arithmetic of `lean.h`

A body that calls another function of its C file whose body calls `Int.add` (the inline
`lean_int_add` of `lean.h`) is on neither the module route nor the single-declaration contract
route. The contract module route (`Tactic.Certify.ContractModule`) takes its module when the bodies
call the `Int` arithmetic whose calls build their results, at the LP64 header, without count steps
and without the Nat arithmetic: the lowered `lean_int_add` is a call target, the function map is
`Closing.Input.contractModuleFunctionsInt`, and the claim is `EndToEnd.IntArithModuleCallRefines`,
from `Closing.Input.CalleeEntryReady.intArithModuleCallRefines_linked`, for every module of the
route; `callsAddPair` is one example. When the bodies read closed terms through their once cells,
the claim is `EndToEnd.IntArithOnceModuleCallRefines` at every value of the cells, from
`Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefines_linked`; `callsAddTwo` is one example.

* `addPair` (`x + y`) is certified on the single-declaration contract route
  (`EndToEnd.IntArithCallRefines`); `callsAddPair` calls it and is certified with it as one module:
  `callsAddPair.certified.refines` is `EndToEnd.IntArithModuleCallRefines` over the module of
  `callsAddPair` and its member `addPair`, with the selection of the kind `Int.add` (the instance
  of every premise of `intArithModuleCallRefines_linked`).
* `addTwo` (`n + 2`) reads the closed term of the literal `2` (`addTwo._closed_0`) through its
  once cell: `callsAddTwo`, which calls it, is certified with it as one module, with the table
  `callsAddTwo.certified.cells` of the cell, and `callsAddTwo.certified.refines` is
  `EndToEnd.IntArithOnceModuleCallRefines` at every value of the cell. The initializer of the
  cell converts the literal with `lean_nat_to_int`, whose `lean_unbox` has a contract, so the call
  route takes it at the runtime interfaces of the claim, not at the dispatcher:
  `callsAddTwo.certified.refines_initial_closed` is `EndToEnd.ContractOnceClosedCellRunsAt`, the run
  from the initial memory with the value that the initializer returns stored in the cell, with no
  premise.
* The negative: `callsBoth` calls `addTwoN` (`Nat.add`) and `addTwoI` (`Int.add`). The claim has the
  contracts of one family, so the route takes the module with the Nat arithmetic only, and the
  member `addTwoI` keeps a hole at its `Int.add` call: this route rejects `callsBoth` at
  G (residual), and its rejection names the member. The counted route of the last passes
  (`Tactic.Certify.CountedRoute`) has the contracts of both families and certifies it.
-/

namespace CertiLeanTest.Certify.IntArithModule

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family Contract.IntArith.family)

/-- The sum of two integers: a call of `Int.add`. -/
@[noinline] def addPair (x y : Int) : Int := x + y

/-- A call of `addPair`. -/
def callsAddPair (x y : Int) : Int := addPair x y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callsAddPair

/-- `callsAddPair.certified.refines` is the claim of the route over the module of `callsAddPair` and
its member `addPair`. -/
example :
    CertiLean.EndToEnd.IntArithModuleCallRefines callsAddPair.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [callsAddPair.certified.input,
          callsAddPair.certified.callee.CertiLeanTest.Certify.IntArithModule.addPair.input])
      callsAddPair.certified.function callsAddPair.certified.declaration callsAddPair.certified.code :=
  callsAddPair.certified.refines

/-- A sum with a small integer literal: a read of the closed term of `2` and a call of `Int.add`. -/
@[noinline] def addTwo (n : Int) : Int := n + 2

/-- A call of `addTwo`. -/
def callsAddTwo (n : Int) : Int := addTwo n

-- The member `addTwo` reads a closed term through its once cell.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callsAddTwo

-- The claim of `callsAddTwo` over the module of `callsAddTwo` and `addTwo`, at every value of the
-- once cell of the closed integer.
example := (callsAddTwo.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.IntArithOnceModuleCallRefines callsAddTwo.certified.program ⟨_, value⟩ _
    callsAddTwo.certified.function _ _)

-- The principal claim of `callsAddTwo`: the run from the initial memory with the value that the
-- initializer of its cell returns stored in the cell, paired with the run of the initializer at
-- the runtime interfaces of the claim.
example := (callsAddTwo.certified.refines_initial_closed :
  CertiLean.EndToEnd.ContractOnceClosedCellRunsAt
    (CertiLean.Tactic.Header.IntArithRun.extend
      (CertiLean.EndToEnd.dispatcher callsAddTwo.certified.program))
    callsAddTwo.certified.program callsAddTwo.certified.record.internalized.declarations.toList _ _ _
    _ callsAddTwo.certified.function _ _)

/-- A Nat sum with a small literal: a call of `Nat.add`. -/
@[noinline] def addTwoN (n : Nat) : Nat := n + 2

/-- An `Int` sum with a small literal: a call of `Int.add`. -/
@[noinline] def addTwoI (i : Int) : Int := i + 2

/-- Calls of both. -/
def callsBoth (n : Nat) (i : Int) : Nat × Int := (addTwoN n, addTwoI i)

-- The module has both families: the route takes the Nat arithmetic only, and the member `addTwoI`
-- keeps a hole at `Int.add`.
/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.IntArithModule.callsBoth (witness hole, without node checks): let _x.11 := CertiLeanTest.Certify.IntArithModule.addTwoN n.9; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness once 0 (hole) of the member CertiLeanTest.Certify.IntArithModule.addTwoI has holes under the contract profile
-/
#guard_msgs (drop warning, all) in
certilean_before_passes callsBoth

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callsBoth

example :=
  (callsBoth.certified.refines :
    ∀ value, _ → CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries ++ Contract.IntArith.family.entries))

end CertiLeanTest.Certify.IntArithModule
