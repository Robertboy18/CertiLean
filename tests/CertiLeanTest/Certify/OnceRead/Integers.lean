/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Once reads of closed integers

The once route (`Tactic.Certify.Once`, fragment `once`; `Certify/OnceRead.lean`) does not take
`onceThenMul`, whose body after the read of a closed integer through `lean_obj_once` multiplies
(`Int.mul`, a node its search has no case for); the contract route at once reads takes it, with the
claim `EndToEnd.IntArithOnceCallRefines`
(`Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked`), which holds for every body of
the route with `Int` arithmetic after once reads: `onceThenMul`, `onceThenDiv` (a truncated
quotient, `Int.tdiv`) and the `onceKeysThenMul` of `Certify/OnceRead.lean` are examples.

The once route takes `pairBig`, whose body reads a closed integer and allocates a pair. It has no
call target, so it does not take `callsPairBig`, whose body calls `pairBig`: the warm module route
takes the module of both, with the claim `Closing.WarmModuleCallRefinesAt` under
`Closing.TablesWarm` at the tables of the module's ground statics and once cells
(`f.certified.tables_statics`, `f.certified.tables_cells`). It takes `staticAndClosed`, whose body
reads the ground static `sevens` and a closed integer: `f.certified.body_ready` is certified at the
ground statics `f.certified.statics` and the cells `f.certified.cells`, and `f.certified.refines`
states `EndToEnd.WarmCallRefines` over the stored values of both tables
(`StaticValues.storedWithCells`), compiler IR → C refinement under the premises that the caller
world places the statics (`StaticValues.Placed`) and that the once cells read are warm
(`OnceStatics.Warm`; `Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines`). It takes `paren`,
with the text of `Std.Format.paren` (Init.Data.Format.Basic), whose body reads two ground statics,
the static objects of the texts, beside a closed term through `lean_obj_once`, by the same theorem.
It does not take `staticThenMul`, whose body reads `sevens` and the closed integer and multiplies:
this route rejects it before the kernel evaluation at the hole after the reads, the `Int.mul`, and
the counted route (`Tactic.Certify.CountedRoute`), one of the last passes, certifies it.
-/

namespace OnceRead

/-- A product with a closed integer: the body reads the closed term of the literal through
`lean_obj_once`, then multiplies. -/
def onceThenMul (n : Int) : Int := n * 100000000000000000000

/-- The text of `Std.Time.Millisecond.Offset.toHours` (Std.Time.Time.Unit.Basic): a truncated
quotient by a closed integer, which the body reads through `lean_obj_once`. -/
def onceThenDiv (offset : Int) : Int := offset.tdiv 3600000

/-- A pair with a closed integer: the body reads the closed term of the literal through
`lean_obj_once` (the closed term `onceThenMul._closed_1`, which the compiler shares), then allocates
the pair. -/
@[noinline] def pairBig (n : Int) : Int × Int := (n, 100000000000000000000)

/-- A call of `pairBig`: the body calls a function of the module whose body reads a closed term. -/
def callsPairBig (n : Int) : Int × Int := pairBig n

/-- A constant with a ground static, as `Array.replicate 3 7`. -/
def sevens : Array Nat := Array.replicate 3 7

/-- A triple of a ground static and a closed integer: the body reads `sevens` through its static
and the closed term of the literal through `lean_obj_once`. -/
def staticAndClosed (n : Int) : Array Nat × Int × Int := (sevens, n, 100000000000000000000)

/-- A pair of a ground static and a product with a closed integer: the body reads `sevens` and the
closed term of the literal, then multiplies. -/
def staticThenMul (n : Int) : Array Nat × Int := (sevens, n * 100000000000000000000)

/-- The text of `Std.Format.paren`: the body reads the ground statics of the texts beside the
closed term of the nesting width. -/
def paren (f : Std.Format) : Std.Format :=
  Std.Format.group
    (Std.Format.nest (String.length "(") (Std.Format.text "(" ++ f ++ Std.Format.text ")"))

end OnceRead

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceThenMul

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceThenDiv
#assert_axioms OnceRead.onceThenDiv.certified.refines OnceRead.onceThenDiv.certified.total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.pairBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.callsPairBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.staticAndClosed

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of OnceRead.staticThenMul (witness read (read (hole)), without node checks): let _x.11 := Int.mul n.8 _uniq.10; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes OnceRead.staticThenMul

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.staticThenMul

example := (OnceRead.staticThenMul.certified.refines : ∀ value, _ →
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ .none false
    (CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family.entries))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.paren

#check @OnceRead.pairBig.certified.refines

example := (OnceRead.callsPairBig.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ OnceRead.callsPairBig.certified.tables_statics
      OnceRead.callsPairBig.certified.tables_cells value) _ _ _ _ _ _ _ _)

#check @OnceRead.staticAndClosed.certified.refines

#check @OnceRead.paren.certified.refines

-- The claim from the initial memory on the contract route at once reads (`ContractCells.add` at
-- the module of the declaration alone): at the closed integer `3600000` of `onceThenDiv`, certify
-- states `refines_initial_closed` with the head `ContractOnceClosedCellRuns`, over the `Int`
-- arithmetic runtime of its claim `IntArithOnceCallRefines`.
open Lean in
run_meta do
  let some info := (← getEnv).find? `OnceRead.onceThenDiv.certified.refines_initial_closed
    | throwError "certify stated no initial claim at the closed integer of OnceRead.onceThenDiv"
  unless info.type.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ContractOnceClosedCellRuns &&
      info.type.getAppArgs[0]!.getAppFn.constName? ==
        some ``CertiLean.Tactic.Header.IntArithRun.extend do
    throwError "the initial claim of OnceRead.onceThenDiv is not a ContractOnceClosedCellRuns claim"
