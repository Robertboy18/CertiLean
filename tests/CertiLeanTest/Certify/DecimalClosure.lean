/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# Closures that initializers build after a decimal constant

The initializer of a `Nat` literal from `2 ^ 64` on reads a string of the C file, so it runs first, in
the initial memory. It allocates no closure, so its certificate holds at every map of the code
pointers (`Runtime.DecimalStart`), and the initializers after it can build closures.

* `choose` compares its argument with `2 ^ 64` and returns a pair whose initializer builds a closure;
* `pick` returns a function that the C file stores as a static object;
* `total` reads the pair of `choose` and applies its function.
-/

namespace CertiLeanTest.Certify.DecimalClosure

open Lean Meta CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete

#assert_axioms Runtime.decimal_marksFrom Runtime.InitializerOrder.FirstCell.launch
  CellBuilder.DecimalOrdered.launch StartupBuilderRuns.of_launch StartupBuilderRuns.onGraph
  DecimalBuilderRuns.checked DecimalBuilderRuns.onGraph

/-- A constant that an initializer computes. -/
@[noinline] def offset : Int := 59

/-- Adds a number to an earlier one. -/
@[noinline] def shift (k n : Int) : Int := k + n

/-- Its initializer builds a closure that keeps the value of `offset`. -/
@[noinline] def shifted : (Int → Int) × Nat := (shift offset, 3)

/-- Returns the pair with the closure beside the comparison with `2 ^ 64`. -/
def choose (n : Nat) : Bool × (Int → Int) × Nat := (18446744073709551616 ≤ n, shifted)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean choose

/-- Checks that the claim of `f` from the initial memory has the premises `expected`, and that the
report says how the first call reads its constant. -/
def checkClaim (f : Name) (expected : Array String) : MetaM Unit := do
  let env ← getEnv
  let claim := f ++ `certified.refines_initial_cells
  let type := (← getConstInfo claim).type
  let .forallE _ _ (.forallE _ runtime body _) _ := type | throwError "unexpected claim {type}"
  unless runtime.isAppOfArity ``RouteRuntime 4 && body.isAppOf ``DecimalBuilderRuns &&
      body.getArg! 0 == .bvar 1 do throwError "unexpected claim {type}"
  let (premises, scope) := CertiLeanCertify.claimReport env claim
  unless premises == some expected do throwError "unexpected premises {premises}"
  unless (scope.splitOn "lean_cstr_to_nat").length == 2 do throwError "unexpected scope {scope}"

run_meta checkClaim ``choose #[]

open CertiLean.CompCert.V318 in
/-- The claim itself says that the first step fills a cell with the constant: its calls hold for no
other order. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {inits : List (Name × Clight.Ident)} {value : Name → CertiLean.Runtime.Value}
    {order : Runtime.InitializerOrder} {memory last : Memory.State}
    (calls : DecimalCalls program runtime inits value order memory last) :
    ∃ u rest, order = .fill u rest ∧ Runtime.decimalBody u.code = true := by
  cases order with
  | fill u rest => exact ⟨u, rest, rfl, calls.1⟩
  | done | assign => exact calls.elim

/-- Whether a body builds a closure in its first assignments. -/
def buildsClosure : Compiler.LCNF.Code .impure → Bool
  | .let d rest => (d.value matches .pap ..) || buildsClosure rest
  | .inc _ _ _ _ rest => buildsClosure rest
  | _ => false

-- The constant comes first and a later initializer builds the closure.
example : (choose.certified.once_units.map (buildsClosure ·.code)).head? = some false := by
  decide +kernel

example : choose.certified.once_units.any (buildsClosure ·.code) = true := by decide +kernel

/-- Returns a function beside the comparison with `2 ^ 64`. -/
def pick (n : Nat) : Bool × (Nat → Nat) := (18446744073709551616 ≤ n, Nat.succ)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pick

-- The closure is an object of the initial heap here, and no initializer builds one.
run_meta checkClaim ``pick #[]

example : pick.certified.once_units.any (buildsClosure ·.code) = false := by decide +kernel

/-- Applies the function of the pair below `2 ^ 64` and returns `offset` from there on. -/
def total (n : Nat) (k : Int) : Int := if 18446744073709551616 ≤ n then offset else shifted.1 k

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean total

-- A function that applies closures keeps the premise on the closures of other functions, and no other.
run_meta checkClaim ``total #[CertiLeanCertify.nestedClosuresPremise]

end CertiLeanTest.Certify.DecimalClosure
