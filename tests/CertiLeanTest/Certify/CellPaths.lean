/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report

/-! # A closure application on an untaken initializer path

The reader gets an initialized claim because its helper skips a branch.
The same check cannot justify a closure call on an executed path.
-/

namespace CertiLeanTest.Certify.CellPaths

open Lean Lean.Compiler.LCNF CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)

/-- An initializer can carry this function without running it. -/
@[noinline] def add (x : Nat) : Nat := x + 1

/-- Retain the callback in the helper shared by both branches. -/
@[noinline, nospecialize] def choose (take : Bool) (f : Nat → Nat) : Nat :=
  if take then f 3 else 6

/-- The dependency takes the branch with no callback. -/
@[noinline] def left : Nat := choose false add

/-- Read the result of the helper from its cell. -/
def skip (n : Nat) : Nat := left + n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean skip

-- The ordered run uses the closure runtime for the initializer.
example := fun base runtime => (skip.certified.refines_initial_cells base runtime :
  OrderedBuilderRuns (nestedRouteBase _ _ 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

-- No heap, arity table or stored value supplies a missing callback.
example (u : CellUnit) (g : CertiLean.GlobalInfo) (stored : Name → Option CertiLean.Runtime.Value)
    (s : CertiLean.Runtime.State) (ty : Expr) (f : FVarId) (args : Array (Arg .impure)) :
    CellReplay.assignOther u g stored s ty (.fvar f args) = none := by rfl

/-- The callback skipped during initialization leaves a writable caller graph. -/
def append (dst : ByteArray) (x : UInt8) (xs : List Nat) : ByteArray × Nat :=
  match xs with
  | [] => (dst, 0)
  | _ :: _ => (dst.push x, left)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean append

/-- The reader of this cell can call a closure, unlike the initializer itself. -/
@[noinline] def seed : Nat := add 7

/-- A call through a parameter still needs a correctness proof for that callback. -/
@[noinline, nospecialize] def appendWith (f : Nat → Nat) (dst : ByteArray) (x : UInt8)
    (xs : List Nat) : ByteArray × Nat :=
  match xs with
  | [] => (dst, 0)
  | _ :: _ => (dst.push x, f seed)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean appendWith

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms append.certified.refines_graph appendWith.certified.refines_graph

run_meta do
  let env ← getEnv
  let premises := fun n => (CertiLeanCertify.claimReport env n).1
  unless premises ``append.certified.refines_graph == some #[] do
    throwError "the caller graph should supply all byte storage"
  unless premises ``appendWith.certified.refines_graph ==
      some #[CertiLeanCertify.nestedClosuresPremise] do
    throwError "the claim must keep exactly the incoming closure condition"
  unless ← CertiLeanCertify.assumesRuns ``appendWith.certified.refines_graph do
    throwError "the closure audit missed the incoming callback"
  if ← CertiLeanCertify.assumesRuns ``append.certified.refines_graph then
    throwError "the closure audit attributed a callback to the plain writer"

end CertiLeanTest.Certify.CellPaths
