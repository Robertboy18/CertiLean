/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Form

namespace CertiLeanTest.Certify.CellGraph

open Lean CertiLean.EndToEnd CertiLeanCertify

/-- Keep the initializer as a separate call. -/
@[noinline] def twice (xs : List Bool) : List Bool :=
  match xs with
  | [] => []
  | b :: rest => b :: b :: rest

/-- Read the caller array and a cached list in the same branch. -/
def readAt (xs : Array (List Bool)) (i : Nat) (rest : List (List Bool)) : List (List Bool) :=
  match rest with
  | [] => [twice (twice [true, false])]
  | a :: tail =>
    let head := if h : i < xs.size then xs[i] else a
    head :: twice (twice [true, false]) :: tail

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readAt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
#assert_axioms readAt.certified.refines_graph

run_meta do
  let claim := (← getConstInfo ``readAt.certified.refines_graph).type
  unless claim.getForallBody.getAppArgs.back!.isAppOf ``AfterCells.graphs do
    throwError "expected a graph after initialization"
  let some form := claimForm? (← getEnv) claim
    | throwError "unrecognized initializer graph"
  unless form.covers .arrays && form.premises.isEmpty &&
      form.reached?.any (·.predicate == "HeapGraph") do
    throwError "missing graph claim after initialization"

end CertiLeanTest.Certify.CellGraph
