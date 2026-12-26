/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report

/-! # Allocating initializer calls

The first literal above the tagged range uses both the allocating
`lean_uint64_to_nat` call and the big argument of the signed conversion.
A cell with the name of an extern must never be used as that conversion.
-/

namespace CertiLeanTest.Certify.NumberCells

open Lean CertiLean.EndToEnd

/-- The returned result depends on the wide literal through two later cells. -/
def boundary : Int64 := -Int64.ofNat 0x8000000000000000

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boundary

-- An actual source execution, independently of an assumed table of warm cells.
example := (boundary.certified.refines_initial_cells :
  ∀ base, RouteRuntime boundary.certified.again.program base .none
    (CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.BigWord.entries) →
    NumberInit.Runs base _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms boundary.certified.refines_initial_cells

/-- The caller may pass an arbitrary integer, even with the wide cached bound. -/
def withBound (n : Int) (rest : List Int64) : Int × List Int64 :=
  match rest with
  | [] => (n, [boundary])
  | a :: xs => (n, a :: boundary :: xs)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean withBound

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms withBound.certified.refines_graph

run_meta do
  let graph := ``withBound.certified.refines_graph
  let type := (← getConstInfo graph).type.getForallBody
  unless type.isAppOf ``NumberInit.Runs && type.getAppArgs.back!.isAppOf ``AfterCells.graphs do
    throwError "expected the graph proof over the initialized heap"
  unless (CertiLeanCertify.claimReport (← getEnv) graph).1 == some #[] do
    throwError "numeric initialization left a premise on the caller graph"

-- Even a correctly represented operand cannot justify calling a shadowed extern.
example (q : NumberInit.Cast) (stored : Name → Option CertiLean.Runtime.Value)
    (s : CertiLean.Runtime.State) (v : CertiLean.Runtime.Value)
    (shadowed : stored q.name = some v) : q.eval stored s = none := by
  unfold NumberInit.Cast.eval
  cases stored q.cell <;> simp [shadowed]

end CertiLeanTest.Certify.NumberCells
