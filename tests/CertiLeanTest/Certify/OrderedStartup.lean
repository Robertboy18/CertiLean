/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim.Report

/-! # Direct assignment after a once initializer in a heap with static closures -/

namespace CertiLeanTest.Certify.OrderedStartup

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

#assert_axioms FilledCellRuns.replayFrom
#assert_axioms OnceStatics.of_indexedCells OnceStatics.distinctIdentifiers
#assert_axioms InitializerOrder.Ready.stages InitializerOrder.Begins.launch InitializerOrder.Stages.launch
#assert_axioms InitializersRun.stages AssignmentStages.run InitializerOrder.runStages
  Closing.Input.constantStartAt CellBuilder.stagesFor CellBuilder.orderedStages CellBuilder.marksOfWidths
  CellBuilder.orderedReplay_sound CellBuilder.orderedSource
  OrderedBuilderRuns.checked OrderedBuilderRuns.onGraph

/-- Its direct initializer reads an earlier lazy integer literal. -/
@[noinline] def signed : Int := 59

/-- Read the initialized value and the statically allocated function in the same call. -/
def read (n : Int) := (n + signed, Nat.succ)

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean read

#assert_axioms read.certified.refines_initial_cells read.certified.refines_graph

run_meta do
  let env ← getEnv
  -- Both projected initializer theorems must retain their own public statements.
  let group := (← getConstInfo ``read.certified.init.refinements).type
  let scope := ``read ++ `certified.initAt
  let lazyInit ← getConstInfo (scope ++ ``signed ++ `_closed_0.certified.refines)
  let direct ← getConstInfo (scope ++ ``signed ++ `certified.refines)
  unless group == mkAnd lazyInit.type direct.type do
    throwError "unexpected joint initializer statement"
  let claim := ``read.certified.refines_initial_cells
  let initial := (← getConstInfo claim).type
  let graph := (← getConstInfo ``read.certified.refines_graph).type
  unless initial.isAppOf ``OrderedBuilderRuns && graph.getForallBody.isAppOf ``OrderedBuilderRun do
    throwError "unexpected claim {initial} or {graph}"
  unless CertiLeanCertify.initializerCells? env initial.getAppArgs ==
      some #[``signed ++ `_closed_0, ``signed] do
    throwError "unexpected order"
  for key in [claim, ``read.certified.refines_graph] do
    unless (CertiLeanCertify.claimReport env key).1 == some #[] do
      throwError "the initializer proof has remaining premises at {key}"

-- The integer initializer works beside unrelated statics on every starting heap.
example (value : Name → CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) :
    (CellReplay.run 512 [``Nat.succ] value state read.certified.once_units).isSome = true := by rfl

-- Replay cannot overwrite a name provided by the original static table.
example (value : Name → CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) (unit : CellUnit) :
    CellReplay.run 512 [unit.cell.1] value state [unit] = none := by
  simp [CellReplay.run, CellReplay.runWith]

-- Dropping the lazy integer from the replay must leave the direct slot unreadable.
example : read.certified.direct_units.map (fun u => u.cells.map Prod.fst) =
    [[``signed ++ `_closed_0]] := by rfl

example : CellReplay.runWith (CellBuilder.orderedReplay 0 512) 512 [] (fun _ => .erased)
    .empty read.certified.direct_units = none := by rfl

/-- Calls a caller-supplied function with the value of the direct slot. -/
def apply (f : Int → Nat) := (f signed, Nat.succ)

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean apply

#assert_axioms apply.certified.refines_initial_cells apply.certified.refines_graph

run_meta do
  let env ← getEnv
  for key in [``apply.certified.refines_initial_cells, ``apply.certified.refines_graph] do
    unless (CertiLeanCertify.claimReport env key).1 == some #[CertiLeanCertify.nestedClosuresPremise] do
      throwError "missing the caller's closure obligation at {key}"

end CertiLeanTest.Certify.OrderedStartup
