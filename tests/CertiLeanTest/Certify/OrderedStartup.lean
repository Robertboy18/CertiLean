/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-! # Direct assignment after a once initializer in a heap with static closures -/

namespace CertiLeanTest.Certify.OrderedStartup

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

#assert_axioms FilledCellRuns.replayFrom
#assert_axioms FilledCellRuns.replayGround
#assert_axioms OnceStatics.of_indexedCells OnceStatics.distinctIdentifiers
#assert_axioms InitializerOrder.Ready.stages InitializerOrder.FirstCell.launch InitializerOrder.Stages.launch
#assert_axioms InitializersRun.stages AssignmentStages.run InitializerOrder.runStages
  Closing.Input.constantStartAt CellBuilder.stagesFor CellBuilder.orderedStages CellBuilder.marksOfWidths
  CellBuilder.replay_sound CellBuilder.orderedSource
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
  let initial := (← getConstInfo claim).type.getForallBody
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
  simp [CellReplay.run, CellReplay.runWith, CellReplay.runFrom, CertiLean.EmitC.NameTable.find_ofList]

-- Dropping the lazy integer from the replay must leave the direct slot unreadable.
example : read.certified.direct_units.map (fun u => u.cells.map Prod.fst) =
    [[``signed ++ `_closed_0]] := by rfl

example : CellReplay.runWith (CellBuilder.replay 0 512 fun u => .ofDecls u.calls) 512 []
    (fun _ => .erased) CertiLean.Runtime.State.empty read.certified.direct_units = none := by rfl

/-- Add a number to an earlier one. -/
@[noinline] def shift (k n : Int) : Int := k + n

/-- Its once initializer keeps the value of the direct slot in a closure. -/
@[noinline] def shifted : (Int → Int) × Nat := (shift signed, 3)

/-- Read a closure that an initializer built. -/
def readShifted (n : Int) := (n, shifted)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readShifted

#assert_axioms readShifted.certified.refines_initial_cells

/-- Whether a body starts with assignments among which one builds a closure. -/
def buildsClosure : Compiler.LCNF.Code .impure → Bool
  | .let d rest => (d.value matches .pap ..) || buildsClosure rest
  | .inc _ _ _ _ rest => buildsClosure rest
  | _ => false

-- A direct constant and a once cell with a closure of its value fill in one order.
run_meta do
  let env ← getEnv
  let claim := ``readShifted.certified.refines_initial_cells
  unless (← getConstInfo claim).type.getForallBody.isAppOf ``OrderedBuilderRuns &&
      (CertiLeanCertify.claimReport env claim).1 == some #[] do
    throwError "missing unconditional claim"

example : readShifted.certified.once_units.any (buildsClosure ·.code) = true := by decide +kernel

/-- Its boxed character is a direct constant that only the once initializer of the list reads. -/
@[noinline] def letters : List Char := ['a']

/-- Read a list whose initializer reads a direct constant. -/
def readLetters (n : Int) := (n, letters)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readLetters

#assert_axioms readLetters.certified.refines_initial_cells

-- The constant goes before the cell that reads it, although no direct initializer reads it.
run_meta do
  let env ← getEnv
  let claim := ``readLetters.certified.refines_initial_cells
  let some order := CertiLeanCertify.initializerCells? env (← getConstInfo claim).type.getForallBody.getAppArgs
    | throwError "no order in {claim}"
  let box := ``letters ++ `_closed_0._boxed_const_1
  unless order == #[box, ``letters ++ `_closed_0, ``letters] do throwError "unexpected order {order}"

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
    -- The field `closuresRun` of the report has the same obligation, for the closures of the caller alone.
    let some runs ← CertiLeanCertify.closureRuns? (← getConstInfo key).type
      | throwError "no hypothesis on closure calls at {key}"
    unless runs.hypotheses == #[``RouteForeignClosuresAt] && runs.arguments && runs.built? == some #[] do
      throwError "the hypothesis on closure calls at {key}: {runs.text}"
  -- The initializers of `readShifted` build a closure, and its reader applies none.
  for key in [``read.certified.refines_initial_cells, ``read.certified.refines_graph,
      ``readShifted.certified.refines_initial_cells] do
    if (← CertiLeanCertify.closureRuns? (← getConstInfo key).type).isSome then
      throwError "a hypothesis on closure calls at {key}"

end CertiLeanTest.Certify.OrderedStartup
