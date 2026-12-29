/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.GroundVerdict

/-!
# The ground route on a batch of simple ground declarations

`groundBatch` runs the ground route on `first` and `second`, two `Name` literals, on one recording
that has both (`groundBatchRecording`, added under `groundBatchRecordName first`): the kernel
evaluates the pipeline once, the constants the route shares are under `first.certified.batch`, and
each declaration gets its `x.certified.groundRefines`; `groundVerdict?` then certifies `second` from
it without the route. A batch with `taken`, under whose `groundRead` name the module has a
definition, fails, and adds no constant of the route.
-/

namespace CertiLeanTest.Program.GroundBatch

open Lean Elab Term CertiLean.Tactic.Certify

/-- A `Name` literal, a simple ground declaration. -/
def first : Lean.Name := `batch.first

/-- A second `Name` literal. -/
def second : Lean.Name := `batch.second

/-- A static value whose layout can be read directly from the source. -/
def text : String := "batch"

/-- A third `Name` literal. -/
def third : Lean.Name := `batch.third

/-- A fourth `Name` literal. -/
def taken : Lean.Name := `batch.taken

/-- A definition under the name of the read that the ground route adds for `taken`. -/
def taken.certified.groundRead : Nat := 0

/-- The ground route on the batch `targets`: their recording, added under
`groundBatchRecordName` of the first, then `groundBatch`. -/
def runBatch (targets : Array Name) : TermElabM (Except String (Array Name)) := do
  let recordName ← addRecordingConstant (← groundBatchRecording targets)
    (groundBatchRecordName targets[0]!)
  groundBatch recordName (← evalRecording recordName) targets

-- A checked static layout gives an initial-memory theorem, without claiming
-- that there is a callable function or treating every layout as source data.
run_elab do
  let .ok _ ← runBatch #[``text] | throwError "failed to check the static string"
  let recording ← evalRecording (groundBatchRecordName ``text)
  let .ok (some (.ok result)) ← (groundVerdict? ``text recording).run
    | throwError "missing verdict for the static string"
  unless result.total?.isNone && result.totalReason?.isSome &&
      (← getEnv).contains (``text ++ `certified ++ `groundValue) do
    throwError "expected a source value in initial memory and no total call"

-- The batch certifies both declarations.
/-- info: certified: [CertiLeanTest.Program.GroundBatch.first, CertiLeanTest.Program.GroundBatch.second] -/
#guard_msgs in
run_elab do
  match ← runBatch #[``first, ``second] with
  | .ok names => logInfo m!"certified: {names}"
  | .error reason => logInfo m!"error: {reason}"

-- The shared evaluation, ground table, and decoded statics with the positions of the targets
-- are under `first.certified.batch`; each declaration has its refinement, and
-- `first.certified.record`, the recording of `first` alone, is still free.
/-- info: [true, true, true, true, true, false] -/
#guard_msgs in
run_elab do
  let env ← getEnv
  logInfo m!"{[``first ++ `certified ++ `batch ++ `groundEvaluation_eq,
    ``first ++ `certified ++ `batch ++ `groundTable,
    ``first ++ `certified ++ `batch ++ `groundShapes,
    ``first ++ `certified ++ `groundRefines, ``second ++ `certified ++ `groundRefines,
    ``first ++ `certified ++ `record].map env.contains}"

/--
info: 'CertiLeanTest.Program.GroundBatch.second.certified.groundRefines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second.certified.groundRefines

-- `groundVerdict?` certifies `second` from the refinement the batch added.
/-- info: groundConstant CertiLeanTest.Program.GroundBatch.second.certified.groundRefines -/
#guard_msgs in
run_elab do
  let recording ← evalRecording (groundBatchRecordName ``first)
  match ← (groundVerdict? ``second recording).run with
  | .ok (some (.ok certified)) => logInfo m!"{certified.fragment} {certified.refines}"
  | _ => logInfo "not certified"

-- A batch where the route fails on `taken` adds no constant of the route, for `third` neither.
/--
info: error: (kernel) constant has already been declared 'CertiLeanTest.Program.GroundBatch.taken.certified.groundRead'
---
info: [false, false, false, false, false]
-/
#guard_msgs in
run_elab do
  match ← runBatch #[``third, ``taken] with
  | .ok names => logInfo m!"certified: {names}"
  | .error reason => logInfo m!"error: {reason}"
  let env ← getEnv
  logInfo m!"{[``third ++ `certified ++ `batch ++ `groundEvaluation_eq,
    ``third ++ `certified ++ `batch ++ `groundTable, ``third ++ `certified ++ `batch ++ `groundShapes,
    ``third ++ `certified ++ `groundRead,
    ``third ++ `certified ++ `groundRefines].map env.contains}"

end CertiLeanTest.Program.GroundBatch
