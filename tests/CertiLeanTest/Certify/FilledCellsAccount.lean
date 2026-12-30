/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The account of the step for the claim from the filled once cells

`Tactic.Certify.withFilledCells` adds to a verdict the claim from the filled once cells of the
function, when the counted route states one. The verdict and its cost are those of the decision
without that step (`Tactic.Certify.withOwnAccount`).

`account x` runs `x` on an account of its own and says what the counts of the thread show after it:
nothing, for a step that spends, one that a limit stops, one whose kernel check has a count of its
own, and one that throws. The limit of the step is the smaller of its own and the one it starts
under, and its attempts share it.

`allowance f` decides `f` as the linked retry of a publication does, with one shared allowance
(`certified.sharedHeartbeats`), first without the step and then with it. The decision spends `C`
heartbeats. The result is `kept` when the second one stays under the allowance `B`, else `dropped`. `B`
is between `C` and `C + p`, where `p` is what `CountedRoute.fills` spends to look for once cells. So the
second decision passes it when the step is on the account of the decision, also for a function that
reads no cell (`inc`). Its step checks the companion refinement of the actual C
program, so the kernel has work even though it adds no cell claim. `B` is `C + p / 2` here. For `ofVar`, whose verdict gets the claim, the second
decision is on the account of the step (`Certified.cells?`), and the costs of the verdict name the
same steps with and without it.

Under `certified.cellsHeartbeats 1` the step passes its limit: the verdict has no claim from the
filled once cells and is the one of the decision. Its costs name the step that added no claim, with
the limit that stopped it (`StepCost.notAdded`), and both reports read it there. `leftOut f n` gives
these steps of `f` under the limit of `n` thousand heartbeats, and the claims that the step proves and only a
report asks for (`unrequestedReason`).
-/

namespace CertiLeanTest.Certify.FilledCellsAccount

open Lean Elab Command Term CertiLean.EndToEnd CertiLean.Tactic CertiLean.Tactic.Certify

/-! ## The account -/

/-- Spends `n` thousand heartbeats, checking the limit after each thousand. -/
def spend (n : Nat) : TermElabM Unit := do
  for _ in [0:n] do
    IO.addHeartbeats 1000
    Core.checkMaxHeartbeats "spend"

/-- `x` on an account of its own under the limit `own` thousand, in a context with the limit `outer`
thousand (0: none): `ran`, `stopped` by a limit or `threw`, the thousands of heartbeats of `x`, and
`counted` when a count of the thread shows them after it. -/
def account (own outer : Nat) (x : TermElabM Unit) : TermElabM String := do
  let outcome : TermElabM String :=
    tryCatchRuntimeEx (do x; return "ran") fun error =>
      return if error.isRuntime then "stopped" else "threw"
  let start ← allHeartbeats
  let ownStart ← ownHeartbeatsSoFar
  let (result, spent) ← withTheReader Core.Context
    (fun context => { context with maxHeartbeats := 1000 * outer })
    (withOwnAccount (1000 * own) outcome)
  let counted := (← allHeartbeats) - start ≥ 1000 || (← ownHeartbeatsSoFar) != ownStart
  return s!"{result} {spent / 1000}{if counted then " counted" else ""}"

/-- info: ["ran 6", "ran 6", "stopped 4", "stopped 4", "stopped 4", "ran 6"] -/
#guard_msgs in
#eval show TermElabM _ from do
  return [← account 10 0 (spend 6), ← account 0 0 (spend 6), ← account 4 0 (spend 6),
    ← account 4 10 (spend 6), ← account 10 4 (spend 6), ← account 0 10 (spend 6)]

-- An error of the step, and a kernel check with a count of its own (`withOwnHeartbeats`), leave the
-- counts as they were too.
/-- info: ["threw 3", "ran 7"] -/
#guard_msgs in
#eval show TermElabM _ from do
  let checked : TermElabM Unit := do
    let counts (options : Options) := certified.sharedHeartbeats.set options false
    discard <| withOptions counts <| withOwnHeartbeats (IO.addHeartbeats 7000 : TermElabM Unit)
  return [← account 10 0 (do spend 3; throwError "an error"), ← account 10 0 checked]

/-- The most steps of one kernel check, in thousands, that Lean makes itself and that certify makes
(`kernelStepLimit`), on an account of its own under the limit `own` thousand, in a context with the
limit `outer` thousand where one check has at most `ceiling` thousand. -/
def largest (own outer ceiling : Nat) : TermElabM (Nat × Nat) :=
  withTheReader Core.Context ({ · with maxHeartbeats := 1000 * outer }) <|
    withOptions (maxHeartbeats.set · ceiling) do
      let ((lean, certify), _) ← withOwnAccount (1000 * own) (do
        return (maxHeartbeats.get (← getOptions),
          kernelStepLimit (← readThe Core.Context).initHeartbeats (← readThe Core.Context))
        : TermElabM (Nat × Nat))
      return (lean, certify)

-- A large account does not give one check more than the ceiling around it, and a small one gives it
-- less. With no ceiling the account alone bounds it.
/-- info: [(200000, 200000), (200000, 200000), (6000, 1000), (4000000, 666666)] -/
#guard_msgs in
#eval show TermElabM _ from do
  return [← largest 4000000 4000000 200000, ← largest 0 4000000 200000,
    ← largest 6000 4000000 200000, ← largest 4000000 4000000 0]

-- `ownAccountHeartbeats` counts a step that ends, and also one after which the work around it throws
-- or that throws itself, so the cost of a step before a rejection is not lost.
/-- info: (6, 3, 5) -/
#guard_msgs in
#eval show TermElabM _ from do
  let counted (x : TermElabM Unit) : TermElabM Nat := do
    let before ← ownAccountHeartbeats.get
    try x catch _ => pure ()
    return ((← ownAccountHeartbeats.get) - before) / 1000
  let step (n : Nat) (last : TermElabM Unit) : TermElabM Unit := do
    discard <| withOwnAccount 10000 (do spend n; last)
  return (← counted (step 6 (pure ())), ← counted (step 3 (throwError "an error")),
    ← counted (do step 5 (pure ()); throwError "a rejection"))

-- The attempts of a step share its limit: the second one has what the first left.
/-- info: ["stopped 10", "ran 9"] -/
#guard_msgs in
#eval show TermElabM _ from do
  let attempts (first second : Nat) : TermElabM Unit := do
    let started ← IO.getNumHeartbeats
    spend first
    let skipped := (← IO.getNumHeartbeats) - started
    withTheReader Core.Context (skipHeartbeats skipped) (spend second)
  return [← account 10 0 (attempts 6 6), ← account 10 0 (attempts 6 3)]

/-! ## The allowance of a retry -/

/-- The result of `action`, or its rejection as an error. -/
def decided {α : Type} (action : DecisionM α) : TermElabM α := do
  match ← action.run with
  | .ok a => return a
  | .error e => throwError "{e.phase}: {e.reason}"

/-- The steps of a verdict that its costs name, without the claims that it does not have (`StepCost.notAdded`):
they cost nothing, and `leftOut` shows them. -/
def steps (certified : Certified) : Array String × Array String :=
  ((certified.costs.map (·.step)).filter fun step => (step.splitOn StepCost.notAddedMark).length == 1,
    certified.kernelHeartbeats.map (·.1))

/-- What a retry of `f` under an allowance between the cost of its decision and that cost with the
search for once cells keeps, and what the step for them is charged to (see the module docstring). -/
elab "allowance " id:ident : command => liftTermElabM <| reusingChecks do
  let f ← realizeGlobalConstNoOverload id
  let (_, recording, certify) ← decided (prepareDeclaration f)
  let ready ← saveState
  let decide (cells : Bool) : TermElabM (Certified × Nat × Bool) := do
    ready.restore
    let start ← allHeartbeats
    let certified ← withOptions (certified.sharedHeartbeats.set · true) <|
      decided (certify (.old (← IO.mkRef []) cells))
    let spent := (← allHeartbeats) - start
    let ns := certileanNamespace (← getEnv) (codeName (← getEnv) f)
    return (certified, spent, (← getEnv).contains (ns ++ `refines_initial_cells))
  -- The first decision fills the caches that the others read.
  discard <| decide false
  let (without, cost, _) ← decide false
  let (_, search) ← withAllHeartbeats do
    if CountedRoute.fills (codeName (← getEnv) f) recording then trace[CertiLean.kernel] "cells"
  let (verdict, spent, claimed) ← decide true
  let some step := verdict.cells? | throwError "the step did not run"
  unless without.cells?.isNone && verdict.refines == without.refines do
    throwError "another verdict"
  let kept := spent < cost + search / 2
  let same := steps verdict == steps without
  let charged := 2000 * step.heartbeats ≥ search && step.heartbeats ≥ step.kernel.heartbeats
  if !claimed && verdict.kind == .computes then
    let ns := certileanNamespace (← getEnv) (codeName (← getEnv) f)
    let expected := mkAppN (mkConst ``CallRefines)
      #[mkConst (ns ++ `program), mkConst (ns ++ `function),
        mkConst (ns ++ `declaration), mkConst (ns ++ `code)]
    unless step.step == "refines" && (← getConstInfo (ns ++ `refines)).type == expected do
      throwError "the kernel work should prove refinement of the recorded body"
  ready.restore
  logInfo m!"{if kept then "kept" else "dropped"}, claim {claimed}, the same steps {same}, the search \
    and the claim on the account of the step {charged}, a kernel part {step.kernel.heartbeats != 0}"

/-- A function that reads no once cell. -/
def inc (x : UInt8) : UInt8 := x + 1

/--
info: kept, claim false, the same steps true, the search and the claim on the account of the step true, a kernel part true
-/
#guard_msgs in
allowance inc

/-- Linear sums. -/
inductive Sum where
  | num (k : Int)
  | add (k : Int) (x : Nat) (p : Sum)

/-- The sum of the variable `x` alone: it reads the cell of `1` and that of `.num 0`. -/
def ofVar (x : Nat) : Sum := .add 1 x (.num 0)

/--
info: kept, claim true, the same steps true, the search and the claim on the account of the step true, a kernel part true
-/
#guard_msgs in
allowance ofVar

/-! ## The limit of the step -/

/-- `ofVar`, certified with a limit of the step that it passes. -/
def limited (x : Nat) : Sum := .add 1 x (.num 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.cellsHeartbeats 1 in
certilean limited

/-- The steps that a decision of `f` leaves out when the step for more claims has `limit` thousand
heartbeats, whether the limit caused each omission, and whether the reached claim was published. -/
elab "leftOut " id:ident limit:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let (_, _, certify) ← decided (prepareDeclaration f)
  let ready ← saveState
  let certified ← withOptions (certified.cellsHeartbeats.set · limit.getNat) <|
    decided (certify (.old (← IO.mkRef []) true))
  let reached := (← getEnv).contains (f ++ `certified.refines_reached)
  ready.restore
  let left := certified.costs.toList.filterMap fun cost => do
    let (step, reason) ← cost.notAdded?
    return (step, decide ((reason.splitOn "heartbeats").length > 1))
  logInfo m!"{left}, reached {reached}"

/-- info: [(counted claims, true)], reached false -/
#guard_msgs in
leftOut ofVar 1

-- The evaluated initializer and the reached proof use the same reader.
-- The default limit publishes both claims.
/-- info: [], reached true -/
#guard_msgs in
leftOut ofVar 4000000

-- Nothing of the first decision stays for the next one.
/-- info: [], reached false -/
#guard_msgs in
leftOut inc 4000000

run_meta
  let env ← getEnv
  unless env.contains ``limited.certified.refines do throwError "the verdict is lost"
  for name in [`refines_initial_cells, `once_units, `initAt] do
    if env.constants.map₂.toList.any ((``limited ++ `certified ++ name).isPrefixOf ·.1) then
      throwError "{name} was added"

/-! ## Whether a certificate has what a step adds -/

theorem other.certified.refines_counted : True := trivial

-- The step for the counted claims has no theorem of its name. A certificate has it with any of these claims,
-- and every other step with the theorem of its name.
/-- info: [true, false, true, false] -/
#guard_msgs in
run_meta
  let has := hasStep (← getEnv)
  logInfo m!"{[has `CertiLeanTest.Certify.FilledCellsAccount.other.certified "counted claims",
    has (``limited ++ `certified) "counted claims", has (``limited ++ `certified) "refines",
    has (``limited ++ `certified) "refines_initial_cells"]}"

end CertiLeanTest.Certify.FilledCellsAccount
