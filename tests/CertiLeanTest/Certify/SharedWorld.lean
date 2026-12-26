/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.World
import CertiLeanCertify.Main

/-!
# The counted claim for a second root of a shared world

The last checks are on the report. The claim over the shared world stands when a limit stops the step
that takes it to the memories of callers, and `notAdded` then names that step and not the shared world.
The claim from the static objects of the module does not need that step.
-/

namespace CertiLeanTest.Certify.SharedWorld

open Lean Elab Command CertiLean.Tactic.Certify CertiLeanCertify

def runFirst (f : Nat → Nat) (n : Nat) := f n
def runSecond (g : Nat → Nat) (n : Nat) := g (g n)
def testZero (n : Nat) := n == 0

run_cmd do
  let first := ``runFirst
  let second := ``runSecond
  let test := ``testZero
  let boxed := Compiler.LCNF.mkBoxedName test
  let .ok (names, claims) ← liftTermElabM <| (do
      let (_, recording, _) ← prepareDeclaration first none [second, test, boxed]
      let (f, roots) ← RouteWorld.select recording [first, second, test, boxed]
      RouteWorld.certifyWorld f recording roots).run
    | throwError "no shared world"
  unless names.contains second && names.contains boxed && !names.contains test &&
      claims.lookup second == some (first ++ `certified.callee ++ second ++ `refines_world) do
    throwError "unexpected closure domain {names} or member claims {claims}"

#assert_axioms runFirst.certified.callee.CertiLeanTest.Certify.SharedWorld.runSecond.refines_world

-- A previously checked program suffices, including the boxed function and
-- excluding the scalar signature. Its ordinary certificate remains available.
run_cmd do
  let first := ``runFirst
  let names ← liftTermElabM <| RouteWorld.localClaims first (first ++ `localWorld)
    (first ++ `certified.refines)
  unless names.contains ``runSecond && names.contains (Compiler.LCNF.mkBoxedName ``testZero) &&
      !names.contains ``testZero do
    throwError "unexpected local closure domain {names}"
  let info ← getConstInfo (first ++ `localWorld.program_runs)
  unless info.type.getForallBody.isAppOf ``CertiLean.EndToEnd.CountedStaticReachedRunsAt &&
      info.type.getUsedConstants.contains ``CertiLean.CompCert.V318.Concrete.Runtime.codePointerMap &&
      !info.type.getUsedConstants.contains ``CertiLean.EndToEnd.RouteForeignClosuresAt do
    throwError "unexpected local run claim"

#assert_axioms runFirst.localWorld.refines_world runFirst.localWorld.program_runs

-- The shared program admits a callback from a second root, on every caller graph.
run_cmd liftTermElabM do
  let ns := ``runFirst ++ `localWorld
  RouteWorld.callerClaim ns ``runFirst.certified.refines_built false
  discard <| RouteWorld.graphOfWorld ns (ns ++ `refines_world) (ns ++ `graph_runs)
  let info ← getConstInfo (ns ++ `graph_runs)
  unless info.type.getForallBody.isAppOf ``CertiLean.EndToEnd.GraphRuns &&
      info.type.getUsedConstants.contains (ns ++ `world) &&
      !info.type.getUsedConstants.contains ``CertiLean.EndToEnd.RouteForeignClosuresAt do
    throwError "unexpected graph world claim"

#assert_axioms runFirst.localWorld.graph_runs

/-- The report of `f` after `withSharedClaims` on its claim `claim` over the shared world of the certificate
`ns`, with `heartbeats` thousand heartbeats for each step (0 for no limit): whether its field
`closureWorld` has the claim, the roles of the claims that it lists, and its steps `notAdded`, where the
reason `heartbeats` stands for a limit. -/
def reported (f ns claim : Name) (heartbeats : Nat) :
    TermElabM (Bool × List String × List (String × String)) := do
  let entry : Entry := {
    name := f, externs := #[], others := #[]
    verdict := .certified {
      fragment := "contract", refines := claim.getPrefix ++ `refines, returns? := none
      axioms := #[], kernelHeartbeats := #[], costs := #[] } }
  let context : CertiLeanCertify.Context := {
    fileName := "SharedWorld", fileMap := default, options := {}
    maxHeartbeats := heartbeats * 1000 }
  let entry ← withSharedClaims context (← getEnv) ns
    { claim, world := ns ++ `world, functions := [f], adapted := false } entry
  let world := ((entry.json false).getObjVal? "closureWorld").bind (·.getObjValAs? String "claim")
  let failed := entry.notAdded.toList.map fun (step, reason) =>
    (step, if (reason.splitOn "maximum number of heartbeats").length > 1 then "heartbeats" else reason)
  return (world.toOption == some claim.toString, entry.listedPremises.toList.map (·.1), failed)

/-- `runSecond` over the shared world of `runFirst`. -/
def reportedSecond (heartbeats : Nat) : TermElabM (Bool × List String × List (String × String)) :=
  let ns := ``runFirst ++ `certified
  reported ``runSecond ns (ns ++ `callee ++ ``runSecond ++ `refines_world) heartbeats

/-- info: (true, [], [("shared world over caller graphs or reached memories", "heartbeats")]) -/
#guard_msgs in
#eval reportedSecond 1

/-- info: (true, ["closureWorldGraph"], []) -/
#guard_msgs in
#eval reportedSecond 0

/-- Applies its closure to a string, which is a static object of the module. -/
def runLabel (f : String → Nat) := f "label"

run_cmd liftTermElabM do
  let .ok _ ← (do
      let (_, recording, _) ← prepareDeclaration ``runLabel none []
      RouteWorld.certifyWorld ``runLabel recording []).run
    | throwError "no world"

/-- `runLabel` over the world of its module. -/
def reportedLabel : TermElabM (Bool × List String × List (String × String)) :=
  let ns := ``runLabel ++ `certified
  reported ``runLabel ns (ns ++ `refines_world) 0

/-- info: (true, ["closureWorldReached", "closureWorldStatic"], []) -/
#guard_msgs in
#eval reportedLabel

-- With the theorem of the first step in the environment this step fails, and the second one still runs.
run_cmd liftTermElabM do
  let ns := ``runLabel ++ `certified
  discard <| RouteWorld.sharedCaller ns (ns ++ `refines_world)

/--
info: (true, ["closureWorldStatic"],
  [("shared world over caller graphs or reached memories",
      "(kernel) constant has already been declared 'CertiLeanTest.Certify.SharedWorld.runLabel.certified.refines_world_program_runs'")])
-/
#guard_msgs in
#eval reportedLabel

end CertiLeanTest.Certify.SharedWorld
