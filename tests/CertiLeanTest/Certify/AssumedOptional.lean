/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.DropsReached
import CertiLeanTest.Certify.EvaluationReuse

/-!
# A claim under the assumption that fails is left out, and the verdict stands

The claim `m_assumed` under the assumption on the arguments (`Assumed.add?`) is optional: a
verdict adds it once it is complete and audited, with an audit of its own (`Assumed.audited`).
When it fails, the environment is restored, and the verdict stands without it, with the reason in
the cost of the step (`assumed, not added: <reason>` under `--timings`). Only an interrupt
propagates.

`certilean` and `certify` reserve the names of the claims (`certificateSuffixes`) before any
step, so a run cannot meet a name that exists already. `outcome` calls `add?` directly on the claim
at reached memories of `pickFinIfLe` (DropsReached.lean), which has its claim under the assumption
already:

* at the name of that claim, `add?` fails as the name exists and adds nothing;
* at a new name with a limit of one thousand heartbeats, the limit (a runtime exception) stops it
  and the environment does not get the name;
* at a new name with no limit it adds the claim.

In each case `refines_reached` and `refines_reached_assumed` of `pickFinIfLe` keep their
statements.

`certilean_steps f` certifies `f` as `certilean f` does and prints the steps of its verdict from
its audit on. Under `certified.assumedHeartbeats 1`, the claim under the assumption gets one
thousand heartbeats of its own, which it overruns, on both paths that add one:
* `isConsAt` (on `List α`, the wrapper route, `Verdict`): the verdict keeps `typed` and its layout
  corollary `typed_layout`, its audit is done, and the step `assumed` after it adds nothing;
* `anyIgnoring` (forwarding its list and closure to the loop `anyLoop`, the closure wrapper route,
  `ClosureForward`): the verdict keeps `refines_reached`, its audit is done, and the step
  `refines_reached_assumed` after it adds nothing.
The report then reads the claim without the assumption (`claimTheorem`).

With no such limit, `anyIgnoring` (first, and `restoring` drops its claims) gets the claim, and the
steps after its audit are the kernel's checks of its table of constructors and of the claim, and the
rest of its cost, the elaboration and the audit, so that the total of the steps counts all of the
optional work.

`heavy` runs `Assumed.audited` on a claim whose elaboration is small and whose kernel check
allocates more than 200 thousand (`big 2000 = 2000`, with `EvaluationReuse.big`), after an error
that the attempt logs. The kernel's checks count toward `certified.assumedHeartbeats`
(`certified.checkHeartbeats`), so 100 thousand stop it: no claim and no error stay, and the verdict
of `isConsAt` before it does. With no limit the claim is added, and its error stays.
-/

namespace CertiLeanTest.Certify.AssumedOptional

open Lean Meta Elab Command Term CertiLean.Tactic.Certify CertiLeanCertify

/-- The namespace of the certificates of `pickFinIfLe`. -/
def ns : Name := `CertiLean.Tactic.DropsReachedTests.pickFinIfLe.certified

/-- `Assumed.add?` of `name` from `refines_reached` of `pickFinIfLe` under a limit of `heartbeats`
thousand heartbeats (0 for none): whether it adds the claim or why not, whether the environment
then has `name`, and whether `refines_reached` and `refines_reached_assumed` keep their
statements. The environment is restored afterwards. -/
def outcome (name : Name) (heartbeats : Nat) : TermElabM (String × Bool × Bool) := do
  let env ← getEnv
  let statement (n : Name) (env : Environment) := (env.find? (ns ++ n)).map (·.type)
  let result ← withTheReader Core.Context ({ · with maxHeartbeats := heartbeats * 1000 }) <|
    Assumed.add? (ns ++ name) (ns ++ `refines_reached)
  let after ← getEnv
  setEnv env
  let kept := [`refines_reached, `refines_reached_assumed].all fun n =>
    (statement n after).isSome && statement n after == statement n env
  let text := match result with
    | .ok (some _) => "added"
    | .ok none => "no premise"
    | .error reason =>
      if reason.startsWith s!"{ns ++ name} exists already" then "exists already"
      else if (reason.splitOn "maximum number of heartbeats").length > 1 then "heartbeats"
      else reason
  return (text, after.contains (ns ++ name), kept)

/-- info: ("exists already", true, true) -/
#guard_msgs in
#eval outcome `refines_reached_assumed 0

/-- info: ("heartbeats", false, true) -/
#guard_msgs in
#eval outcome `again_assumed 1

/-- info: ("added", true, true) -/
#guard_msgs in
#eval outcome `again_assumed 0

/-- `Assumed.takesArrays`, which selects the claim after the audit, under a limit of `heartbeats`
that is spent when it starts (0 for none). -/
def selects (f : Name) (heartbeats : Nat) : MetaM Bool :=
  withTheReader Core.Context ({ · with initHeartbeats := 0, maxHeartbeats := heartbeats }) <|
    Assumed.takesArrays f

-- A limit reached in the selection throws nothing, and the answer is then `true`, so that no claim at
-- reached memories is reported for want of an answer. `List.isEmpty` takes no array.
/-- info: (true, false, true) -/
#guard_msgs in
#eval return (← selects ``Array.size 0, ← selects ``List.isEmpty 0, ← selects ``List.isEmpty 1)

/-- `certilean f`, then the steps of the verdict (`Certified.costs`) from its audit on, a reason
that names the limit of heartbeats shortened to `heartbeats`, and the axioms of the verdict. -/
elab "certilean_steps " id:ident : command => do
  let certified ← certifyCommand (← `(certilean $id))
  let text (step : String) := match step.splitOn ", not added: " with
    | [claim, reason] => s!"{claim}, not added: " ++
      if (reason.splitOn "maximum number of heartbeats").length > 1 then "heartbeats" else reason
    | _ => step
  logInfo m!"{(certified.costs.toList.map (text ·.step)).dropWhile (· != "audit")} \
    {certified.axioms}"

/-- Which of the claims `claims` of `f` exist, and the claim that the report reads for
`f.certified.refines` (`claimTheorem`). -/
def claims (f : Name) (claims : List Name) : CoreM (List (Name × Bool) × Name) := do
  let env ← getEnv
  return (claims.map fun c => (c, env.contains (f ++ `certified ++ c)),
    claimTheorem env (f ++ `certified ++ `refines))

/-- Whether the list is not empty, at every element type. -/
def isConsAt {α : Type} (xs : List α) : Bool :=
  match xs with
  | [] => false
  | _ :: _ => true

/--
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
---
info: [audit,
 assumed, not added: heartbeats,
 total through calls, not added: heartbeats,
 total, not added: heartbeats,
 any memory, not added: heartbeats,
 held heaps, not added: heartbeats,
 refines_reached, not added: the counted route proves it, but only `lake exe certify` adds it, when the claim of its report has a premise or a stated assumption,
 objectTestTotal] [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option certified.assumedHeartbeats 1 in
certilean_steps isConsAt

/--
info: ([(`refines, true), (`typed, true), (`typed_layout, true), (`typed_assumed, false)],
  `CertiLeanTest.Certify.AssumedOptional.isConsAt.certified.refines)
-/
#guard_msgs in
#eval claims ``isConsAt [`refines, `typed, `typed_layout, `typed_assumed]

/-- Whether some element satisfies `p`. -/
def anyLoop {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | a :: as => p a || anyLoop p as

/-- `anyLoop`, with an unused flag. -/
def anyIgnoring {α : Type} (_flag : Bool) (p : α → Bool) (xs : List α) : Bool := anyLoop p xs

/-- `command`, with the environment restored after it. -/
elab "restoring " command:command : command => do
  let env ← getEnv
  elabCommand command
  setEnv env

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: [audit,
 table_constructors_1,
 refines_reached_assumed,
 refines_reached_assumed, elaboration and audit] [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
restoring certilean_steps anyIgnoring

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: [audit, refines_reached_assumed, not added: heartbeats] [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
set_option certified.assumedHeartbeats 1 in
certilean_steps anyIgnoring

/--
info: ([(`refines, true), (`refines_reached, true), (`refines_reached_assumed, false)],
  `CertiLeanTest.Certify.AssumedOptional.anyIgnoring.certified.refines_reached)
-/
#guard_msgs in
#eval claims ``anyIgnoring [`refines, `refines_reached, `refines_reached_assumed]

/-- `Assumed.audited` of an attempt that logs an error and adds `heavyClaim : big 2000 = 2000`,
under `limit` for `certified.assumedHeartbeats`: `added` or `heartbeats` (the limit of the work or
the kernel's), then whether the claim, the error and the verdict of `isConsAt` are there after it.
The state is restored afterwards. -/
def heavy (limit : Nat) : TermElabM (String × List Bool) := do
  let saved ← Term.saveState
  let (nat, n) := (Lean.mkConst ``Nat, mkNatLit 2000)
  let result ← withOptions (Assumed.certified.assumedHeartbeats.set · limit) <| Assumed.audited do
    logError "logged by the claim"
    discard <| addTheorem `heavyClaim
      (mkApp3 (Lean.mkConst ``Eq [1]) nat (.app (Lean.mkConst ``EvaluationReuse.big) n) n)
      (mkApp2 (Lean.mkConst ``Eq.refl [1]) nat n) "A claim that is heavy in the kernel."
    return ([`heavyClaim], ())
  let kept := [(← getEnv).contains `heavyClaim, (← getThe Core.State).messages.hasErrors,
    (← getEnv).contains (``isConsAt ++ `certified ++ `typed)]
  saved.restore
  match result with
  | .ok _ => return ("added", kept)
  | .error reason =>
    if (reason.splitOn "heartbeats").length > 1 || (reason.splitOn "timeout").length > 1 then
      return ("heartbeats", kept)
    else throwError reason

/-- info: ("heartbeats", [false, false, true]) -/
#guard_msgs in
#eval heavy 100

/-- info: ("added", [true, true, true]) -/
#guard_msgs in
#eval heavy 0

end CertiLeanTest.Certify.AssumedOptional
