/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim.Commands

/-!
# The claims over worlds that a module has before certify runs

`certilean_world f` and `certilean_everywhere f` add claims over worlds after the certificate of `f`,
under names that the report gives to certify's own claims. certify generates these constants again
and compares them (`CertiLeanCertify.checkCommands`). `report` runs that step for one function in two
environments: the one where certify proves the certificates, and the one of the module.

* `relay` has the claims of both commands, for itself and for the function `apply` of its module,
  and `second` has them below `worlds`, from a second certificate. All of them are accepted.
* A theorem written by hand under the name of a claim is rejected: with another statement, and for a
  function where no command adds a claim under this name.
* A theorem under a name that only certify adds to its own environment is rejected, since no command
  generates it.
* The constants of a function without a certificate are rejected.
-/

namespace CertiLeanTest.Certify.WorldNames

open Lean Elab Command CertiLean.Tactic.Certify CertiLeanCertify

-- A second certificate of `f` has its own constants of the sections: that of a second decision below
-- `again`, and the one for the claims over all worlds below `worlds`.
#guard [(`sections_eq, `f.certified, `sections_eq),
    (`again.sections_eq, `f.certified.again, `sections_eq),
    (`worlds.sections, `f.certified.worlds, `sections),
    (`worlds.callee.g.input, `f.certified, `worlds.callee.g.input),
    (`callee.g.input, `f.certified, `callee.g.input)].all fun (suffix, scope, last) =>
  certificateScope `f.certified suffix == (scope, last)
#guard [(`f.certified.sections, true), (`f.certified.again.sections, true),
    (`f.certified.worlds.sections, true), (`f.certified.callee.sections, false),
    (`f.again.sections, false), (`f.certified.again.input, false)].all fun (name, sections) =>
  ofSections name == sections

/-- Applies its first argument. -/
@[noinline] def apply (f : List Nat → List Nat) (xs : List Nat) : List Nat := f xs

/-- Applies its first argument to the second when the list has two elements or more. -/
def relay (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat) :
    List Nat → List Nat
  | [] => []
  | [_] => apply f []
  | _ :: _ :: xs => g f xs

/-- Applies no closure. -/
def second (xs : List Nat) : List Nat :=
  match xs with
  | _ :: x :: _ => [x]
  | _ => []

/-- The names of the constants of `env` that are named like claims over worlds of `f`. -/
def claimsOf (env : Environment) (f : Name) : Array Name :=
  (env.constants.map₂.foldl (init := #[]) fun names name _ =>
    if certificateOwner? name == some f && ofWorldClaim (f ++ `certified) name then names.push name
    else names).qsort (·.toString < ·.toString)

/-- What certify says of the claims over worlds of `f`: `module` are the commands of the module, and
`certify` those for the environment where certify proves the certificates, both after the current
environment. With `certified := false` certify has no certificate of `f`. -/
def report (f : Name) (module : Array (TSyntax `command))
    (certify : Array (TSyntax `command) := #[]) (certified := true) : CommandElabM Unit := do
  let saved ← getEnv
  let messages := (← get).messages
  let after (commands : Array (TSyntax `command)) : CommandElabM Environment := do
    setEnv saved
    for command in commands do elabCommand command
    getEnv
  let certifying ← after certify
  let module ← after module
  let failed := (← get).messages.hasErrors
  modify ({ · with messages })
  setEnv saved
  if failed then throwError "a command fails"
  let ns := f ++ `certified
  let names := claimsOf module f
  let verdict : Verdict := if certified then .certified {
      fragment := "", refines := ns ++ `refines, returns? := none, axioms := #[]
      kernelHeartbeats := #[] }
    else .rejected { phase := "S (selection)", reason := "no route" }
  let context : CertiLeanCertify.Context :=
    { fileName := "WorldNames", fileMap := default, options := {} }
  let short (name : Name) := name.replacePrefix ns .anonymous
  match ← checkCommands context module (some certifying) f f names verdict with
  | .certified certified =>
    logInfo m!"accepted, axioms {certified.axioms}: {names.map short}"
  | .rejected { phase, reason, .. } => logInfo m!"{phase}: {reason}"

-- A second certificate by the counted route, below `worlds`. The certificates of a module share the
-- sections of the C file under the name of the first one, which is `relay` in the module and `second`
-- for certify.
/--
info: accepted, axioms [propext,
 Classical.choice,
 Quot.sound]: [worlds.body_ready,
 worlds.body_ready_everywhere,
 worlds.certified_in,
 worlds.certifies_built,
 worlds.checks,
 worlds.code,
 worlds.declaration,
 worlds.evaluation,
 worlds.evaluation_eq,
 worlds.function,
 worlds.in_place,
 worlds.input,
 worlds.members_refine_in,
 worlds.program,
 worlds.ready,
 worlds.record,
 worlds.refines,
 worlds.refines_in,
 worlds.refines_over_every_world,
 worlds.refines_over_worlds,
 worlds.route_function,
 worlds.runs_in,
 worlds.runs_over_worlds,
 worlds.sections_eq,
 worlds.valid]
-/
#guard_msgs in
run_cmd
  report ``second (certify := #[← `(command| certilean second)])
    #[← `(command| certilean relay), ← `(command| certilean second),
      ← `(command| certilean_everywhere second)]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean relay

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean second

-- The claims of both commands beside the certificate.
/--
info: accepted, axioms [propext,
 Classical.choice,
 Quot.sound]: [callee.CertiLeanTest.Certify.WorldNames.apply.certified_in,
 callee.CertiLeanTest.Certify.WorldNames.apply.refines_in,
 callee.CertiLeanTest.Certify.WorldNames.apply.refines_over_every_world,
 callee.CertiLeanTest.Certify.WorldNames.apply.refines_over_worlds,
 callee.CertiLeanTest.Certify.WorldNames.apply.route_function,
 callee.CertiLeanTest.Certify.WorldNames.apply.runs_in,
 callee.CertiLeanTest.Certify.WorldNames.apply.runs_over_worlds,
 certified_in,
 certifies_built,
 members_refine,
 members_refine_in,
 refines_in,
 refines_over_every_world,
 refines_over_worlds,
 refines_world,
 refines_world_reached,
 route_function,
 runs_in,
 runs_over_worlds,
 world,
 world_code]
-/
#guard_msgs in
run_cmd
  report ``relay
    #[← `(command| certilean_everywhere relay), ← `(command| certilean_world relay)]

/-! ## Constants written by hand -/

set_option hygiene false in
/--
info: V (validation): CertiLeanTest.Certify.WorldNames.relay.certified.refines_over_every_world
exists but does not state the generated statement `refines_over_every_world` of
CertiLeanTest.Certify.WorldNames.relay's recording
-/
#guard_msgs in
run_cmd
  report ``relay
    #[← `(command| theorem relay.certified.refines_over_every_world : True := trivial)]

set_option hygiene false in
/--
info: V (validation): CertiLeanTest.Certify.WorldNames.relay.certified.runs_over_worlds
exists but does not state the generated statement `runs_over_worlds` of
CertiLeanTest.Certify.WorldNames.relay's recording
-/
#guard_msgs in
run_cmd
  report ``relay
    #[← `(command| theorem relay.certified.runs_over_worlds : True := trivial)]

-- `second` has its claims below `worlds`, so no command adds one under this name.
set_option hygiene false in
/--
info: V (validation): CertiLeanTest.Certify.WorldNames.second.certified.refines_over_every_world
is named like a certificate of CertiLeanTest.Certify.WorldNames.second, but certify does not
generate it
-/
#guard_msgs in
run_cmd
  report ``second
    #[← `(command| theorem second.certified.refines_over_every_world : True := trivial)]

-- Only certify's own environment has this name.
set_option hygiene false in
/--
info: V (validation): CertiLeanTest.Certify.WorldNames.relay.certified.refines_world_graph is
named like a certificate of CertiLeanTest.Certify.WorldNames.relay, but certify does not generate
it
-/
#guard_msgs in
run_cmd
  report ``relay #[← `(command| theorem relay.certified.refines_world_graph : True := trivial)]

-- Without a certificate of `relay`.
/--
info: V (validation): CertiLeanTest.Certify.WorldNames.relay.certified.members_refine,
CertiLeanTest.Certify.WorldNames.relay.certified.refines_world,
CertiLeanTest.Certify.WorldNames.relay.certified.refines_world_reached,
CertiLeanTest.Certify.WorldNames.relay.certified.world,
CertiLeanTest.Certify.WorldNames.relay.certified.world_code are named like certificates of
CertiLeanTest.Certify.WorldNames.relay, but certify generates no certificate of
CertiLeanTest.Certify.WorldNames.relay: S (selection): no route
-/
#guard_msgs in
run_cmd
  report ``relay (certified := false) #[← `(command| certilean_world relay)]

end CertiLeanTest.Certify.WorldNames
