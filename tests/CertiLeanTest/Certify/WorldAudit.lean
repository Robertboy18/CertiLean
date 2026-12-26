/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere
import CertiLean.Tactic.Certify.Route.World
import CertiLeanTest.Certify.Forged

/-!
# The audit of the claims over closed worlds

`certilean_world` and `certilean_everywhere` audit all the claims that they add. When one of them
depends on an axiom that the audit does not accept, the command fails and adds nothing, also when it
is not the first claim. The tests use the forbidden axiom of the forgery tests, so no other module may
import this one: the audit of the tests would find the axiom.

* `late`, for `certilean_world`: the claim at the reached memories depends on the axiom, and
  `refines_world` does not.
* `audited`, for `certilean_everywhere`: the last claim of each function depends on the axiom, and the
  claims before it do not.
-/

namespace CertiLeanTest.Certify.WorldAudit

open Lean Elab Command
open CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify

/-! ## One world -/

/-- Applies its first argument. -/
@[noinline] def apply (f : List Nat → List Nat) (xs : List Nat) : List Nat := f xs

/-- Applies both arguments that are functions. -/
def late (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := g f (apply f xs)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean late

-- The claim `refines_reached` once more, with a proof of its premise that uses the forbidden axiom of
-- the forgery tests. From it `certilean_world` makes a claim that depends on the axiom, beside
-- `refines_world`, which does not.
run_cmd Elab.Command.liftTermElabM do
  let .thmInfo info ← getConstInfo ``late.certified.refines_reached | throwError "no reached claim"
  let premise ← Tactic.Certify.RouteWorld.argumentAt info.value.getLambdaBody `premise
  let forged := mkApp (.lam `accepted (mkConst ``False) premise .default)
    (mkConst ``CertiLean.Tactic.ForgedTests.bogus)
  addDecl <| .thmDecl { info with
    name := info.name.appendAfter "_complete"
    value := info.value.replace fun e => if e == premise then some forged else none }

/--
error: #assert_axioms: axioms outside [propext, Classical.choice, Quot.sound]
  CertiLeanTest.Certify.WorldAudit.late.certified.refines_world_reached_complete: [CertiLean.Tactic.ForgedTests.bogus]
-/
#guard_msgs (drop warning, all) in
certilean_world late

run_cmd
  if (← getEnv).contains (``late ++ `certified.refines_world) then
    throwError "the command failed, but its claims are there"

/-! ## Every world -/

/-- Returns its argument. -/
@[noinline] def last (xs : List Nat) : List Nat := xs

/-- Applies `f` to a closure that Lean keeps in a static object. -/
def audited (f : (List Nat → List Nat) → List Nat) : List Nat := f last

section Axioms

/-- One list after the other, by the forbidden axiom of the forgery tests.
`RouteEverywhere.addTerms` states with the first instance which functions the certificate has to
certify for the closed terms. So of the claims of a function only `refines_over_every_state` depends
on the axiom, by `refines_over_every_caller`, and it is the last one. -/
local instance (priority := high) appendForbidden : HAppend (List Name) (List Name) (List Name) :=
  ⟨fun first second => (fun _ : False => first.append second) CertiLean.Tactic.ForgedTests.bogus⟩

/--
error: #assert_axioms: axioms outside [propext, Classical.choice, Quot.sound]
  CertiLeanTest.Certify.WorldAudit.audited.certified.worlds.refines_over_every_state: [CertiLean.Tactic.ForgedTests.bogus]
  CertiLeanTest.Certify.WorldAudit.audited.certified.worlds.callee.CertiLeanTest.Certify.WorldAudit.last._boxed.refines_over_every_state: [CertiLean.Tactic.ForgedTests.bogus]
  CertiLeanTest.Certify.WorldAudit.audited.certified.worlds.callee.CertiLeanTest.Certify.WorldAudit.last.refines_over_every_state: [CertiLean.Tactic.ForgedTests.bogus]
-/
#guard_msgs (drop warning, all) in
certilean_everywhere audited

run_cmd
  if (← getEnv).contains (``audited ++ `certified.refines) then
    throwError "the command failed, but its certificate is there"

end Axioms

end CertiLeanTest.Certify.WorldAudit
