/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim.Worlds

/-!
# The claims over worlds that a module already has

A module can have claims over worlds of its functions before certify runs: `certilean_world f` and
`certilean_everywhere f` add them after the certificate of `f`, under names that the report gives to
certify's own claims (`Tactic.Certify.worldSuffixes`, `Tactic.Certify.certificateParts`). certify
accepts no constant of the module by its name (`Tactic.Certify.checkCertificate`), and so none of
these: `checkCommands` runs the generators of the two commands after certify's own certificate of
`f`, in an environment that it then drops, and compares each constant with the generated one.

This is code of the report: it states no theorem.
-/

namespace CertiLeanCertify

open Lean Meta
open CertiLean.Tactic CertiLean.Tactic.Certify

/-- Whether the constant `name` of the module, named like a certificate of the function with the
certificate names `ns` (`certificateOwner?`), is one of a claim over worlds: `ns.s` or
`ns.callee.g.s` for `s` in `worldSuffixes`, or a name below `ns.worlds`. -/
def ofWorldClaim (ns name : Name) : Bool :=
  match (certificateSuffix ns name).components with
  | [suffix] => worldSuffixes.contains suffix
  | `callee :: inner => inner.getLast?.any worldSuffixes.contains
  | part :: _ => part == `worlds
  | [] => false

/-- The verdict on the function `name`, with the code of `code`, for a module with the constants
`names` (`ofWorldClaim`). It is `verdict` with their axioms when `certilean_world` or
`certilean_everywhere` generate each of them after the certificate of `verdict` in `env?`, the same
constant (`checkCertificate`), and a rejection otherwise. So it rejects `name` when the module has
such a constant and `verdict` is a rejection, when a constant was written by hand, and when a command
decided `name` alone and its certificate is not certify's. -/
def checkCommands (context : Context) (moduleEnv : Environment) (env? : Option Environment)
    (name code : Name) (names : Array Name) (verdict : Verdict) : IO Verdict := do
  if names.isEmpty then return verdict
  let ns := name ++ `certified
  let context := { context with options := maxRecDepth.set context.options recordingRecDepth }
  let mut generated := env?.getD moduleEnv
  let mut errors := #[]
  if let (.certified certified, some env) := (verdict, env?) then
    -- Only constants that these generators add are compared, no import and no copy.
    if let some other := names.find? env.contains then
      return .rejected {
        phase := "V (validation)"
        reason := s!"{privateToUserName other} is named like a certificate of {name}, and the \
          environment where certify proves the certificates has a constant of this name before it \
          generates one"
        costs := certified.costs }
    let ofLocalWorld (name : Name) := localWorldSuffixes.contains (certificateSuffix ns name)
    let refines := ns ++ `refines
    let source? := (env.find? refines).bind fun info =>
      if info.type.getForallBody.isAppOf ``CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines
        then some refines else none
    let commands : List (Bool × Elab.TermElabM Unit) := [
      (names.any ofLocalWorld, RouteWorld.addWorld name),
      (!names.all ofLocalWorld,
        discard <| RouteEverywhere.addBeside code ns source? (all := true))]
    for (wanted, command) in commands do
      unless wanted do continue
      try generated := (← context.run generated command).2
      catch error => errors := errors.push (oneLine error)
  let (checked, _) ← context.run moduleEnv (checkCertificate name names generated verdict).run
  return match checked with
    | .ok certified => .certified certified
    | .error rejection => .rejected { rejection with
        reason := "; ".intercalate (rejection.reason :: errors.toList) }

end CertiLeanCertify
