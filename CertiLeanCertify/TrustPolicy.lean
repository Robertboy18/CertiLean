/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Axioms

/-!
# The trust policy of a `certify` run

`lake exe certify` ends its report with the trusted base of the run: the trusted axioms, the
trusted external C functions and the trusted `@[csimp]` theorems of the module (`run` in
`CertiLeanCertify.Main`). A certified function's certificates are proved from the axioms
`propext`, `Classical.choice` and `Quot.sound` only (phase A), but its C code is what Lean's
compiler emitted, and a `@[csimp]` axiom, a `@[csimp]` theorem proved from another axiom, or one
that does not pass the kernel, changes that code whatever its statement says: the certificate is then
about code the
Lean definition does not describe.

`TrustPolicy` is what the report states about this: the names of the trusted base beyond the three
standard axioms (`TrustPolicy.extra`), in the JSON report as the field
`"trustPolicy": {"standardOnly": <bool>, "extra": [<names>]}` (`TrustPolicy.json`) and in the plain
report as the line `trust policy: ...` (`TrustPolicy.line`). `TrustPolicy.unadmitted` is the part
of it that `--strict` refuses: `--strict` exits with 0 only when every function the report lists
is certified and every name of `extra` is admitted by an `--allow-axiom <name>` argument.
-/

public meta section

namespace CertiLeanCertify

open Lean

/--
The names of the trusted base of a run beyond `propext`, `Classical.choice` and `Quot.sound`
(`CertiLean.Tactic.Axioms.defaultAllowed`): the other trusted axioms, among them every
`@[csimp]` axiom the module had in force while it compiled its functions, then the trusted
`@[csimp]` theorems of the module (`untrustedCsimp` in `CertiLeanCertify.TrustedBase`: axioms, theorems
that depend on an axiom other than the three, and theorems that do not pass the kernel when certify
checks them again), each once, in the order of the report.
-/
structure TrustPolicy where
  extra : Array Name

namespace TrustPolicy

/--
The policy of a run whose trusted axioms are `axioms` and whose trusted `@[csimp]` theorems of the
module are `csimp`.
-/
def ofTrustedBase (axioms csimp : Array Name) : TrustPolicy where
  extra := (axioms.filter (!CertiLean.Tactic.Axioms.defaultAllowed.contains ·) ++ csimp).foldl
    (init := #[]) fun acc name => if acc.contains name then acc else acc.push name

/-- Whether the trusted base of the run has nothing beyond the three standard axioms. -/
def standardOnly (policy : TrustPolicy) : Bool :=
  policy.extra.isEmpty

/-- The field `trustPolicy` of the JSON report: `standardOnly` and the names of `extra`. -/
def json (policy : TrustPolicy) : Json :=
  Json.mkObj [("standardOnly", policy.standardOnly),
    ("extra", toJson (policy.extra.map toString))]

/--
The line of the plain report that says what `json` says, the names printed by `text`
(`nameText` in `CertiLeanCertify.Report`).
-/
def line (policy : TrustPolicy) (text : Name → String) : String :=
  if policy.standardOnly then
    "trust policy: standard only, nothing beyond propext, Classical.choice and Quot.sound"
  else
    s!"trust policy: not standard only, beyond propext, Classical.choice and Quot.sound: \
      {", ".intercalate (policy.extra.toList.map text)}"

/--
The names of `extra` that no argument of `--allow-axiom` among `allowed` admits, where an argument
admits a name when it is the name as `toString` prints it or as `text` prints it. `--strict` exits
with 1 when there is one.
-/
def unadmitted (policy : TrustPolicy) (text : Name → String) (allowed : Array String) :
    Array Name :=
  policy.extra.filter fun name => !allowed.any fun arg => arg == toString name || arg == text name

end TrustPolicy

end CertiLeanCertify
