/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanCertify.Preparation

/-!
# The part of the trusted base that the module itself brings

A certificate of certify is about the code that Lean's compiler emitted. An axiom and a `@[csimp]` theorem of the
module can change that code, whatever they say. `moduleAxioms` gives the axioms that the declarations of the
module depend on, `untrustedCsimp` the `@[csimp]` theorems of the module that no check of the kernel supports.
The report lists both (`CertiLeanCertify.TrustPolicy`).

This is code of the report: it states no theorem.
-/

public meta section

open Lean Elab
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/--
The axioms that `roots` depend on. The constants of the module are followed through their types and values, the
constructors of inductive types included. An imported constant contributes its axioms in `imports`
(`CertiLean.Tactic.Axioms.audit`), an environment that has the module's imports with their proofs: in a module of the module
system, the current environment shows only the statement of an imported theorem.
-/
private def axiomsOf (imports : Environment) (roots : Array Name) : CoreM (Array Name) := do
  let env ← getEnv
  let mut pending := roots.toList
  let mut seen : NameSet := {}
  let mut axioms : Array Name := #[]
  let mut imported : Array Name := #[]
  repeat
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if (env.getModuleIdxFor? name).isSome then
      imported := imported.push name
      continue
    match env.find? name with
    | some (.axiomInfo info) =>
        axioms := axioms.push name
        pending := info.type.getUsedConstants.toList ++ pending
    | some (.inductInfo info) =>
        pending := info.type.getUsedConstants.toList ++ info.ctors ++ pending
    | some info => pending := info.getUsedConstantsAsSet.toList ++ pending
    | none => pure ()
  return axioms ++ (← withEnv imports (CertiLean.Tactic.Axioms.audit imported [])).2

/--
The axioms that the definitions, opaque constants and theorems of the module depend on, whether
certify certifies them or not, and those of each `@[csimp]` theorem of the module or whose
replaced constant the value of a definition of the module uses, among the entries of the
environment after the last command, of which certify's compilation of the module applies each in
the calls that began where it was in force (`csimpAtCall`): Lean's compiler replaces that constant
in the compiled code whatever the theorem's proof, and an axiom can be a `@[csimp]` theorem. An
axiom of the module that none of them uses is not among them, and neither is a `@[csimp]` theorem
of another module that replaces a constant only in the body of an imported definition that the
compiler inlines. `imports` has the module's imports with their proofs (`axiomsOf`).
-/
def moduleAxioms (imports : Environment) : CoreM (Array Name) := do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut used : NameSet := {}
  for (name, info) in env.constants.map₂.toList do
    match info with
    | .defnInfo value =>
        roots := roots.push name
        used := value.value.getUsedConstants.foldl (·.insert ·) used
    | .opaqueInfo value =>
        roots := roots.push name
        used := value.value.getUsedConstants.foldl (·.insert ·) used
    | .thmInfo _ => roots := roots.push name
    | _ => pure ()
  roots := roots.qsort Name.lt
  for entry in csimpEntries env do
    if used.contains entry.fromDeclName || (env.getModuleIdxFor? entry.thmName).isNone then
      roots := roots.push entry.thmName
  axiomsOf imports roots

/-- A `@[csimp]` theorem of the module that the trusted base lists (`untrustedCsimp`). -/
structure UntrustedCsimp where
  entry : Compiler.CSimp.Entry
  reason : String
  /-- Whether the kernel's check stopped at the ceiling. A larger one can help then. -/
  timedOut : Bool := false

/--
The `@[csimp]` theorems of the module among `entries`, the entries of the environment after the
last command, of which certify's compilation of the module applies each in the calls that began
where it was in force (`csimpAtCall`), that the trusted base lists, each with the reason:
it does not pass the kernel when `replayClosure` checks it again from the declaration the module holds
(`set_option debug.skipKernelTC true` adds a theorem without the kernel's check, and the check can
stop at the ceiling), or it is an
axiom, or it depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Lean's
compiler applies the theorem to the code whatever its proof. The result carries `replayed` with
the constants checked. `imports` has the module's imports with their proofs (`axiomsOf`).
-/
def untrustedCsimp (context : Context) (moduleEnv imports : Environment)
    (entries : Array Compiler.CSimp.Entry) (replayed : Kernel.Environment × NameSet) :
    IO (Array UntrustedCsimp × (Kernel.Environment × NameSet)) := do
  let mut replayed := replayed
  let mut found := #[]
  for entry in entries do
    if (moduleEnv.getModuleIdxFor? entry.thmName).isSome then continue
    match (← replayClosure context.ceiling moduleEnv replayed [entry.thmName]) with
    | .error failure =>
      found := found.push { entry, reason := failure.text "it", timedOut := failure.timedOut }
    | .ok next =>
      replayed := next
      if let some (.axiomInfo _) := moduleEnv.find? entry.thmName then
        found := found.push { entry, reason := "an axiom" }
        continue
      let (axioms, _) ← context.run moduleEnv (axiomsOf imports #[entry.thmName])
      let others := axioms.filter
        fun name => ![``propext, ``Classical.choice, ``Quot.sound].contains name
      unless others.isEmpty do
        found := found.push { entry, reason :=
          s!"it depends on the axioms {", ".intercalate (others.toList.map nameText)}" }
  return (found, replayed)

/-- A `@[csimp]` theorem of the trusted base as the report prints it, with its reason. -/
def UntrustedCsimp.text : UntrustedCsimp → String
  | { entry, reason, .. } => s!"{nameText entry.thmName} (replaces {nameText entry.fromDeclName} by \
      {nameText entry.toDeclName}: {printable reason})"

end CertiLeanCertify
