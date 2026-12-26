/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.AuditBatch
import Lean.Elab.Command

/-!
# Asserting the axioms of declarations

`#assert_axioms c₁ … cₙ` fails unless every `cᵢ` exists and depends on no
axiom outside `propext`, `Classical.choice` and `Quot.sound`: it is a check
that fails on every other axiom. A clause `only [a₁, …, aₖ]` narrows the check
to some of these three and cannot widen it: naming any other constant is an
elaboration error. `#assert_axioms prefix P` checks every constant whose name
(with the private prefix removed) lies under `P`, internal ones too. `#assert_axioms named c₁ … cₙ`
checks as `#assert_axioms c₁ … cₙ` does and its report also gives the full name
that name resolution gave each `cᵢ`, so that a reader of the build log credits
the check to those declarations and not to the names as written (a namespace or
an `open` before the command can resolve a written name to another
declaration). The axioms of imported constants are read from the axiom table
that each module's olean records, so a check of an imported constant does not
walk its proof. The library's axiom audit (audit/Axioms.lean) runs `offenders`
on its list of targets; examples end with `#assert_axioms` on their top
theorems.
-/

namespace CertiLean.Tactic.Axioms

open Lean Elab Command

/--
The axioms `#assert_axioms` accepts, `propext`, `Classical.choice` and
`Quot.sound`; the check fails on every other axiom. An `only` clause names a
sublist of these.
-/
def defaultAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Each of `consts` that depends on an axiom not in `within`, with those axioms, and the axioms used
by all of them, in first-seen order. A constant that the kernel has not checked is an error. One walk
over the dependencies of all constants (`together`) collects the axioms. Only when one of them is not
in `within`, a walk for each constant finds out which constants depend on it. -/
def audit (consts : Array Name) (within : List Name) :
    CoreM (Array (Name × Array Name) × Array Name) := do
  let env ← getEnv
  let kernel := env.checked.get
  for name in consts do
    unless (kernel.find? name).isSome do throwError "axiom audit: no checked declaration {name}"
  let used := together env consts.toList
  if used.all within.contains then return (#[], used)
  let mut found := #[]
  for name in consts do
    let extra := (← collectAxioms name).filter (!within.contains ·)
    unless extra.isEmpty do found := found.push (name, extra)
  return (found, used)

/-- Each of `consts` that depends on an axiom not in `within`, with those axioms. -/
def offenders (consts : Array Name) (within : List Name) :
    CoreM (Array (Name × Array Name)) := do
  return (← audit consts within).1

/-- The constants whose name, without its private prefix, lies under `pre`: the private ones too, those that
Lean generated, and those with a name that Lean takes for an internal one, such as `f._aux`. A declaration
written by hand can have such a name. -/
def constantsUnder (env : Environment) (pre : Name) : Array Name :=
  env.constants.fold (init := #[]) fun acc name _ =>
    if pre.isPrefixOf (privateToUserName name) then acc.push name else acc

/--
Fail with every offender of `consts` against `within`, one per line with its
axioms; otherwise report how many declarations were checked.
-/
def assertAxioms (consts : Array Name) (within : List Name) : CommandElabM Unit := do
  let found ← liftCoreM (offenders consts within)
  unless found.isEmpty do
    throwError m!"#assert_axioms: axioms outside {within}{indentD
      (MessageData.joinSep (found.toList.map fun (name, axioms) =>
        m!"{name}: {axioms.toList}") Format.line)}"
  logInfo m!"#assert_axioms: checked {consts.size}, all within {within}"

/--
`assertAxioms consts within`, whose report on success also gives the full name
of each of `consts` in order:
`#assert_axioms: checked n, all within [a₁, …, aₖ]: [c₁, …, cₙ]`. The report is
one string, so the message printer never breaks it across lines.
-/
def assertAxiomsNamed (consts : Array Name) (within : List Name) : CommandElabM Unit := do
  unless (← liftCoreM (offenders consts within)).isEmpty do assertAxioms consts within
  logInfo s!"#assert_axioms: checked {consts.size}, all within {within}: {consts.toList}"

/--
The optional ` only [a₁, …, aₖ]` clause of `#assert_axioms`, which narrows the
check to `a₁, …, aₖ`, each one of `defaultAllowed`.
-/
syntax axiomsOnly := " only " "[" ident,* "]"

/--
The axioms a check accepts: `defaultAllowed` without a clause, or the names of
an `only` clause. A name of the clause that is not one of `defaultAllowed` is an
error, so a clause never widens the check.
-/
def acceptedAxioms (only? : Option (TSyntax ``axiomsOnly)) :
    CommandElabM (List Name) :=
  match only? with
  | some clause => match clause with
    | `(axiomsOnly| only [$names,*]) =>
        names.getElems.toList.mapM fun (name : Ident) => do
          let axiomName ← liftCoreM <| realizeGlobalConstNoOverload name
          unless defaultAllowed.contains axiomName do
            throwErrorAt name m!"#assert_axioms: {axiomName} is outside {defaultAllowed}"
          pure axiomName
    | _ => throwUnsupportedSyntax
  | none => pure defaultAllowed

/--
`#assert_axioms c₁ … cₙ` checks that every `cᵢ` exists and depends on no
axiom outside `propext`, `Classical.choice` and `Quot.sound`; the clause
`only [a₁, …, aₖ]` narrows the check to `a₁, …, aₖ`, which must be among those
three. The command fails, naming each
offending constant with its axioms, or a constant that does not exist; on
success it reports the number of constants checked. It adds no declaration.
-/
syntax (name := assertAxiomsCmd) "#assert_axioms " ident+ (axiomsOnly)? : command

/--
`#assert_axioms prefix P` checks, as `#assert_axioms` does, every constant
whose name, with the private prefix removed, lies under the namespace `P`, with
the private and internal ones. It fails when there is no such constant.
-/
syntax (name := assertAxiomsPrefix)
  "#assert_axioms " &"prefix " ident (axiomsOnly)? : command

/--
`#assert_axioms named c₁ … cₙ` checks as `#assert_axioms c₁ … cₙ` does; on
success its report also names the full name that name resolution gave each
`cᵢ`. Its priority makes `named` the clause, not the name of a constant.
-/
syntax (name := assertAxiomsNamedCmd) (priority := high)
  "#assert_axioms " &"named " ident+ (axiomsOnly)? : command

/-- Elaborates `#assert_axioms c₁ … cₙ`: resolves each name to one constant and runs `assertAxioms` on them with the
axioms of the `only` clause, or `defaultAllowed` without one. -/
@[command_elab assertAxiomsCmd]
def elabAssertAxioms : CommandElab := fun stx => do
  match stx with
  | `(#assert_axioms $names* $[$only?]?) =>
      let within ← acceptedAxioms only?
      let consts ← names.mapM fun (name : Ident) =>
        liftCoreM <| realizeGlobalConstNoOverload name
      assertAxioms consts within
  | _ => throwUnsupportedSyntax

/-- Elaborates `#assert_axioms named c₁ … cₙ`: resolves each name to one constant and runs `assertAxiomsNamed` on
them with the accepted axioms (`acceptedAxioms`). -/
@[command_elab assertAxiomsNamedCmd]
def elabAssertAxiomsNamed : CommandElab := fun stx => do
  match stx with
  | `(#assert_axioms named $names* $[$only?]?) =>
      let within ← acceptedAxioms only?
      let consts ← names.mapM fun (name : Ident) =>
        liftCoreM <| realizeGlobalConstNoOverload name
      assertAxiomsNamed consts within
  | _ => throwUnsupportedSyntax

/-- Elaborates `#assert_axioms prefix P`: runs `assertAxioms` with the accepted axioms (`acceptedAxioms`) on the
constants under `P` (`constantsUnder`), and fails when there is none. -/
@[command_elab assertAxiomsPrefix]
def elabAssertAxiomsPrefix : CommandElab := fun stx => do
  match stx with
  | `(#assert_axioms prefix $pre $[$only?]?) =>
      let within ← acceptedAxioms only?
      let consts := constantsUnder (← getEnv) pre.getId
      if consts.isEmpty then
        throwError "#assert_axioms: no constant under {pre.getId}"
      assertAxioms consts within
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.Axioms
