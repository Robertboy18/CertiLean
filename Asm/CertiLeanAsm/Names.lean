/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Elab.SyntheticMVars

/-!
# Identifiers resolved and terms elaborated as where a command is written

`resolveConst id` is the constant that the commands `certilean_imported` (`CertiLean.Certify`) and
`computes_witness` (`CertiLean.Entry`) certify: the global constant that `id` resolves to or,
only when ordinary resolution has no candidate, the private declaration of the one imported module
that declares the name of `id` `private` (`privateConst?`, which `private%` in `CertiLean.Words`
uses as well).

`freeze ns es` records the terms `es`, elaborated where a command is written, for the commands
that the command adds in the namespace `ns`: there `given% i` is the `i`-th of them, with its
implicit and instance arguments as elaborated, and `given% i at x₁ … xₖ` is its head applied to the
same arguments except at its `k` explicit positions, where it has `x₁ … xₖ`. `computes_witness`
freezes its call, its entry, its temporary and the explicit arguments of the call this way before
it opens its namespace, and `entry_witness` the terms it is given, so that no binder,
declaration, scoped instance or notation of that namespace changes them. A namespace takes the
terms of one command per file: `freeze` refuses a second.
-/

namespace CertiLean

open Lean Elab Term Meta

/-- The private declaration `mkPrivateNameCore m n` of the one imported module `m` that declares
`n` `private`; `none` when no imported module does, and an error that names the modules when more
than one does. -/
def privateConst? (n : Name) : CoreM (Option Name) := do
  let env ← getEnv
  let found := env.header.moduleNames.filterMap fun m =>
    if env.contains (mkPrivateNameCore m n) then some m else none
  match found with
  | #[] => return none
  | #[m] => return some (mkPrivateNameCore m n)
  | ms => throwError "{n} is a private declaration of more than one imported module: \
      {", ".intercalate (ms.toList.map toString)}"

/-- The constant that the identifier `id` names: the global constant that it resolves to
(`realizeGlobalConstNoOverloadWithInfo`, with its errors, the ambiguity of several candidates
among them); only when ordinary resolution has no candidate (no preresolved declaration and no
global declaration without field projections, `realizeGlobalName`), the private declaration
`privateConst? n` of `n`, the name of `id` as written. Fails with the error of ordinary resolution
when no imported module declares `n` `private`, and names the modules when more than one does. -/
def resolveConst (id : Syntax) : CoreM Name := do
  let n := id.getId
  let preresolved := match id with
    | .ident _ _ _ pre => pre.any fun | .decl _ [] => true | _ => false
    | _ => false
  unless preresolved || (← realizeGlobalName n).any (·.2.isEmpty) do
    if let some c ← withRef id (privateConst? n) then
      addConstInfo id c
      return c
  realizeGlobalConstNoOverloadWithInfo id

/-- The terms that `freeze` recorded, by the namespace of the commands that use them. The state is
not persistent: it is not exported to importing modules. -/
initialize givenExt : EnvExtension (NameMap (Array Expr)) ← registerEnvExtension (pure {})

/-- Records the terms `es` as the terms `given% i` of the namespace `ns`. Fails when one of them
has a metavariable, a free variable or a universe parameter (a section `variable` or an unsolved
placeholder, for example), and when terms are already recorded for `ns` in this file: one command
per namespace. -/
def freeze (ns : Name) (es : Array Expr) : CoreM Unit := do
  if (givenExt.getState (← getEnv)).contains ns then
    throwError "the namespace {ns} already has the terms of an earlier command in this file: \
      give each command its own name"
  for e in es do
    if e.hasMVar || e.hasFVar || e.hasLevelParam then
      throwError "the term{indentExpr e}\nhas a metavariable, a free variable or a universe \
        parameter: it is not closed where the command is written"
  modifyEnv (givenExt.modifyState · (·.insert ns es))

/-- The `i`-th term that `freeze` recorded for the current namespace. -/
def given (i : Nat) : CoreM Expr := do
  let ns ← getCurrNamespace
  let some es := (givenExt.getState (← getEnv)).find? ns
    | throwError "given%: no terms are frozen for the namespace {ns}"
  let some e := es[i]? | throwError "given%: the namespace {ns} has {es.size} frozen terms"
  return e

/-- The explicit arguments of the application `e`, by the binder infos of the type of its head. -/
def explicitArgs (e : Expr) : MetaM (Array Expr) := do
  let mut type ← inferType e.getAppFn
  let mut out := #[]
  for a in e.getAppArgs do
    let .forallE _ _ body info ← whnf type | throwError "{e} is not an application"
    if info.isExplicit then out := out.push a
    type := body.instantiate1 a
  return out

/-- `given% i` is the `i`-th term frozen for the current namespace (`freeze`), as it was
elaborated where it was written. -/
elab "given% " i:num : term => given i.getNat

/-- `given% i at x₁ … xₖ` is the head of the `i`-th term `e` frozen for the current namespace
(`freeze`) applied to the arguments of `e`, except at the `k` explicit positions of `e`, where it
has `x₁ … xₖ`, each elaborated against the binder type there: the implicit and instance arguments
are those of `e`. Fails when `e` does not have exactly `k` explicit arguments or when the
application does not type-check (an implicit or instance argument whose type depends on an
explicit one, for example). -/
elab "given% " i:num " at " xs:term:max* : term => do
  let e ← given i.getNat
  let mut type ← inferType e.getAppFn
  let mut args := #[]
  let mut j := 0
  for a in e.getAppArgs do
    let .forallE _ d body info ← whnf type | throwError "given%: {e} is not an application"
    let a ← if info.isExplicit then
        let some x := (xs[j]? : Option Term) | throwError "given%: {e} has more than {xs.size} explicit arguments"
        j := j + 1
        elabTermEnsuringType x d
      else pure a
    args := args.push a
    type := body.instantiate1 a
  unless j == xs.size do throwError "given%: {e} has {j} explicit arguments, not {xs.size}"
  let r := mkAppN e.getAppFn args
  check r
  return r

end CertiLean
