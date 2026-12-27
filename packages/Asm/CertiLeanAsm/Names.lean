/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Elab.SyntheticMVars
public import CertiLean.Base.Names

public meta import Lean.Elab.Term.TermElabM

public meta section

/-!
# Identifiers resolved and terms elaborated as where a command is written

The constant that an identifier names, for `computes_witness` (`CertiLeanAsm.Entry`) as for
`certilean`, is CertiLean's `resolveConst id` (`CertiLean.Base.Names`): the global
constant that `id` resolves to or, only when ordinary resolution has no candidate, the private
declaration of the one imported module that declares the name of `id` `private` (`privateConst?`,
which `private%` in `CertiLeanAsm.Words` uses as well). This module imports it.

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

/-- The terms that `freeze` recorded, by the namespace of the commands that use them. The state is
not persistent: it is not exported to importing modules. It is local to the environment branch
that records it, so that a tactic can run the commands in a proof elaborated in parallel. -/
initialize givenExt : EnvExtension (NameMap (Array Expr)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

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
