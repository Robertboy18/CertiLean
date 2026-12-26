/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Claim.AllTables
import CertiLean.Tactic.Certify.CheckedDecl
import CertiLean.Tactic.Certify.Module

/-!
# Theorems for every relation of answers

The foreign calls of a claim have the answers of a relation, which `gives` holds together with the C calls that
return them (`Source.Model.ForeignAnswers`), and the claim holds for each `gives`. So the counted route states every theorem about a module with
calls of the tables as `∀ gives, …`. It builds these theorems around one local variable:

* `scope body` runs `body` with a variable `gives`, and `closed` quantifies a declaration over it.
* `within hooks body` is `scope body` with hooks that close each declaration.
* `deferred optional` makes a step that runs later see the same variable.
* `constE name` is the constant `name`, applied to the variable when its type starts with a relation of
  answers. Without a variable it throws, so no theorem is used at one relation by mistake.
* `externsE on` is the switch of a claim at the variable (`Source.Model.Externs`).
* `opened type` is the statement `type` without its quantifier, to read the form of a claim.
* `fixed env type` says whether the statement `type` is about one relation of answers and not about every
  one. The report lists that as a premise.

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.Answers

open Lean Meta Elab
open CertiLean.Source.Model

/-- The type of the relations of answers. -/
def typeE : Expr := mkConst ``ForeignAnswers

/-- No answer (`ForeignAnswers.none`). It fills the place of the variable where a statement does not name
it. -/
def emptyE : Expr := mkConst ``ForeignAnswers.none

/-- Whether the statement `type` starts with a relation of answers. -/
def quantified (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ domain _ _ => domain.isConstOf ``ForeignAnswers
  | _ => false

/-- The statement `type` without its quantifier over the relations of answers. The result is only for
reading the form of a claim: at `emptyE` a claim says nothing about a run with a foreign call. -/
def opened (type : Expr) : Expr :=
  if quantified type then type.consumeMData.bindingBody!.instantiate1 emptyE else type

/-- The variable of `scope`. -/
def current? : MetaM (Option Expr) := do
  return (← getLCtx).findDecl? fun declaration =>
    if declaration.type.isConstOf ``ForeignAnswers then some declaration.toExpr else none

/-- The variable of `scope`. -/
def current : MetaM Expr := do
  let some gives ← current?
    | throwError "a theorem for every relation of answers is used without a relation"
  return gives

/-- The constant `name`, at the variable of `scope` when it holds for every relation of answers. -/
def constE (name : Name) : MetaM Expr := do
  if quantified (← getConstInfo name).type then return mkApp (mkConst name) (← current)
  return mkConst name

/-- The statement and the proof of a theorem at the variable of `scope`. -/
def theoremAt (info : TheoremVal) : MetaM (Expr × Expr) := do
  unless quantified info.type do return (info.type, info.value)
  let gives ← current
  return (info.type.consumeMData.bindingBody!.instantiate1 gives, info.value.beta #[gives])

/-- The switch of a claim: the tables of standard externs at the variable of `scope`, or no table. -/
def externsE (on : Bool) : MetaM Expr := do
  if on then return mkApp (mkConst ``Externs.tables) (← current)
  return mkConst ``Externs.none

/-- Whether the switch `externs` of a claim has the tables of standard externs. -/
def tablesOn (externs : Expr) : Bool := externs.consumeMData.isAppOfArity ``Externs.tables 1

/-- The variable at which `fixed` reads a statement. No statement names it. -/
private def marker : Expr := .fvar ⟨`CertiLean.Tactic.Certify.Answers.marker⟩

/-- The statement or the value `e` at `marker`, when it starts with a relation of answers. -/
private def atMarker (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ domain body _ | .lam _ domain body _ =>
      if domain.isConstOf ``ForeignAnswers then body.instantiate1 marker else e
  | _ => e

/-- Whether `e` is a constant applied to a relation of answers other than `marker`, or to a switch that is
neither `Externs.none` nor `Externs.tables` at some relation. The types of the parameters of the constant
say which arguments are relations and switches. -/
private def misplaced (env : Environment) (e : Expr) : Bool := Id.run do
  let some info := e.getAppFn.constName?.bind env.find? | return false
  let mut type := info.type
  for argument in e.getAppArgs do
    let .forallE _ domain rest _ := type.consumeMData | return false
    type := rest
    let domain := domain.cleanupAnnotations
    let mut argument := argument.consumeMData
    -- `(Externs.tables gives).gives` is `gives`.
    if argument.isAppOfArity ``Externs.gives 1 && tablesOn argument.appArg! then
      argument := argument.appArg!.consumeMData.appArg!.consumeMData
    if domain.isConstOf ``ForeignAnswers && argument != marker then return true
    if domain.isConstOf ``Externs && !argument.isConstOf ``Externs.none && !tablesOn argument then
      return true
  return false

/-- **Whether the statement `type` is about one relation of answers and not about every one**: it names a
relation other than the variable of its quantifier, itself or in a definition of certify that it uses.
A claim at the relation that gives nothing says nothing about a run with a foreign call, and `opened` gives
it the form of a claim for every relation. A program has no relation of answers in it. -/
partial def fixed (env : Environment) (type : Expr) : Bool := go [atMarker type] {}
where
  go : List Expr → NameSet → Bool
    | [], _ => false
    | e :: rest, seen =>
        if (e.find? (misplaced env)).isSome then true else
          let (rest, seen) := e.getUsedConstants.foldl (init := (rest, seen)) fun (rest, seen) name =>
            if seen.contains name || !name.components.contains `certified then (rest, seen) else
              match env.find? name with
              | some (.defnInfo info) =>
                  if info.type.isConstOf ``CertiLean.CompCert.V318.Concrete.CheckedProgram then
                    (rest, seen.insert name)
                  else (atMarker info.value :: rest, seen.insert name)
              | _ => (rest, seen.insert name)
          go rest seen

/-- Runs `body` with a relation of answers `gives` as a local variable, the one in scope if there is
one. -/
def scope {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type}
    (body : n α) : n α := do
  if (← current?).isSome then body else withLocalDeclD `gives typeE fun _ => body

/-- The declaration `type`, `value` without the variable of `scope`. A theorem is quantified over it when
its statement names it, and a definition when its type or its value names it. The variable is the only one
that a declaration can have, so a free variable of a term is this one. -/
def closed (definition : Bool) (type value : Expr) : MetaM (Expr × Expr) := do
  let (type, value) := (← instantiateMVars type, ← instantiateMVars value)
  unless type.hasFVar || value.hasFVar do return (type, value)
  let gives ← current
  if type.hasFVar || definition then
    return (← mkForallFVars #[gives] type, ← mkLambdaFVars #[gives] value)
  return (type, value.replaceFVar gives emptyE)

/-- `scope body`, with hooks that close each declaration over the relation of answers. -/
def within {α : Type} (hooks : Module.Hooks) (body : Module.Hooks → TermElabM α) : TermElabM α :=
  scope <| body {
    addDefinition := fun name type value doc => do
      let (type, value) ← closed true type value
      hooks.addDefinition name type value doc
    addTheorem := fun name type value doc => do
      let (type, value) ← closed false type value
      hooks.addTheorem name type value doc }

/-- Adds a theorem, closed over the relation of answers. -/
def addTheorem (name : Name) (type value : Expr) (doc : String) : MetaM KernelCost := do
  let (type, value) ← closed false type value
  Certify.addTheorem name type value doc

/-- `optional`, whose steps run later and outside the scope of `within`, with the variable of this
scope in each step. -/
def deferred (optional : String → TermElabM Unit → TermElabM Unit) :
    MetaM (String → TermElabM Unit → TermElabM Unit) := do
  let (variables, instances) := (← getLCtx, ← getLocalInstances)
  return fun step action => optional step (withLCtx variables instances action)

end CertiLean.Tactic.Certify.Answers
