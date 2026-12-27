/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Attributes
public meta import Lean.Elab.Command

public import CertiLean.Base.Attributes
public import Lean.Elab.Command

/-!
# Constants that stop kernel evaluation

A kernel decision such as `kernel_rfl` or `kernel_eval` only finishes when
the kernel can unfold every definition the computation reaches. This module
finds the constants that will stop it, before anyone waits on a failing
check. `kernelBlockers` walks breadth-first from the given roots through
definition values. It does not enter theorem values or binder types, and it
stops at constructors, recursors, inductive types, quotient primitives, the
`Nat` operations the kernel computes natively, and the well-founded fixpoint
operators. It reports

* opaque constants (this covers `partial` definitions and `opaque`
  declarations with `implemented_by` or `extern`), which the kernel never
  unfolds, and axioms whose type is not a proposition, such as
  `Classical.choice`, as hard blockers;
* definitions whose value applies `WellFounded.fix`, as soft blockers: the
  kernel unfolds them only as far as the accessibility proofs reduce, which is
  slow or never. `WellFounded.Nat.fix` reduces on closed measures and is not
  reported.

Axioms whose type is a proposition (`propext`, `Quot.sound`) only occur in
proofs and casts, which the kernel does not need to reduce, so they are not
reported. A walk is an approximation in one direction only: a reported
constant can still reduce in a particular call, but a computation whose walk
reports nothing reduces unless it runs out of time.

`#kernel_blockers e` prints the blockers reachable from the constants of
`e`. `#assert_kernel_reducible c₁, …, cₙ` fails when a blocker reachable from
one of the `cᵢ` is not tagged `@[kernel_exempt "reason"]`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.KernelBlockers

open Lean Meta Elab Command

/-- Why a constant stops kernel evaluation. -/
inductive Kind where
  /-- An opaque constant: the kernel never unfolds it. -/
  | opaque
  /-- An axiom whose type is not a proposition: it has no value at all. -/
  | axiom
  /-- A definition through `WellFounded.fix`: it reduces slowly or not at all. -/
  | wellFounded
  deriving Repr

/-- The name of a kind in a blocker report: `opaque`, `axiom` or `well-founded`. -/
instance : ToString Kind where
  toString
    | .opaque => "opaque"
    | .axiom => "axiom"
    | .wellFounded => "well-founded"

/-- A constant that stops kernel evaluation, with one path to it from a root. -/
structure KernelBlocker where
  /-- The blocking constant. -/
  const : Name
  /-- Why it blocks. -/
  kind : Kind
  /-- The constants from a root to `const`, both included. -/
  path : List Name

/-- The `Nat` operations that the kernel computes on literals. -/
def nativeConstants : List Name := [
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd,
  ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
  ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow ]

/-- The fixpoint operators whose use makes a definition a soft blocker. -/
def wellFoundedFixpoints : List Name := [``WellFounded.fix, ``WellFounded.fixF]

/--
The constants that occur in `e` outside binder types, `let` types and
dependent function types.
-/
partial def valueConstants (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const name _ => acc.insert name
  | .app f a => valueConstants a (valueConstants f acc)
  | .lam _ _ body _ => valueConstants body acc
  | .letE _ _ value body _ => valueConstants body (valueConstants value acc)
  | .mdata _ e => valueConstants e acc
  | .proj _ _ e => valueConstants e acc
  | _ => acc

/--
The kernel blockers reachable from `roots`, in breadth-first order, each with
the first path the walk found to it.
-/
def kernelBlockers (roots : Array Name) : MetaM (Array KernelBlocker) := do
  let env ← getEnv
  let mut parent : NameMap Name := {}
  let mut visited : NameSet := {}
  let mut queue := roots
  let mut index := 0
  let mut found := #[]
  for root in roots do visited := visited.insert root
  while h : index < queue.size do
    let name := queue[index]
    index := index + 1
    if nativeConstants.contains name || wellFoundedFixpoints.contains name then
      continue
    let path := Id.run do
      let mut path := [name]
      let mut current := name
      for _ in [0:queue.size] do
        match parent.find? current with
        | some previous => path := previous :: path; current := previous
        | none => break
      return path
    let mut successors : NameSet := {}
    match env.find? name with
    | some (.axiomInfo info) =>
        unless ← isProp info.type do
          found := found.push { const := name, kind := .axiom, path }
    | some (.opaqueInfo _) =>
        found := found.push { const := name, kind := .opaque, path }
    | some (.defnInfo info) =>
        successors := valueConstants info.value
        if wellFoundedFixpoints.any successors.contains then
          found := found.push { const := name, kind := .wellFounded, path }
    | _ => pure ()
    for successor in successors do
      unless visited.contains successor do
        visited := visited.insert successor
        parent := parent.insert successor name
        queue := queue.push successor
  return found

/-- The reason recorded by `@[kernel_exempt]` for `name`, if any. -/
def exemption? (env : Environment) (name : Name) : Option String :=
  kernelExemptAttr.getParam? env name

/-- One line describing a blocker, with its exemption if there is one. -/
def KernelBlocker.describe (env : Environment) (blocker : KernelBlocker) :
    MessageData :=
  let exempt := match exemption? env blocker.const with
    | some reason => m!" (exempt: {reason})"
    | none => m!""
  m!"{blocker.const} [{toString blocker.kind}]{exempt}, via {blocker.path}"

/-- The blockers reachable from the constants of a closed term. -/
def blockersOfTerm (term : Expr) : MetaM (Array KernelBlocker) := do
  let term ← instantiateMVars term
  kernelBlockers (valueConstants term).toArray

/--
`#kernel_blockers e` elaborates the term `e` and prints every kernel blocker
reachable from its constants (see the module docstring), with one path to it
and its `@[kernel_exempt]` reason if it has one. It prints
`no kernel blockers` when the walk finds none. It adds no declaration.
-/
syntax (name := kernelBlockersCmd) "#kernel_blockers " term : command

/-- Elaborates `#kernel_blockers e`: elaborates `e` and logs the blockers of `blockersOfTerm`, one per line
(`KernelBlocker.describe`), or `no kernel blockers`. -/
@[command_elab kernelBlockersCmd]
def elabKernelBlockers : CommandElab := fun stx => do
  match stx with
  | `(#kernel_blockers $term) =>
      liftTermElabM do
        let term ← Term.elabTerm term none
        Term.synthesizeSyntheticMVarsNoPostponing
        let blockers ← blockersOfTerm term
        let env ← getEnv
        if blockers.isEmpty then
          logInfo "no kernel blockers"
        else
          logInfo <| MessageData.joinSep
            (blockers.toList.map (·.describe env)) Format.line
  | _ => throwUnsupportedSyntax

/--
`#assert_kernel_reducible c₁, …, cₙ` succeeds silently when every kernel
blocker reachable from the constants `cᵢ` is tagged
`@[kernel_exempt "reason"]`, and otherwise fails with the list of the
untagged blockers and a path to each. It adds no declaration.
-/
syntax (name := assertKernelReducible)
  "#assert_kernel_reducible " ident,+ : command

/-- Elaborates `#assert_kernel_reducible c₁, …, cₙ`: resolves each name to one constant, walks from them
(`kernelBlockers`), and throws an error listing the blockers that have no `@[kernel_exempt]` reason. -/
@[command_elab assertKernelReducible]
def elabAssertKernelReducible : CommandElab := fun stx => do
  match stx with
  | `(#assert_kernel_reducible $names,*) =>
      liftTermElabM do
        let roots ← names.getElems.mapM fun name =>
          realizeGlobalConstNoOverloadWithInfo name
        let env ← getEnv
        let blockers := (← kernelBlockers roots).filter fun blocker =>
          (exemption? env blocker.const).isNone
        unless blockers.isEmpty do
          throwError m!"#assert_kernel_reducible: kernel blockers{indentD
            (MessageData.joinSep (blockers.toList.map (·.describe env))
              Format.line)}"
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.KernelBlockers
