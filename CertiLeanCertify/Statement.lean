/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Axioms

/-!
# JSON observation of theorem statements

`nameComponents` writes a name as the JSON array of its components, numbers as numbers and strings
as strings, so a string component that contains a dot stays one component. `Statement.expr` writes
a closed kernel expression as JSON: bound variables as de Bruijn indices, universe parameters by
their position in the theorem's list, binder names and metadata dropped, binder kinds, constant
names, literals and projections kept. It fails on loose bound variables, free variables,
metavariables and universe parameters missing from the list. `Statement.observe role name` reads
the theorem `name` in the current environment and returns its role, its name, its number of
universe parameters, its type written this way and the sorted list of its axioms
(`CertiLean.Tactic.Axioms.of`); it fails when `name` is not a theorem.
-/

public meta section

namespace CertiLeanCertify

open Lean

/-- Keep numeric and string name components distinct, including strings containing dots. -/
def nameComponents (name : Name) : Json :=
  Json.arr <| name.components.toArray.map fun
    | .num _ value => toJson value
    | .str _ value => toJson value
    | .anonymous => Json.null

namespace Statement

private def node (kind : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[Json.str kind] ++ fields)

private def level (parameters : List Name) : Level → Except String Json
  | .zero => pure (node "zero")
  | .succ pred => return node "succ" #[← level parameters pred]
  | .max left right => return node "max" #[← level parameters left, ← level parameters right]
  | .imax left right => return node "imax" #[← level parameters left, ← level parameters right]
  | .param name => do
    let some index := parameters.idxOf? name | throw "unbound universe parameter"
    return node "param" #[toJson index]
  | .mvar _ => throw "universe metavariable"

private def binder : BinderInfo → Json
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

/-- The closed kernel expression modulo binder spellings, universe parameter spellings and metadata.
Constant names are not rewritten. This observes a statement, not the meanings of its constants. -/
def expr (parameters : List Name) (depth : Nat) : Expr → Except String Json
  | .bvar index => do
    unless index < depth do throw "loose bound variable"
    return node "bvar" #[toJson index]
  | .fvar _ => throw "free variable"
  | .mvar _ => throw "expression metavariable"
  | .sort sortLevel => return node "sort" #[← level parameters sortLevel]
  | .const name levels => return node "const" #[nameComponents name,
      Json.arr (← levels.toArray.mapM (level parameters))]
  | .app fn argument => return node "app" #[← expr parameters depth fn,
      ← expr parameters depth argument]
  | .lam _ type body info => return node "lambda" #[binder info, ← expr parameters depth type,
      ← expr parameters (depth + 1) body]
  | .forallE _ type body info => return node "forall" #[binder info, ← expr parameters depth type,
      ← expr parameters (depth + 1) body]
  | .letE _ type value body nondep => return node "let" #[toJson nondep, ← expr parameters depth type,
      ← expr parameters depth value, ← expr parameters (depth + 1) body]
  | .lit (.natVal value) => pure (node "nat" #[toJson value])
  | .lit (.strVal value) => pure (node "string" #[toJson value])
  | .mdata _ body => expr parameters depth body
  | .proj name field body => return node "projection" #[nameComponents name, toJson field,
      ← expr parameters depth body]

/-- Read the named theorem itself and collect its axiom dependencies in the certifying environment. -/
def observe (role : String) (name : Name) : CoreM Json := do
  let some (.thmInfo info) := (← getEnv).find? name | throwError "{name} is not a theorem"
  let type ← ofExcept (expr info.levelParams 0 info.type)
  let axioms ← CertiLean.Tactic.Axioms.of name
  return Json.mkObj [("role", toJson role), ("theorem", nameComponents name),
    ("universeParameters", toJson info.levelParams.length), ("type", type),
    ("axioms", toJson (axioms.map nameComponents))]

end Statement

end CertiLeanCertify
