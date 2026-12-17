/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import Lean

/-!
# Restating library declarations over base copies

When a library definition is deleted in favour of a more general one, the statements that named it
now name the general one instead. `restate root toBase skip` takes every library declaration (from
a module under `CertiLean`, not skipped, not internal) whose statement, or whose body if it is a
definition, contains a subterm that `toBase` rewrites (to the base copy of the deleted definition),
and adds

- the statement with every such subterm rewritten (also inside the arguments of a rewritten one),
  as `root ++ <name>`, proved by the declaration itself (a theorem for a proposition, an opaque
  definition otherwise), and
- for a definition whose body changes, the equation `<rewritten body> = <name>` as
  `root ++ <name> ++ base_value`, proved by `rfl`.

The kernel checks each of them, so every statement and every definition body over the base copies
is the current one. It returns the number of restated statements and bodies, and the declarations
whose statement or body still names `general` after the rewriting (the general definition at
arguments that are no base form).
-/

namespace CertiLeanTest.Restated

open Lean Elab Command Meta

/-- Every library declaration over the rewritten subterms, restated over the base copies (see the
module docstring). -/
def restate (root : Name) (toBase : Expr → Option Expr) (skip : Name → Bool)
    (general : Option Name := none) : CommandElabM (Nat × Array Name) := do
  let env ← getEnv
  let rewrites (e : Expr) : Bool := (e.find? fun t => (toBase t).isSome).isSome
  let names (e : Expr) : Bool := general.any e.getUsedConstants.contains
  -- a rewritten subterm keeps its arguments, which may hold further rewritable subterms
  let rewrite (e : Expr) : Expr := Id.run do
    let mut e := e
    for _ in [0:64] do
      unless rewrites e do break
      e := e.replace toBase
    return e
  let mut restated := 0
  let mut left : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless (`CertiLean).isPrefixOf env.header.moduleNames[index.toNat]! do continue
    if info.isUnsafe || name.isInternal || skip name then continue
    let levelParams := info.levelParams
    let current := mkConst name (levelParams.map mkLevelParam)
    if rewrites info.type then
      let type := rewrite info.type
      let prop ← liftTermElabM <| isProp type
      let declaration :=
        if prop then
          Declaration.thmDecl { name := root ++ name, levelParams, type, value := current }
        else
          Declaration.defnDecl
            { name := root ++ name, levelParams, type, value := current, hints := .opaque,
              safety := .safe }
      liftCoreM <| addDecl declaration
      restated := restated + 1
      if names type then left := left.push name
    else if names info.type then
      left := left.push name
    if let .defnInfo definition := info then
      if rewrites definition.value then
        let value := rewrite definition.value
        let (type, proof) ← liftTermElabM do
          return (← mkEq value current, ← mkEqRefl current)
        liftCoreM <| addDecl <| Declaration.thmDecl
          { name := root ++ name ++ `base_value, levelParams, type, value := proof }
        restated := restated + 1
        if names value then left := left.push name
      else if names definition.value then
        left := left.push name
  return (restated, left)

end CertiLeanTest.Restated
