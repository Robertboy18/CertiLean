/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Module

/-!
# The members' inputs and readiness theorems, added once for several module routes

The module, self tail, warm and contract module routes of `certilean` each add the input
`f.certified.callee.g.input` and the readiness theorem `f.certified.callee.g.ready` of every member `g`
of the module of `f` (`Module.addMembersWithRoots`), and a route that fails leaves the environment
as before it. `keepingMembers` runs such a route from the environment with the members'
declarations that the routes before it added, and does not add a declaration of a member again
that the environment has with the same type (and value, for an input): the kernel checks each
member's readiness once for these routes. A route that fails leaves the environment as before it,
and the members' declarations it added before any other declaration are kept for the next route.
This is meta code: it adds no theorem and changes no statement; the verdicts are those of the
routes run one after another from the environment before them.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Module

open Lean Meta Elab

/-- Whether `name` is the input or the readiness theorem of a member of a module in the namespace
`ns` of its root (`addMemberInputWithRoots`, `addLineReady`). -/
def memberDeclaration (ns name : Name) : Bool :=
  (ns ++ `callee).isPrefixOf name && match name with
    | .str _ last => last == "input" || last == "ready"
    | _ => false

/-- `route` at the hooks `hooks`, from the environment `kept`, which extends the current one by
inputs and readiness theorems of members of the module of the root with the namespace `ns`
(`memberDeclaration`), added by the routes before it. In `route` a member's input that the
environment has with the same type and value, or its readiness theorem with the same statement, is
not added again, so that the kernel checks it once for all these routes. When `route` throws or
its result fails `ok`, the environment and the messages are the current ones again and `kept` the
environment after the members' declarations that `route` added before any other declaration. -/
def keepingMembers {α : Type} (ns : Name) (kept : IO.Ref Environment) (ok : α → Bool)
    (hooks : Hooks) (route : Hooks → TermElabM α) : TermElabM α := do
  let before ← Before.now
  -- The environment after the members' declarations, while `route` has added no other one.
  let after ← IO.mkRef ((← kept.get), true)
  let record (name : Name) : TermElabM Unit := do
    let (last, members) ← after.get
    if members then
      if memberDeclaration ns name then after.set ((← getEnv), true) else after.set (last, false)
  let keeping : Hooks :=
    { addDefinition := fun name type value doc => do
        let current ← getEnv
        if let some (.defnInfo info) := current.find? name then
          if memberDeclaration ns name && info.type == type && info.value == value then return
        hooks.addDefinition name type value doc
        record name
      addTheorem := fun name type value doc => do
        let current ← getEnv
        if let some (.thmInfo info) := current.find? name then
          if memberDeclaration ns name && info.type == type then return 0
        let heartbeats ← hooks.addTheorem name type value doc
        record name
        return heartbeats }
  let failed : TermElabM Unit := do
    let (last, _) ← after.get
    kept.set last
    before.restore
  setEnv (← kept.get)
  let result ← try route keeping catch error => failed; throw error
  unless ok result do failed
  return result

end CertiLean.Tactic.Certify.Module
