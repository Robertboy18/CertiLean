/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.Everywhere

/-! # Report the two outcomes at an arbitrary runtime

A return in the specified relation is one possibility. The other is a
reachable external call with no silent outcome in one required set.
The two statements differ in the obligations concerning other closures.
-/

public meta section

namespace CertiLeanCertify

open Lean CertiLean.Tactic.Certify

/-- The two audited specializations of the runtime completion theorem. -/
structure RuntimeClaims where
  /-- The caller supplies the condition on other closures. -/
  caller : Name
  /-- All reachable closures belong to the given closed world. -/
  worlds : Name

/-- Use only newly generated theorems with the expected conclusion. A
pre-existing declaration with a matching suffix cannot supply evidence. -/
def runtimeClaims? (before after : Environment) (ns : Name) : Option RuntimeClaims := do
  let get := fun suffix => do
    let n := ns ++ suffix
    guard (!before.contains n)
    let some (.thmInfo info) := after.find? n | none
    guard (info.type.getForallBody.isAppOf ``CertiLean.EndToEnd.RouteCallRuns)
    return n
  return ⟨← get `runs_in, ← get `runs_over_worlds⟩

/-- Exactly the alternative expressed by `RouteCallRuns`. Neither a
deterministic call nor an external allocator that always succeeds is assumed. -/
def RuntimeClaims.outcome : String :=
  "A covered source run has a matching silent C return or reaches an external call \
    missing a required silent outcome."

/-- The claim of the counted route with a premise on closures that the certification of a function
with the certificate names `ns` added (`added`): the source of the claims over worlds
(`RouteEverywhere.closureSource?`). -/
def closureClaim? (ns : Name) (added : Array Name) : CoreM (Option Name) :=
  ([`refines, `refines_counted, `again.refines].map (ns ++ ·) |>.filter added.contains).findSomeM?
    RouteEverywhere.closureSource?

end CertiLeanCertify
