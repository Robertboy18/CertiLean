/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a call of a member that begins with object `cases`

A body `let y := g xs; next` whose call is an ordinary call of a member `g` of its module whose
body begins with `cases` on an object parameter is taken by the tagged call route
(`TaggedCall.certify?`): the member's body passes the strict run check with `cases`
(`BodyProfile.checkRunCases`) on its parameters, all owned, and the caller's body passes
`BodyProfile.checkRunTaggedCall` against the member's tagged run call target
(`TaggedRunCallTarget.ofClosedCases`), each by one kernel evaluation. `refines` is then
`TaggedStaticsCountedRefines`, from `BodyProfile.checkRunTaggedCall_closedCases`. The theorem holds
for every pair of bodies that the checks accept; the functions below are examples.

* `wrapRest` wraps the rest of a term after a call of `restOf`, whose body is an object `cases`.
  Before this route it was rejected in phase G: the body validator has no case for the call.
* `restName` matches on the result of the call. The run check has no object `cases` after the
  call, so this route rejects it in phase G. The counted route (`Tactic.Certify.CountedRoute`), one
  of the last passes, has a join point there and certifies it.
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.TaggedCall

/-- A tree of integer sums: an object `cases` on it has three constructor arms. -/
inductive Term where
  | num (k : Int)
  | add (a : Int) (rest : Term)
  | wrap (rest : Term)

/-- The term after the head constructor, or the number itself. It is not inlined, so that its
callers keep the call. -/
@[noinline] def restOf (t : Term) : Term :=
  match t with
  | .num _ => t
  | .add _ r => r
  | .wrap r => r

/-- The rest of `t`, wrapped. -/
def wrapRest (t : Term) : Term :=
  .wrap (restOf t)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wrapRest

/-- `refines` of `wrapRest` is `TaggedStaticsCountedRefines` at the program and the runtime of the
inline-closure header, to headroom 0, at every value of the statics (here none). -/
example :=
  (wrapRest.certified.refines :
    ∀ value, TaggedStaticsCountedRefines
      (Closing.Input.headerProgram wrapRest.certified.input wrapRest.certified.inline_closure)
      (Closing.Input.headerRuntime wrapRest.certified.input wrapRest.certified.inline_closure)
      _ _ _ ⟨_, value⟩ (OnceTarget.statics [] value)
      wrapRest.certified.function wrapRest.certified.declaration wrapRest.certified.code _ 0)

/-- The name of the head constructor of the rest of `t`. -/
def restName (t : Term) : String :=
  match restOf t with
  | .num _ => "num"
  | .add _ _ => "add"
  | .wrap _ => "wrap"

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.TaggedCall.restName (witness hole, without node checks): let _x.8 := CertiLeanTest.Certify.TaggedCall.restOf t.7; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes restName

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean restName

/-- `refines` of `restName` is the claim of the counted route, at every value of the string
literals. -/
example := (restName.certified.refines : ∀ value, _ →
  HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ (asked := []))

end CertiLeanTest.Certify.TaggedCall
