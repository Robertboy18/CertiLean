/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere

/-!
# The claims with the closed terms as the program computes them

The claim of a function over every closed world has a condition on the closures that its closed
terms reach. A caller cannot choose what a closed term holds, so `certilean_everywhere` also adds a
claim that has in place of this condition the premise that the closed terms have the contents which
the program computes (`EndToEnd.RouteFunction.RefinesOverEveryCaller`). The certificate then has to
have the function of every closure that they can hold. The module checks for which functions the
generator finds these functions and adds the claim:

* `stored`: the closed term is a static object, a closure of `last`;
* `packed`: the closed term is a once cell, and its initializer builds a closure of `last`, in a
  pair;
* `nested`: the initializer of the once cell reads another closed term, which holds the closure;
* `cached`: the closed term is a once cell without closures;
* `beside`: `certilean` gives the function a certificate without `last`, and the claim comes from a
  second certificate, which has it;
* `applied`: the initializer applies a closure. There is no such run in the source model that the
  premise is about, so there is no claim, and the condition on the closures stays;
* `foreign`: the closed term is a closure of a function without a certificate, and again the
  condition stays.

The test `StoredClosure` has a run in C where the premise is proved, and `WorldAudit` has the test of the
audit of these claims.
-/

namespace CertiLeanTest.Certify.ClosedTerms

open Lean Elab Command
open CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- Returns its argument. -/
@[noinline] def last (xs : List Nat) : List Nat := xs

/-- Applies its argument to the empty list. -/
@[noinline] def atNil (g : List Nat → List Nat) : List Nat := g []

/-- A list of two numbers. -/
@[noinline] def twice (n : Nat) : List Nat := [n, n]

/-- A pair with a closure. -/
@[noinline] def pack (g : List Nat → List Nat) (n : Nat) : (List Nat → List Nat) × Nat := (g, n)

/-- A pair of pairs. -/
@[noinline] def pair (p : (List Nat → List Nat) × Nat) :
    ((List Nat → List Nat) × Nat) × ((List Nat → List Nat) × Nat) := (p, p)

/-- A function in C with no contract. -/
@[extern "certilean_test_closed_terms_unknown"] opaque unknown (xs : List Nat) : List Nat

/-- Applies `f` to a closure that Lean keeps in a static object. -/
def stored (f : (List Nat → List Nat) → List Nat) : List Nat := f last

/-- Applies `f` to a pair that an initializer computes from a closure. -/
def packed (f : (List Nat → List Nat) × Nat → List Nat) : List Nat := f (pack last 3)

/-- Applies `f` to a value that an initializer computes from another closed term. -/
def nested (f : ((List Nat → List Nat) × Nat) × ((List Nat → List Nat) × Nat) → List Nat) :
    List Nat := f (pair (pack last 3))

/-- Applies `f` to a list that an initializer computes. -/
def cached (f : List Nat → List Nat) : List Nat := f (twice 5)

/-- Applies `f` as `stored` does. -/
def beside (f : (List Nat → List Nat) → List Nat) : List Nat := f last

/-- Applies `f` to a list that an initializer computes by an application of a closure. -/
def applied (f : List Nat → List Nat) : List Nat := f (atNil last)

/-- Applies `f` to a closure of a function without a certificate. -/
def foreign (f : (List Nat → List Nat) → List Nat) : List Nat := f unknown

/-- `closed_terms f` prints for the certificate of `f` the functions of the closures that its closed
terms can hold, when there is the claim with the closed terms as the program computes them, and else
why the module cannot be completed with these functions (`RouteClosedTerms.completed`). It also says
whether there is the claim over every closed world. -/
elab "closed_terms " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let ns := f ++ `certified
  let env ← getEnv
  let recording ← evalRecording (ns ++ `record)
  let .ok evaluation := evaluate Config.lp64InlineClosure recording | throwError "no evaluation"
  let every := [ns, ns ++ `worlds].any fun ns => env.contains (ns ++ `refines_over_every_world)
  let terms := ns ++ `worlds ++ `closed_terms
  if env.contains (ns ++ `worlds ++ `refines_over_every_caller) then
    let held ← Meta.whnf (← Meta.mkAppM ``ClosedTerms.held #[Lean.mkConst terms])
    logInfo m!"over every world {every}, computed, held {held}"
  else
    match RouteClosedTerms.completed f recording evaluation []
        (RouteEverywhere.outsideAt f recording evaluation) with
    | .ok roots => logInfo m!"over every world {every}, no claim, with the functions {roots}"
    | .error reason => logInfo m!"over every world {every}, no claim: {reason}"

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere stored

/-- info: over every world true, computed, held [`CertiLeanTest.Certify.ClosedTerms.last._boxed] -/
#guard_msgs in
closed_terms stored

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere packed

/-- info: over every world true, computed, held [`CertiLeanTest.Certify.ClosedTerms.last._boxed] -/
#guard_msgs in
closed_terms packed

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere nested

/-- info: over every world true, computed, held [`CertiLeanTest.Certify.ClosedTerms.last._boxed] -/
#guard_msgs in
closed_terms nested

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere cached

/-- info: over every world true, computed, held [] -/
#guard_msgs in
closed_terms cached

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beside

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere beside

/-- info: over every world true, computed, held [`CertiLeanTest.Certify.ClosedTerms.last._boxed] -/
#guard_msgs in
closed_terms beside

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere applied

/--
info: over every world true, no claim: the initializer of
CertiLeanTest.Certify.ClosedTerms.applied._closed_0 applies a closure
-/
#guard_msgs in
closed_terms applied

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere foreign

/--
info: over every world true, no claim: the counted route has no call target for
`CertiLeanTest.Certify.ClosedTerms.unknown`
-/
#guard_msgs in
closed_terms foreign

/-! ## The statements -/

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The switches of the modules that release objects. -/
abbrev need : RouteConfig :=
  ({ drops := true, closures := true, tags := false, scalars := false, arrays := false } :
    RouteNeeds)

/-- The claim of `stored`, for any value of its closed term. The premise is in the statement
`RefinesOverEveryCaller`. -/
example (value : Name → SourceValue) :
    (stored.certified.route_function value).RefinesOverEveryCaller
      stored.certified.worlds.closed_terms stored.certified.input need :=
  stored.certified.worlds.refines_over_every_caller value nofun

/-- The claim of `packed`, for any value of its closed term with the type of this term. -/
example (value : Name → SourceValue)
    (typed : ∀ entry ∈ packed.certified.cells, GeneratedValueType (value entry.1) entry.2.1) :
    (packed.certified.route_function value).RefinesOverEveryCaller
      packed.certified.worlds.closed_terms packed.certified.input need :=
  packed.certified.worlds.refines_over_every_caller value typed

/-- The claim of `beside` comes from the second certificate. -/
example (value : Name → SourceValue) :
    (beside.certified.worlds.route_function value).RefinesOverEveryCaller
      beside.certified.worlds.closed_terms beside.certified.worlds.input need :=
  beside.certified.worlds.refines_over_every_caller value nofun

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms stored.certified.worlds.refines_over_every_caller
  packed.certified.worlds.refines_over_every_caller
  nested.certified.worlds.refines_over_every_caller
  cached.certified.worlds.refines_over_every_caller
  beside.certified.worlds.refines_over_every_caller

end CertiLeanTest.Certify.ClosedTerms
