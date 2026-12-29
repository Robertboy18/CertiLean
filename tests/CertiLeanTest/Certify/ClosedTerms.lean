/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere

/-!
# The claims in the states of the program

The claim of a function over every closed world has a condition on the closures that its closed
terms reach. A caller cannot choose what a closed term holds, so `certilean_everywhere` also adds a
claim without this condition, about the states that the program reaches after the initializers of
these closed terms (`EndToEnd.RouteFunction.RefinesOverEveryState`). It comes from one with the
premise that the closed terms have the contents which the program computes
(`EndToEnd.RouteFunction.RefinesOverEveryCaller`). The functions of the closures that they can hold and
that the certificate does not certify are the list `needs` of these claims, and the world has to have
them. The module checks for which functions the generator adds the claims, and with which `needs`:

* `stored`: the closed term is a static object, a closure of `last`;
* `packed`: the closed term is a once cell, and its initializer builds a closure of `last`, in a
  pair;
* `nested`: the initializer of the once cell reads another closed term, which holds the closure;
* `cached`: the closed term is a once cell without closures;
* `released`: the certificate of `certilean` has `last` too, so one certificate serves all claims
  (`RouteClosedTerms.further`);
* `beside`: with the function of the closure the certificate would ask more of the memory of a caller,
  for only this function releases an object. `certilean` gives a certificate without it, so the claim
  asks that the world has it;
* `apart`: the same, for the function of the closure reads a closed term that the module does not read
  without it;
* `applied`: the initializer applies a closure. There is no such run in the source model of the
  initializers, so there is no such claim, and the condition on the closures stays;
* `foreign`: the closed term is a closure of a function without a certificate. The claim names this
  function too, and there is no world with it.

`packed_reached` shows for a certificate with an initializer that its program reaches such a state,
where the closed term has a value of its type: the kernel runs the initializer from the static
objects of the C file. The test `StoredClosure` has a run in C from a state of the program, and
`WorldAudit` has the test of the audit of these claims.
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

/-- Returns its argument, or a list that Lean keeps in a static object when it is empty. -/
@[noinline] def orSevens : List Nat → List Nat
  | [] => [7, 7]
  | x :: xs => x :: xs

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

/-- Applies `f` as `stored` does. Its module releases nothing. -/
def beside (f : (List Nat → List Nat) → List Nat) : List Nat := f last

/-- Applies `f` to a closure that Lean keeps in a static object and to a part of a pair, which it
releases. -/
def released (f : (List Nat → List Nat) → List Nat → List Nat) (pair : List Nat × Nat) :
    List Nat := f last pair.1

/-- Applies `f` to a closure of a function that reads a closed term. -/
def apart (f : (List Nat → List Nat) → List Nat) : List Nat := f orSevens

/-- Applies `f` to a list that an initializer computes by an application of a closure. -/
def applied (f : List Nat → List Nat) : List Nat := f (atNil last)

/-- Applies `f` to a closure of a function without a certificate. -/
def foreign (f : (List Nat → List Nat) → List Nat) : List Nat := f unknown

/-- `closed_terms f` prints for the certificate of `f` the functions of the closures that its closed
terms can hold and those that a world has to have, when there is the claim in the states of the
program, and else why the module cannot be completed with these functions
(`RouteClosedTerms.completed`). It also says whether there is the claim over every closed world. -/
elab "closed_terms " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let ns := f ++ `certified
  let env ← getEnv
  let recording ← evalRecording (ns ++ `record)
  let .ok evaluation := evaluate Config.lp64InlineClosure recording | throwError "no evaluation"
  let every := [ns, ns ++ `worlds].any fun ns => env.contains (ns ++ `refines_over_every_world)
  let terms := ns ++ `worlds ++ `closed_terms
  if let some claim := env.find? (ns ++ `worlds ++ `refines_over_every_state) then
    let held ← Meta.whnf (← Meta.mkAppM ``ClosedTerms.held #[Lean.mkConst terms])
    logInfo m!"over every world {every}, in every state of the program, held {held}, needs \
      {claim.type.getForallBody.appArg!}"
  else
    match RouteClosedTerms.completed f recording evaluation [] with
    | .ok roots => logInfo m!"over every world {every}, no claim, with the functions {roots}"
    | .error reason => logInfo m!"over every world {every}, no claim: {reason}"

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere stored

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.last._boxed], needs []
-/
#guard_msgs in
closed_terms stored

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere packed

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.last._boxed], needs []
-/
#guard_msgs in
closed_terms packed

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere nested

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.last._boxed], needs []
-/
#guard_msgs in
closed_terms nested

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere cached

/-- info: over every world true, in every state of the program, held [], needs [] -/
#guard_msgs in
closed_terms cached

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean released

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere released

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.last._boxed], needs []
-/
#guard_msgs in
closed_terms released

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beside

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere beside

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.last._boxed], needs
[`CertiLeanTest.Certify.ClosedTerms.last._boxed]
-/
#guard_msgs in
closed_terms beside

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean apart

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere apart

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.orSevens], needs
[`CertiLeanTest.Certify.ClosedTerms.orSevens]
-/
#guard_msgs in
closed_terms apart

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere applied

/--
info: over every world true, no claim: the initializer of
CertiLeanTest.Certify.ClosedTerms.applied._closed_0 applies a closure
-/
#guard_msgs in
closed_terms applied

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere foreign

/--
info: over every world true, in every state of the program, held
[`CertiLeanTest.Certify.ClosedTerms.unknown._boxed], needs
[`CertiLeanTest.Certify.ClosedTerms.unknown._boxed]
-/
#guard_msgs in
closed_terms foreign

/-! ## The statements -/

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The switches of the modules that release objects. -/
abbrev need : RouteConfig :=
  ({ drops := true, closures := true, tags := false, scalars := false, arrays := false } :
    RouteNeeds)

/-- The claim of `stored`, for any value of its closed term. That the caller is in a state that the
program reaches is in the statement `RefinesOverEveryState`. -/
example (value : Name → SourceValue) :
    (stored.certified.route_function value).RefinesOverEveryState
      stored.certified.worlds.closed_terms stored.certified.input need :=
  stored.certified.worlds.refines_over_every_state value nofun

/-- The claim of `packed`, for any value of its closed term with the type of this term. -/
example (value : Name → SourceValue)
    (typed : ∀ entry ∈ packed.certified.cells, GeneratedValueType (value entry.1) entry.2.1) :
    (packed.certified.route_function value).RefinesOverEveryState
      packed.certified.worlds.closed_terms packed.certified.input need :=
  packed.certified.worlds.refines_over_every_state value typed

/-- The claim of `released` comes from the certificate of `certilean`, which also has the function of
the closure: its module releases objects as that of `released` does. -/
example (value : Name → SourceValue) :
    (released.certified.route_function value).RefinesOverEveryState
      released.certified.worlds.closed_terms released.certified.input need :=
  released.certified.worlds.refines_over_every_state value nofun

/-- The claim of `beside` comes from the certificate of `certilean` too. This one does not have the
function of the closure, which releases its argument: with it the claim would ask more of the memory
of a caller. So the claim is about the closed worlds that have this function. -/
example (value : Name → SourceValue) :
    (beside.certified.route_function value).RefinesOverEveryState
      beside.certified.worlds.closed_terms beside.certified.input { need with drops := false }
      [`CertiLeanTest.Certify.ClosedTerms.last._boxed] :=
  beside.certified.worlds.refines_over_every_state value nofun

/-- The claim of `apart` is also about the closed worlds that have the function of the closure, which
reads a closed term itself. -/
example (value : Name → SourceValue) :
    (apart.certified.route_function value).RefinesOverEveryState
      apart.certified.worlds.closed_terms apart.certified.input { need with drops := false }
      [`CertiLeanTest.Certify.ClosedTerms.orSevens] :=
  apart.certified.worlds.refines_over_every_state value nofun

/-- The claim with the premise on the contents of the closed term, from which that of `packed`
comes. -/
example (value : Name → SourceValue)
    (typed : ∀ entry ∈ packed.certified.cells, GeneratedValueType (value entry.1) entry.2.1) :
    (packed.certified.route_function value).RefinesOverEveryCaller
      packed.certified.worlds.closed_terms packed.certified.input need :=
  packed.certified.worlds.refines_over_every_caller value typed

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms stored.certified.worlds.refines_over_every_state
  released.certified.worlds.refines_over_every_state
  apart.certified.worlds.refines_over_every_state
  packed.certified.worlds.refines_over_every_state
  nested.certified.worlds.refines_over_every_state
  cached.certified.worlds.refines_over_every_state
  beside.certified.worlds.refines_over_every_state

/-! ## A state of the program after an initializer -/

/-- The closed terms of `packed`. -/
noncomputable abbrev terms : ClosedTerms := packed.certified.worlds.closed_terms

/-- The items of the C file of `packed`. -/
noncomputable abbrev items : List EmitC.Surface.ExternalItem :=
  packed.certified.input.programCertificate.surfaceUnit.items

/-- The run of the initializer of the closed term of `packed` from the static objects of the C file, as
the evaluator does it, with the values of all closed terms and the last state. -/
noncomputable abbrev replay : Option ((Name → SourceValue) × CellReplay.Cached) :=
  CellReplay.run 32 (terms.statics.map Prod.fst) (terms.plan.value items terms.statics)
    (CellReplay.Cached.ofState terms.plan.state)
    (terms.units.map (CellUnit.switched fun _ => (.none, false)))

/-- **The premises of the claim of `packed` can be met**: there are a value of its closed term with the
type of this term and a state that the program reaches after its initializer with this value. -/
theorem packed_reached :
    ∃ value state,
      (∀ entry ∈ packed.certified.cells, GeneratedValueType (value entry.1) entry.2.1) ∧
        terms.Reached items value state := by
  obtain ⟨⟨value, final⟩, ran⟩ :=
    Option.isSome_iff_exists.mp (show replay.isSome = true by decide +kernel)
  have heap : ∀ entry ∈ packed.certified.cells,
      (∃ address, value entry.1 = .heap address) ∧
        EmitC.Direct.ofImpureType entry.2.1 = .ok .leanObjectPointer := by
    have found : (replay.any fun result => packed.certified.cells.all fun entry =>
        result.1 entry.1 matches .heap _) = true := by decide +kernel
    rw [ran] at found
    intro entry member
    refine ⟨?_, ?_⟩
    · have here : (value entry.1 matches .heap _) = true := List.all_eq_true.mp found entry member
      revert here
      cases value entry.1 with
      | heap address => exact fun _ => ⟨address, rfl⟩
      | _ => exact fun found => absurd found Bool.false_ne_true
    · cases List.mem_singleton.mp member
      kernel_rfl
  have typed : ∀ entry ∈ packed.certified.cells, GeneratedValueType (value entry.1) entry.2.1 := by
    intro entry member
    obtain ⟨⟨address, same⟩, emission⟩ := heap entry member
    exact same ▸ .heap address _ emission
  have source := packed.certified.worlds.closed_terms_source value typed
  obtain ⟨state, reached⟩ :=
    ClosedTerms.Reached.of_replay source.sound source.reads source.checked (fun _ => (.none, false))
      (fun _ _ _ => Source.Model.ForeignAnswers.not_stores id) ran
  exact ⟨value, state, typed, reached⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms packed_reached

end CertiLeanTest.Certify.ClosedTerms
