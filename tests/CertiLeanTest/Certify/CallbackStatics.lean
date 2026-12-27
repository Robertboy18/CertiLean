/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Built.CallbackStatics
import CertiLeanTest.Certify.ClosedTerms

/-!
# A callback read from the initial memory

The module of `stored` partially applies no function. The initial memory nevertheless holds a
closure of `last._boxed` which is callable on every graph built over the static objects.
-/

namespace CertiLeanTest.Certify.CallbackStatics
open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLeanTest.Certify.ClosedTerms (stored)

/-- The value read from the pointer global of `stored`. -/
noncomputable abbrev value : Name → SourceValue :=
  let terms := stored.certified.worlds.closed_terms
  terms.plan.value stored.certified.input.programCertificate.surfaceUnit.items terms.statics

/-- The function merely reads a closed closure, so the list of partial applications is empty. -/
theorem no_partial : modulePaps (stored.certified.route_function value).P = [] := by
  decide +kernel

/-- The closure available at startup is the boxed entry of `last`. -/
theorem has_static :
    stored.certified.worlds.closed_terms.held =
      [`CertiLeanTest.Certify.ClosedTerms.last._boxed] := by
  decide +kernel

/-- The actual initial C memory holds this closure. It may also be passed as a callback on
a caller graph, at any depth. -/
theorem stored_runs (gives : Source.Model.ForeignAnswers) :
    (stored.certified.route_function value).RunsWithStatics stored.certified.input
      stored.certified.worlds.closed_terms gives :=
  RouteFunction.CertifiedIn.staticGraphs (stored.certified.certified_in value nofun)
    (stored.certified.worlds.certifies_held value nofun)
    (stored.certified.worlds.refines_over_every_state value nofun).data gives

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms no_partial has_static stored_runs

end CertiLeanTest.Certify.CallbackStatics
