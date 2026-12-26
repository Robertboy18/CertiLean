/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# Panics on the counted route

A module of the counted route may call `panicCore` (`Source.Model.PanicOp`) beside its reference-count
steps. One function for each kind of message, since the call gives up its reference to it:

* `firstOr` panics with a string literal, a static object that is never counted;
* `firstOrBoth` returns the message beside the default value, so it takes a reference to the message
  before the call, which gives it back;
* `firstOrFail` gives its own message, whose last reference may go in the call.

The claims have the switch `drops`, since the call may free the message, and `arrays`, for the
strings of the heap. `panic` of the Lean library is the function that the macro `panic!` calls.
-/

namespace CertiLeanTest.Certify.CountedPanics

open Lean
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (RouteStrings functionAt mem_of_functionAt)

/-- The first element of a list, or a panic with a string literal. -/
def firstOr [Inhabited α] : List α → α
  | [] => panicCore "no element"
  | x :: _ => x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOr

example := (firstOr.certified.refines : ∀ gives, ∀ value, _ → HeaderRouteTablesModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ value _ _ _ _ (.tables gives))

/-- The first element of a list with the message, which a panic also takes. -/
def firstOrBoth [Inhabited α] (message : String) : List α → α × String
  | [] => (panicCore message, message)
  | x :: _ => (x, message)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOrBoth

example := (firstOrBoth.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ (.tables gives))

/-- The first element of a list, or a panic with the message, which the function owns. -/
def firstOrFail [Inhabited α] (message : String) : List α → α
  | [] => panicCore message
  | x :: _ => x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOrFail

example := (firstOrFail.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ (.tables gives))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean panic

/-- The claims of `firstOrFail` ask for the strings: its program defines `lean_panic_fn_borrowed`. -/
example : RouteStrings firstOrFail.certified.program :=
  have found : (functionAt firstOrFail.certified.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_panic_fn_borrowed")).isSome = true := by
    decide +kernel
  .inr ⟨.fixed .panics, CertiLean.Source.Model.PanicOp.core, rfl, _, _, rfl, mem_of_functionAt (Option.some_get found).symm⟩

/-! ## Reports -/

/-- The report states the condition of the call: the message is the object of a string. -/
def domains (claim name : Name) : MetaM (Array String) :=
  CertiLeanCertify.claimDomains claim #[name]

/--
info: #["panicCore: (∃ after result,\n  arguments = [type, result, message] ∧\n    CertiLean.Runtime.Increment result 1 true false state middle ∧\n      CertiLean.Runtime.SynchronousRelease [message] middle [] after) ∧ CertiLean.Source.Model.StringAt state text message (PanicOp.Step)"]
-/
#guard_msgs in
#eval domains ``firstOrFail.certified.refines ``panicCore

end CertiLeanTest.Certify.CountedPanics
