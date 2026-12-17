/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# The typed claim of the wrapper route

A function with a type parameter compiles to a wrapper `f` that calls its reduced-arity copy
`f._redArg` (the body without the type arguments). Certify proves the copy on the shaped route
under `f.certified.callee.<copy>` and `f.certified.refines` over it on the wrapper route
(`ShapedModuleCallRefines`, with the premise `ParametersShaped entry`). It also states the typed
claim `f.certified.typed` (`TypedModuleCallRefines`, `ShapedModuleCallRefines.typed`): the parameter
of `f` passed at the discriminant of the copy's object `cases` has the layouts of all the
constructors of its inductive type, so the claim takes parameters of the declared types with no
shape premise; its premise `ParametersRepresent entry` (each argument is a value of one of those
layouts) stays in the report, since no theorem ties the layouts to the values of the type. This
file pins:
* `isEmptyAt` (on `List α`) and `sideAt` (on `Sum α β`): `f.certified.typed` exists and its
  premises are `#[ParametersRepresent entry]`, while `f.certified.refines` keeps
  `ParametersShaped entry`;
* the copy of each keeps its shaped claim only: no typed claim is stated under
  `f.certified.callee`;
* `headAt` (on `List α`, returning the head in a new `Option` cell): the copy increments the
  head, so both claims are counted; `f.certified.typed` is `CountedTypedModuleCallRefines`
  (`CountedShapedModuleCallRefines.typed`), whose premises are
  `#[ParametersRepresent entry, CountsReady entry]`, while
  `f.certified.refines` keeps `ParametersShaped entry` beside it;
* `lastAt?` (on `List α`, whose copy calls the copy of `lastAt`): the counted typed claim over the
  type table of its parameter, whose premises are `#[ParametersOfTypes entry, CountsReady entry]`;
* `joinAt` (an unused parameter dropped, then an object `cases` on an `Option` whose arms jump to
  a join point): the copy takes the join route, and `f.certified.typed` has the premises
  `#[ParametersRepresent entry]`.
-/

open Lean CertiLeanCertify

namespace CertiLean.Tactic.WrapperTypedTests

/-- The premises and the scope of a claim (`claimPremises`, `claimScope`). -/
def claimText (refines : Name) : CoreM String := do
  let env ← getEnv
  let premises := match claimPremises env refines with
    | some premises => toString premises
    | none => "unclassified"
  return s!"{premises} | {claimScope env refines}"

/-- Whether the list is empty, at every element type. -/
def isEmptyAt {α : Type} (xs : List α) : Bool :=
  match xs with
  | [] => true
  | _ :: _ => false

/-- The side of a sum, at every pair of types. -/
def sideAt {α β : Type} (s : Sum α β) : Nat :=
  match s with
  | .inl _ => 0
  | .inr _ => 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean isEmptyAt
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean sideAt

example := (isEmptyAt.certified.typed :
  CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines _ _ _ _ _ _ _ _ _)
example := (sideAt.certified.typed :
  CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime" -/
#guard_msgs in
#eval claimText ``isEmptyAt.certified.refines
/-- info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime" -/
#guard_msgs in
#eval claimText ``isEmptyAt.certified.typed
/-- info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime" -/
#guard_msgs in
#eval claimText ``sideAt.certified.refines
/-- info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime" -/
#guard_msgs in
#eval claimText ``sideAt.certified.typed

/-- The head of a list, at every element type. -/
def headAt {α : Type} (xs : List α) : Option α :=
  match xs with
  | [] => none
  | x :: _ => some x

/-- The last element of a nonempty list given by its head and tail. -/
def lastAt {α : Type} : α → List α → α
  | a, [] => a
  | _, b :: bs => lastAt b bs

/-- The last element of a list, at every element type. -/
def lastAt? {α : Type} : List α → Option α
  | [] => none
  | a :: as => some (lastAt a as)

/-- `200` or `1` by the side of the option, minus `3`; `flag` is unused. -/
def joinAt (flag : UInt8) (x : Option UInt32) : UInt64 :=
  (match x with | some _ => 200 | none => 1) - 3

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean headAt
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean lastAt?
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean joinAt

example := (headAt.certified.typed :
  CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/--
info: "#[ParametersShaped entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry"
-/
#guard_msgs in
#eval claimText ``headAt.certified.refines
/--
info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry"
-/
#guard_msgs in
#eval claimText ``headAt.certified.typed
/--
info: "#[ParametersOfTypes entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime, from every memory reached from the initial memory by emitted closure placements and constructor objects (ClosureEntryReached; the initial memory of every closing input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry"
-/
#guard_msgs in
#eval claimText ``lastAt?.certified.typed
/-- info: "#[ParametersRepresent entry] | runtime CertiLean.EndToEnd.Closing.Input.headerRuntime" -/
#guard_msgs in
#eval claimText ``joinAt.certified.typed

/-- The names under `f.certified.callee` that end in `typed`. -/
def calleeTyped (f : Name) : CoreM (List Name) := do
  let callee := f ++ `certified ++ `callee
  return ((← getEnv).constants.map₂.toList.map (·.1)).filter fun name =>
    callee.isPrefixOf name && match name with
      | .str _ "typed" => true
      | _ => false

/-- info: [] -/
#guard_msgs in
#eval calleeTyped ``isEmptyAt
/-- info: [] -/
#guard_msgs in
#eval calleeTyped ``sideAt
/-- info: [] -/
#guard_msgs in
#eval calleeTyped ``headAt
/-- info: [] -/
#guard_msgs in
#eval calleeTyped ``lastAt?

end CertiLean.Tactic.WrapperTypedTests
