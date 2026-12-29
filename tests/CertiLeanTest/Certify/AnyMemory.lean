/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# Claims at any memory from the counted route alone

The claim `f.certified.refines` of the counted route asks that the counts, the big numbers and the tags of all
objects in the memory are in order. Many small bodies have claims without these premises (`CountedRoute.addAnyMemory`).
`certilean_counted f` checks `f` by the counted route only, so the older routes play no part here. It prints these
claims with their premises, and the claim that the report reads.

The validator takes a body without counts and object tags, and `refines_any_memory` then has no premise:

* `bothOf` is a `cases` on a `Bool`.
* `wrap` allocates an object.
* `wrapSum` calls it, and an addition of `lean.h`.

`belowTen` calls the comparison of numbers of `lean.h`, which leaves big numbers to a function of the runtime. The
claim `computes` has no premise, but it is for small numbers only, so the report reads the claim at the heaps that a
caller builds, which hold numbers of every size.

The shape checker takes a body that reads the tag of an object:

* `isNil` reads the tag of its argument. Its claim `refines_selected` has no premise.
* `isNilOf` takes a type, which the compiler erases: its C function calls the one without the type.
* `allTrue` calls itself.
* `isIdent` has a default arm, which also takes words that are the tag of no constructor. `refines_tag` leaves them out.
* `firstOr` returns a field of its argument with a new count, so its claim keeps the premise on the counts.

`keepIf` releases the list on one path. It has none of these claims, and no message says that one is missing.
-/

namespace CertiLeanTest.Certify.AnyMemory

open Lean Elab Command
open CertiLean CertiLean.EndToEnd CertiLean.Tactic CertiLean.Tactic.Certify CertiLeanCertify

-- The `certify` program sets this option. It adds the claims at the heaps that a caller builds.
set_option certified.callerHeaps true

/-- Checks the declaration `f` of the current module by the counted route alone and keeps its theorems. It prints each
claim at any memory with its premises, the claim that the report reads, and what the route could not add. -/
elab "certilean_counted " id:ident : command => do
  let f ← liftCoreM <| resolveConst id
  let before ← getEnv
  let ns := certileanNamespace before f
  let decided ← liftTermElabM <| ExceptT.run do
    let (_, recording) ← addRecorded (← recordDeclaration f) (ns ++ `record)
    CountedRoute.build f recording
  let certified ← match decided with
    | .error rejection => throwError "{rejection.phase}: {rejection.reason}"
    | .ok certified => pure certified
  let env ← getEnv
  let claim ← liftTermElabM <| reportedClaim f certified.refines (addedTheorems before env)
  let premises (claim : Name) := match (claimReport env claim).1 with
    | some premises => toString premises.toList
    | none => "unclassified"
  let names := [`refines_any_memory, `typed, `refines_selected, `refines_tag, `computes].filter (env.contains <| ns ++ ·)
  let lines := names.map (fun name => s!"{name}: {premises (ns ++ name)}") ++
    [s!"the report reads {claim.reported.replacePrefix ns .anonymous}: {(claim.premises?.getD #[]).toList}"] ++
    (certified.costs.filterMap (·.notAdded?)).toList.map fun (step, reason) => s!"not added: {step}: {reason}"
  logInfo m!"{"\n".intercalate lines}"

/-- Whether a list has no element. -/
def isNil : List Nat → Bool
  | [] => true
  | _ :: _ => false

/--
info: refines_any_memory: [ParametersShaped entry]
typed: [ParametersRepresent entry]
refines_selected: []
the report reads refines_selected: []
-/
#guard_msgs in
certilean_counted isNil

/-- `isNil` for lists of any type. -/
def isNilOf {α : Type} : List α → Bool
  | [] => true
  | _ :: _ => false

/--
info: refines_any_memory: [ParametersShaped entry]
typed: [ParametersRepresent entry]
refines_selected: []
the report reads refines_selected: []
-/
#guard_msgs in
certilean_counted isNilOf

/-- Whether all bits are set. -/
def allTrue : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrue bs

/--
info: refines_any_memory: [ParametersShaped entry]
refines_selected: []
the report reads refines_selected: []
-/
#guard_msgs in
certilean_counted allTrue

/-- Whether a syntax tree is an identifier. -/
def isIdent : Syntax → Bool
  | .ident .. => true
  | _ => false

/--
info: refines_any_memory: [ParametersShaped entry]
typed: [ParametersRepresent entry]
refines_tag: [ObjectTagDiscriminant at entry (a boxed tag below 2^32 or any constructor object)]
the report reads refines_graph: []
-/
#guard_msgs in
certilean_counted isIdent

/-- The first element of a list, or `d`. -/
def firstOr (d : List Nat) : List (List Nat) → List Nat
  | [] => d
  | x :: _ => x

/--
info: refines_any_memory: [ParametersShaped entry, CountsReady entry]
typed: [ParametersRepresent entry, CountsReady entry]
refines_tag: [ObjectTagDiscriminant at entry (a boxed tag below 2^32 or any constructor object), CountsReady entry]
the report reads refines_graph: []
-/
#guard_msgs in
certilean_counted firstOr

/-- Whether both are true. -/
def bothOf (a b : Bool) : Bool := a && b

/--
info: refines_any_memory: []
computes: []
the report reads refines_any_memory: []
-/
#guard_msgs in
certilean_counted bothOf

/-- A new object. -/
@[noinline] def wrap (x : UInt64) : Option UInt64 := some x

/--
info: refines_any_memory: []
the report reads refines_any_memory: []
-/
#guard_msgs in
certilean_counted wrap

/-- A new object with the sum of two numbers. -/
def wrapSum (x y : UInt64) : Option UInt64 := wrap (x + y)

/--
info: refines_any_memory: []
the report reads refines_any_memory: []
-/
#guard_msgs in
certilean_counted wrapSum

/-- Whether a number has one digit. -/
def belowTen (n : Nat) : Bool := n < 10

/--
info: computes: []
the report reads refines_graph: []
-/
#guard_msgs in
certilean_counted belowTen

/-- The list, or nothing. -/
def keepIf (keep : Bool) (xs : List Nat) : Option (List Nat) := if keep then some xs else none

/-- info: the report reads refines_graph: [] -/
#guard_msgs in
certilean_counted keepIf

/-- The claim without a premise gives the one from arguments with shapes. -/
example : type_of% @isNil.certified.refines_any_memory :=
  fun arguments state entryState bodyState result typed _ bound execution =>
    isNil.certified.refines_selected.allArguments (by decide +kernel) arguments state entryState result bodyState
      typed bound execution

end CertiLeanTest.Certify.AnyMemory
