/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Http.Data.URI

/-!
# Bodies whose only reset blocks are of fields of parameters

The covered route checks a body with the constructor layouts of its reset parameters (the claims)
and with the field layouts of the parameters whose fields it resets (the field claims). Lean 4.35
compiles the two copies below to bodies that reset no parameter, only a local read from a field
of a parameter:
* `hostOf` (Lean 4.35's `Std.Http.URI.host?`, `uri.authority.map (·.host)`) reads the field
  `authority` of `uri`, releases `uri`, cases on `authority` and in the arm `some` declares a
  reset block of `authority` whose reuse switch stores the host into the cell. Lean 4.37's
  `Std.Http.URI.host?` also tests for an empty host; this fixture does not cover that call.
* `pairOf` reads the field `toInner` of `outer`, releases `outer`, reads the field `z` of the
  inner value and declares a reset block of the inner value whose reuse switch stores `z` into
  the second field of the cell. It is the body Lean compiles for
  `Lean.Grind.IntModule.OfNatModule.zero` with the instance fields fixed (`Outer` and `Inner`
  stand for the instance and its additive monoid).

Such a body has no claim but field claims, and certify takes it by the covered route at the field
layouts of the parameter (before, the route required a claim and certify rejected both bodies at
the reset block). Lean compiles `zeroOf`, the polymorphic `OfNatModule.zero` copy, to a wrapper of
its `_redArg` auxiliary, whose body has the shape of that of `pairOf`; the wrapper route of the
covered route takes the field claims of the auxiliary, moved to the arguments of the wrapper's
call (before, it took no field claims and certify rejected the wrapper). The verdicts are
examples; the soundness theorems of the covered route and of its wrapper route hold for every
program.
-/

namespace CertiLeanTest.Heap.ResetFieldOnly

/-- The authority's host, including `.empty` when present. -/
def hostOf (uri : Std.Http.URI) : Option Std.Http.URI.Host :=
  uri.authority.map (·.host)

example (uri : Std.Http.URI) : uri.host? =
    (hostOf uri).bind (fun host => if host == .empty then none else some host) := by
  cases authority : uri.authority <;> simp [Std.Http.URI.host?, hostOf, authority]

example (uri : Std.Http.URI) :
    let input := { uri with authority := some { host := .empty } }
    input.host? ≠ hostOf input := by
  change (none : Option Std.Http.URI.Host) ≠ some .empty
  intro equal
  cases equal

/-- A structure with a scalar and a function field. -/
structure Inner where
  z : Nat
  f : Nat → Nat

/-- A structure with a structure field and a scalar field. -/
structure Outer where
  toInner : Inner
  g : Nat

/-- The pair of the field `z` of the field `toInner` of `outer`, twice. -/
def pairOf (outer : Outer) : Nat × Nat := (outer.toInner.z, outer.toInner.z)

/-- A copy of `Lean.Grind.IntModule.OfNatModule.zero`. -/
def zeroOf {α : Type} [Lean.Grind.NatModule α] : Lean.Grind.IntModule.OfNatModule.Q α :=
  Lean.Grind.IntModule.OfNatModule.Q.mk (0, 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean hostOf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean pairOf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean zeroOf

run_meta do
  let states (theorem_ claim : Lean.Name) : Lean.MetaM Bool := do
    return ((← Lean.getConstInfo theorem_).type.find? (·.isConstOf claim)).isSome
  for (refines, fieldLayouts) in [(``hostOf.certified.refines, ``hostOf.certified.fieldLayouts),
      (``pairOf.certified.refines, ``pairOf.certified.fieldLayouts),
      (``zeroOf.certified.refines, ``zeroOf.certified.fieldLayoutsTop)] do
    unless ← states refines
        ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines do
      throwError "{refines} is not stated in CoveredJoinsEntryRefines"
    unless ← states refines fieldLayouts do
      throwError "{refines} is not stated at {fieldLayouts}"

end CertiLeanTest.Heap.ResetFieldOnly
