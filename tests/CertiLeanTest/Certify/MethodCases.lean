/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# A match on the result of a closure field

A match on the result of a closure that is a field of a parameter, as a method of an instance is
read and applied (`Std.Roi.isEmpty`, `Std.Roc.size` and `Std.Roo.size` apply the `succ?` of
their instance), compiles to the projection of the field, its increment, the release of the
parameter, the application and a `cases` block on its result:
`let f := proj[0] s; inc f; dec s; let y := f x; cases y …`. The closure route reads the
projection, the increment and the release as `ClosureCasesReadyWith.projection`, `increment` and
`decrementOwned` in front of `ClosureCasesReadyWith.applyCases`, with the field among the owned
locals that the application consumes, and states the claim `ModuleEntryClosureOwnedRootsRefines`
at `closures := true`: `fieldOpt` is certified, and so are `fieldOptOther`, whose `none` arm
applies a second field of the same parameter, and `nestedOpt`, whose closure is a field of a
field. `saveOrElse` applies a first field before the application whose result it matches on, as
`EStateM.orElse` saves its state: the head reads that application as
`ClosureCasesReadyWith.apply`, its result an owned local of the arms, and `saveOrElse` is
certified. `retryAt` and `retryOps` apply closures in the `error` arm after its projection and
increments and branch on a comparison of their results, as `Std.Internal.Parsec.orElse` compares
two positions: the arm ends in a `cases` block on the unboxed result whose arms release
(`ClosureOwnedBodyReady.scalarIf` in the arm's owned head), with the closures as parameters
(`retryAt`) or fields of a parameter that the arm projects, increments and releases
(`retryOps`); both are certified.
-/

namespace CertiLean.Tactic.MethodCasesTests

/-- Two closures as fields. -/
structure Methods where
  f : Nat → Option Nat
  g : Nat → Nat

/-- A structure with the closures in a field. -/
structure Outer where
  methods : Methods
  n : Nat

/-- A match on the result of the field `f`. -/
def fieldOpt (s : Methods) (x : Nat) : Bool :=
  match s.f x with
  | none => true
  | some _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fieldOpt

-- The claim of `fieldOpt` is `ModuleEntryClosureOwnedRootsRefines` at `closures := true`.
open Lean Meta in
run_meta do
  let info ← getConstInfo ``fieldOpt.certified.refines
  forallTelescope info.type fun _ body => do
    unless body.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines do
      throwError "fieldOpt: unexpected claim {body}"
    unless body.getAppArgs[13]!.isConstOf ``Bool.true do
      throwError "fieldOpt: the claim is not at closures := true: {body}"

/-- The same, with the field `g` applied in the `none` arm. -/
def fieldOptOther (s : Methods) (x : Nat) : Nat :=
  match s.f x with
  | none => s.g x
  | some _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fieldOptOther

/-- A match on the result of a field of a field. -/
def nestedOpt (t : Outer) (x : Nat) : Bool :=
  match t.methods.f x with
  | none => true
  | some _ => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nestedOpt

/-- A saved value and its restore, as fields. -/
structure Saving where
  save : Nat → Nat
  restore : Nat → Nat → Nat

/-- The first field is applied before the application whose result is matched on, and its
result is passed to the second field in an arm. -/
def saveOrElse (inst : Saving) (x₁ : Nat → Except Nat Nat) (x₂ : Unit → Nat → Except Nat Nat)
    (s : Nat) : Except Nat Nat :=
  let d := inst.save s
  match x₁ s with
  | .error a => x₂ () (inst.restore a d)
  | r => r

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean saveOrElse

/-- A result with a position. -/
inductive Parsed where
  | ok (pos : Nat) (v : Nat)
  | error (pos : Nat) (e : String)

/-- On an error, `q` runs from the error's position when `beq` holds of the positions. -/
def retryAt (pos : Nat → Nat) (beq : Nat → Nat → Bool) (p q : Nat → Parsed) (a : Nat) : Parsed :=
  match p a with
  | .ok pos' v => .ok pos' v
  | .error pos' e => if beq (pos a) (pos pos') then q pos' else .error pos' e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean retryAt

/-- The position and the comparison, as fields. -/
structure Positions where
  pos : Nat → Nat
  beq : Nat → Nat → Bool

/-- The same, with the closures fields of a parameter. -/
def retryOps (ops : Positions) (p q : Nat → Parsed) (a : Nat) : Parsed :=
  match p a with
  | .ok pos' v => .ok pos' v
  | .error pos' e => if ops.beq (ops.pos a) (ops.pos pos') then q pos' else .error pos' e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean retryOps

end CertiLean.Tactic.MethodCasesTests
