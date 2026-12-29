/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Closure.AppliedPass
import CertiLeanTest.Closure.BodyReadyTo

/-!
# Closures that a module builds of its own functions

The pass `Counted.certifyApplied` certifies the functions that a module partially applies as members
of the module (`Counted.certifyBuilt`), so the claim has no premise on their runs. `certilean` tries the
counted route first, which takes these functions too (tests/CertiLeanTest/Certify/CountedClosures.lean),
so `certilean_applied` runs the pass alone:

* `builtThenApply` calls a member, builds a closure of `pairWith` and has a member apply it;
* `builtNested` builds a closure of `applyTo` that captures a closure of `pairWith`: the function of
  the outer closure applies the inner one, at nesting depth two;
* `builtThenApply_refines` and `builtNested_refines`: their claims at the calls `noCall`, for no
  closure comes from the arguments, and at the code map of the generated program. Every premise is
  discharged; the claims hold at every nesting depth.

The direct companions use two independent bounds. Their calls of module closures are
also derived from the bodies. The fallback of the code map must be a pointer.
-/

namespace CertiLeanTest.Closure.BuiltClosures

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.EmitC

/-- A function of two arguments that the callers partially apply. -/
@[noinline] def pairWith (a b : Nat) : Nat × Nat := (a, b)

/-- A member that applies its closure parameter. -/
@[noinline] def applyTo (f : Nat → Nat × Nat) (b : Nat) : Nat × Nat := f b

/-- A call of a member, then a closure of `pairWith` that `applyTo` applies. -/
def builtThenApply (a b : Nat) : (Nat × Nat) × (Nat × Nat) :=
  (pairWith b b, applyTo (pairWith a) b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_applied builtThenApply

/-- A closure of `applyTo` that captures a closure of `pairWith`. -/
def builtNested (a b : Nat) : (Nat × Nat) × (Nat × Nat) :=
  (pairWith b b, applyTo (applyTo (pairWith a)) b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_applied builtNested

/-- No call: the module applies no closure of its arguments. -/
def noCall (_ : Name) (_ : List CertiLean.Runtime.Value) (_ _ : CertiLean.Runtime.State)
    (_ : CertiLean.Runtime.Value) : Prop := False

/-- `discharged% f`: the claim of `f` at the calls `noCall` and the code map of its generated program, with
every premise discharged, for each address `fallback` and nesting depth `depth`. -/
local macro "discharged% " f:ident : term => do
  let name (suffix : Name) := mkIdent (f.getId ++ suffix)
  let input := name `certified.input
  let symbols ← `((clightModel ($input).program (dispatcher ($input).program)).findSymbol)
  `(fun (fallback : Value) (depth : Nat) =>
    $(name `certified.refines) noCall
      (BodyReadyTo.sourceCode (($input).resolved.context ($input).runtime) $symbols fallback)
      (fun _ _ _ _ _ ⟨_, called⟩ => called.elim) (fun _ _ _ _ _ called => called.elim)
      (fun called => called.elim)
      (fun source block found => BodyReadyTo.sourceCode_pointers (findSymbol := $symbols)
        (fallback := fallback) source block found) depth)

/-- **The claim of `builtThenApply` at every nesting depth, every premise discharged.** -/
theorem builtThenApply_refines : type_of% (discharged% builtThenApply) := discharged% builtThenApply

/-- **The claim of `builtNested` at every nesting depth, every premise discharged.** -/
theorem builtNested_refines : type_of% (discharged% builtNested) := discharged% builtNested

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms builtThenApply_refines builtNested_refines

private theorem pointers (context : Direct.Context) (symbols : Clight.Ident → Option Block)
    (fallback : Block) (f : Name) :
    ∃ b o,
      BodyReadyTo.sourceCode context symbols (.pointer fallback Offset.zero) f = .pointer b o := by
  unfold BodyReadyTo.sourceCode
  split <;> exact ⟨_, _, rfl⟩

/-- Discharge the direct claim with all built callees certified, for
every return bound, nesting depth and fallback code block. -/
local macro "directDischarged% " f:ident : term => do
  let name (suffix : Name) := mkIdent (f.getId ++ suffix)
  let input := name `certified.input
  let context ← `(($input).resolved.context ($input).runtime)
  let symbols ← `((clightModel ($input).program (dispatcher ($input).program)).findSymbol)
  `(fun (fallback : Block) (bound depth : Nat) =>
    $(name `certified.refines_direct_built) noCall bound
      (BodyReadyTo.sourceCode $context $symbols (.pointer fallback Offset.zero))
      (fun _ _ _ _ _ ⟨_, called⟩ => called.elim) (fun _ _ _ _ _ called => called.elim)
      (fun called => called.elim) (pointers $context $symbols fallback)
      (fun source block found => BodyReadyTo.sourceCode_pointers (findSymbol := $symbols)
        (fallback := .pointer fallback Offset.zero) source block found) depth)

theorem builtThenApply_direct : type_of% (directDischarged% builtThenApply) :=
  directDischarged% builtThenApply

theorem builtNested_direct : type_of% (directDischarged% builtNested) :=
  directDischarged% builtNested

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms builtThenApply_direct builtNested_direct
  builtThenApply.certified.refines_direct builtNested.certified.refines_direct

end CertiLeanTest.Closure.BuiltClosures
