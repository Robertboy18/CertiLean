/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Async.Basic

/-!
# The covered route with reset blocks at a void parameter

An action of `EIO` takes the world token, a parameter of the void type `lcVoid`, which the emitter
leaves out of the parameters of its C function. `actionOf` below, `EIO.ofExcept` declared in this
module, has a body with a reset block of its parameter `e` and a join point, as `EIO.ofExcept`
(Init.System.IO) and `Std.Async.BaseAsync.ofExcept` (Std.Async.Basic) have.

certify takes the three by the covered route with reset blocks (`CoveredJoinsRoute`) at the
arguments of the parameters that are not void: `f.certified.refines` is
`CoveredJoinsPresentEntryRefines` at budget 1, from `Closing.Input.coveredJoinsPresentEntryRefines`,
whose theorem has no premise that the parameters are not void. That theorem holds for every program;
the three declarations are examples of it.

`actionWrap` below calls `wrapOne`, a member of its module kept out of line: certify takes it by the
covered route with reset blocks at the members of its module, and `actionWrap.certified.refines` is
`CoveredJoinsPresentEntryRefines` at budget 1, from
`Closing.Input.coveredJoinsMembersPresentRefinesAt` at `boxes = false`, which has no premise that
the parameters are not void either; `actionWrap` is one example of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CoveredJoinsVoid

/-- `EIO.ofExcept` at natural numbers, declared in this module. -/
def actionOf (e : Except Nat Nat) : EIO Nat Nat :=
  match e with
  | Except.ok a => pure a
  | Except.error e => throw e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean actionOf

/-- `refines` of `actionOf` is the claim of the covered route with reset blocks in the module of
`actionOf` alone, at the arguments of the parameters that are not void, at budget 1. -/
example : CoveredJoinsPresentEntryRefines
    (actionOf.certified.input.headerProgram actionOf.certified.inline_closure)
    (actionOf.certified.input.headerRuntime actionOf.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [actionOf.certified.input.declaration]))
    [actionOf.certified.input.declaration] actionOf.certified.input.declaration
    actionOf.certified.input.function 1 actionOf.certified.layouts :=
  actionOf.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean EIO.ofExcept

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Async.BaseAsync.ofExcept

/-- A function that `actionWrap` calls, kept out of line. -/
@[noinline] def wrapOne (x : Nat) : Option Nat := some x

/-- An action of `EIO` with a void parameter that calls `wrapOne`, a member of its module. -/
def actionWrap (e : Except Nat Nat) : EIO Nat (Option Nat) :=
  match e with
  | Except.ok a => pure (wrapOne a)
  | Except.error e => throw e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean actionWrap

/-- `refines` of `actionWrap` is the claim of the covered route with reset blocks in the module of
`actionWrap` and `wrapOne`, at the arguments of the parameters that are not void, at budget 1, from
`Closing.Input.coveredJoinsMembersPresentRefinesAt`. -/
example : CoveredJoinsPresentEntryRefines
    (actionWrap.certified.input.headerProgram actionWrap.certified.inline_closure)
    (actionWrap.certified.input.headerRuntime actionWrap.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [actionWrap.certified.input,
          actionWrap.certified.callee.CertiLeanTest.Heap.CoveredJoinsVoid.wrapOne.input])))
    (List.map Closing.Input.declaration
      [actionWrap.certified.input,
        actionWrap.certified.callee.CertiLeanTest.Heap.CoveredJoinsVoid.wrapOne.input])
    actionWrap.certified.input.declaration actionWrap.certified.input.function 1
    actionWrap.certified.layouts :=
  actionWrap.certified.refines

end CertiLeanTest.Heap.CoveredJoinsVoid
