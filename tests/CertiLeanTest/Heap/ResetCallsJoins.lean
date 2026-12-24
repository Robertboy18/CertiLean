/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify

/-!
# Reset blocks with a call before the reuse join point

Lean 4.35 compiles `consOne` to an object `cases` on the owned list `xs` whose `cons` arm reads
the tail `t` of `xs` and then declares a reset block whose body makes the call `wrapOne a` before
its reuse join point: `jp resetjp _x isShared := (let y := wrapOne a; jp reusejp r := return r;
cases isShared | false => (store y into _x); goto reusejp _x | true => let c := ctor y t;
goto reusejp c)`. The call is a call `let` of `resetHeldSteps`, on the owned `a`, so the block is
the constructor `CoveredJoinsReadyWith.resetReuseHeld`. certify takes `consOne` by the covered
route with reset blocks and the call check of its module (`BodyModule.coveredCallAt`):
`f.certified.refines` is `CoveredJoinsEntryRefines` in the module of `consOne` and `wrapOne`, from
`Closing.Input.coveredJoinsMembersRefinesAt` at `boxes = false`, which holds for every program;
`consOne` is one example of it.

`wrapHead` makes the call `wrapOne x` and then the boxed scalar `[]` in its reset block, before
its reuse join point: `resetHeldSteps` takes call `let`s, boxed scalar `let`s and releases in any
order, so certify takes `wrapHead` by the same route. `wrapTwice` uses the result of the call
twice, so its reset block increments it (`inc`) after the call and the boxed scalar `[]`, before
its reuse join point: `resetHeldSteps` also takes the `inc` of an owned local, which adds its
copies to the owned locals, so certify takes `wrapTwice` by the same route.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.ResetCallsJoins

/-- `some x`, behind a call boundary. -/
@[noinline] def wrapOne (x : Nat) : Option Nat := some x

/-- `[]`, or the tail of `xs` behind `wrapOne a`. -/
def consOne (xs : List (Option Nat)) (a : Nat) : List (Option Nat) := match xs with
  | [] => []
  | _ :: t => wrapOne a :: t

/-- `[]`, or `[wrapOne x]` for the head `x` of `xs`. -/
def wrapHead (xs : List Nat) : List (Option Nat) := match xs with
  | [] => []
  | x :: _ => [wrapOne x]

/-- `[]`, or `[wrapOne x, wrapOne x]` for the head `x` of `xs`. -/
def wrapTwice (xs : List Nat) : List (Option Nat) := match xs with
  | [] => []
  | x :: _ => [wrapOne x, wrapOne x]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean consOne

/-- `refines` of `consOne` is the claim of the covered route with reset blocks in the module of
`consOne` and `wrapOne`, at budget 1 and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (consOne.certified.input.headerProgram consOne.certified.inline_closure)
    (consOne.certified.input.headerRuntime consOne.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [consOne.certified.input,
          consOne.certified.callee.CertiLeanTest.Heap.ResetCallsJoins.wrapOne.input])))
    (List.map Closing.Input.declaration
      [consOne.certified.input,
        consOne.certified.callee.CertiLeanTest.Heap.ResetCallsJoins.wrapOne.input])
    consOne.certified.input.declaration consOne.certified.input.function 1 consOne.certified.layouts :=
  consOne.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wrapHead

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wrapTwice

/-- `refines` of `wrapTwice` is the claim of the covered route with reset blocks in the module of
`wrapTwice` and `wrapOne`, at budget 2 and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (wrapTwice.certified.input.headerProgram wrapTwice.certified.inline_closure)
    (wrapTwice.certified.input.headerRuntime wrapTwice.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [wrapTwice.certified.input,
          wrapTwice.certified.callee.CertiLeanTest.Heap.ResetCallsJoins.wrapOne.input])))
    (List.map Closing.Input.declaration
      [wrapTwice.certified.input,
        wrapTwice.certified.callee.CertiLeanTest.Heap.ResetCallsJoins.wrapOne.input])
    wrapTwice.certified.input.declaration wrapTwice.certified.input.function 2
    wrapTwice.certified.layouts :=
  wrapTwice.certified.refines

end CertiLeanTest.Heap.ResetCallsJoins
