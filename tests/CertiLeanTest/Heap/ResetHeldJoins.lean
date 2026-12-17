/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify

/-!
# Reset blocks with a release before the reuse join point

Lean 4.35 compiles `sizeOne` to an object `cases` on the owned list `xs` whose `cons` arm reads
the head `x` of `xs` and then declares a reset block whose body calls `sizeBox x` with `x`
borrowed, releases `x` and builds the boxed scalar `[]` before its reuse join point:
`jp resetjp _x isShared := (let y := sizeBox x; dec x; let n := []; jp reusejp r := return r;
cases isShared | false => (store y and n into _x); goto reusejp _x | true => let c := ctor y n;
goto reusejp c)`. `resetHeldSteps` takes the call `let`, the release and the boxed scalar `let`,
so the block is the constructor `CoveredJoinsReadyWith.resetReuseHeld`. certify takes `sizeOne` by
the covered route with reset blocks and the call check of its module (`BodyModule.coveredCallAt`):
`f.certified.refines` is `CoveredJoinsEntryRefines` in the module of `sizeOne` and `sizeBox`, from
`Closing.Input.coveredJoinsMembersRefinesAt` at `boxes = false`, which holds for every program;
`sizeOne` is one example of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.ResetHeldJoins

/-- `some xs`, behind a call boundary, with the list `xs` borrowed. -/
@[noinline] def sizeBox (xs : @& List Nat) : Option (List Nat) := some xs

/-- `[]`, or `[sizeBox x]` for the head `x` of `xs`. -/
def sizeOne (xs : List (List Nat)) : List (Option (List Nat)) := match xs with
  | [] => []
  | x :: _ => [sizeBox x]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeOne

/-- `refines` of `sizeOne` is the claim of the covered route with reset blocks in the module of
`sizeOne` and `sizeBox`, at budget 2 and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (sizeOne.certified.input.headerProgram sizeOne.certified.inline_closure)
    (sizeOne.certified.input.headerRuntime sizeOne.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [sizeOne.certified.input,
          sizeOne.certified.callee.CertiLeanTest.Heap.ResetHeldJoins.sizeBox.input])))
    (List.map Closing.Input.declaration
      [sizeOne.certified.input,
        sizeOne.certified.callee.CertiLeanTest.Heap.ResetHeldJoins.sizeBox.input])
    sizeOne.certified.input.declaration sizeOne.certified.input.function 2 sizeOne.certified.layouts :=
  sizeOne.certified.refines

end CertiLeanTest.Heap.ResetHeldJoins
