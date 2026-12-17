/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify

/-!
# Reset blocks with a field projection before the reuse join point

Lean 4.35 compiles `firstFst` to an object `cases` on the owned list `xs` whose `cons` arm reads
the head `p` of `xs` and then declares a reset block whose body projects the first field of `p`,
increments it and releases `p` before the boxed scalar `[]` and its reuse join point:
`jp resetjp _x isShared := (let a := oproj[0] p; inc a; dec p; let n := []; jp reusejp r :=
return r; cases isShared | false => (store n and a into _x); goto reusejp _x | true =>
let c := ctor a n; goto reusejp c)`. `resetHeldSteps` takes the projection with its `inc`
(`ResetHeldReady.projectionInc`: the field of an owned local, fresh, with its copies in front of
the owned locals), the release and the boxed scalar `let`, so the block is the constructor
`CoveredJoinsReadyWith.resetReuseHeld`. certify takes `firstFst` by the covered route with reset
blocks: `f.certified.refines` is `CoveredJoinsEntryRefines` in the module of `firstFst`, from
`Closing.Input.coveredJoinsMembersRefinesAt` at `boxes = false`, which holds for every program;
`firstFst` is one example of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.ResetHeldProjection

/-- `[]`, or `[p.1]` for the head `p` of `xs`. -/
def firstFst (xs : List (List Nat × Nat)) : List (List Nat) := match xs with
  | [] => []
  | p :: _ => [p.1]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstFst

/-- `refines` of `firstFst` is the claim of the covered route with reset blocks in the module of
`firstFst`, at budget 2 and the layouts of `List` at `xs`. -/
example : CoveredJoinsEntryRefines
    (firstFst.certified.input.headerProgram firstFst.certified.inline_closure)
    (firstFst.certified.input.headerRuntime firstFst.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [firstFst.certified.input.declaration]))
    [firstFst.certified.input.declaration] firstFst.certified.input.declaration
    firstFst.certified.input.function 2 firstFst.certified.layouts :=
  firstFst.certified.refines

end CertiLeanTest.Heap.ResetHeldProjection
