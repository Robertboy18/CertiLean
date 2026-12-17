/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# A reset block with no field read before it in a covered body with join points

Lean 4.35 compiles `both` to a wrapper that calls `both._redArg s e`, whose body cases on `s`. In
the arm `inl` it declares the reset block of `s` (`jp resetjp t c := …; let c := isShared s; …`)
with no read of a field of `s` before it; the reuse switch stores `e` into the cell of `s` for the
constructor `Out.ok`. In the arm `inr` it releases `e`, reads the field `b` of `s` and then declares
the reset block of `s`. The covered route for a wrapper of a joins member takes `both`
(`both.certified.refines` is `CoveredJoinsEntryRefines`, at budget 1): its joins check takes the
first block when `s` is an owned local of known layouts whose released fields are those of every
selected constructor (`fieldsSized`): the field positions of the reset object then hold whenever
it reads a heap cell, which the source `isShared` test asks. Before, the route checked a reset
block only after a field read of the reset local.

`leftK` has the same `inl` arm, but its wrapper passes the borrowed parameter `d` on to the member,
and the covered wrapper call takes only owned parameters as arguments: certify still rejects it.

The verdicts are examples; the soundness theorem of the covered joins route holds for every
program.
-/

open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.ResetUnread

/-- A result with an error case. -/
inductive Out (α : Type) where
  | ok (a : α)
  | error (n : Nat)

/-- The right value `b` again on the right, the result `e` on the left. -/
def both {α β : Type} (s : α ⊕ β) (e : Option β) : Out (Option β) :=
  match s with
  | .inr b => .ok (some b)
  | .inl _ => .ok e

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean both

/-- `refines` of `both` is the claim of the covered route for a wrapper of a joins member, at
budget 1. -/
example : CoveredJoinsEntryRefines
    (both.certified.input.headerProgram both.certified.inline_closure)
    (both.certified.input.headerRuntime both.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [both.certified.callee.CertiLeanTest.Heap.ResetUnread.both._redArg.input,
          both.certified.input])))
    (List.map Closing.Input.declaration
      [both.certified.callee.CertiLeanTest.Heap.ResetUnread.both._redArg.input,
        both.certified.input])
    both.certified.input.declaration both.certified.input.function 1
    both.certified.layoutsTop :=
  both.certified.refines

/-- The default `d` on the right, the result `e` on the left: `d` is a borrowed parameter. -/
def leftK {α β : Type} (s : α ⊕ β) (d : Out (Option β)) (e : Option β) : Out (Option β) :=
  match s with
  | .inr _ => d
  | .inl _ => .ok e

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.ResetUnread.leftK (witness hole, without node checks): let _x.17 := CertiLeanTest.Heap.ResetUnread.leftK._redArg s.14 d.15 e.16; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean leftK

end CertiLeanTest.Heap.ResetUnread
