/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision
import Std.Data.DTreeMap.Internal.Cell

/-!
# Nested reset blocks under the claims of the join route

A body with an object `cases` on a parameter has claims of the join route
(`JoinShaped.candidate?`): the constructors of the parameter's inductive type. When the arm of a
constructor resets the parameter and, inside that reset block, a local read from a field of it
(a nested reset), the covered check needs the field layouts of that field too
(`CoveredJoinsRoute.resetFields?`). certify now asks the budget search at the claims of the join
route with those field layouts, after it finds no budget without them, both for a body of its own
(`Verdict.routeFlagsWithRoots`) and for the member of a wrapper `let y := m xs; return y`
(`CoveredJoinsWrapperRoute.candidate?`). The claims are `CoveredJoinsEntryRefines` at the layouts
and the field layouts of the parameter, from the general theorems of the covered route
(`Closing.Input.coveredJoinsEntryRefines` and `Closing.Input.coveredJoinsWrapperPresentRefines`),
which hold for every program; the functions here are one example of each:
* `swapSome`, the swap of an optional pair: a reset block of `c` and inside it one of the pair
  `p`, read from the field of `c`;
* `getEntry?`, a copy of `Std.DTreeMap.Internal.Cell.getEntry?`, a wrapper of its member
  `getEntry?._redArg` with the same two blocks.
The covered check has no case for a call of the member itself, so these routes do not take a member
that calls itself, as `List.append` (`append` below). The counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, certifies it with the claim
`HeaderRouteModuleCallRefines`; `certilean_before_passes` pins the decision before these passes.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open Std.DTreeMap.Internal

namespace CertiLeanTest.Heap.NestedResetClaims

/-- The swapped pair of an optional pair. -/
def swapSome (c : Option (Nat × List Nat)) : Option (List Nat × Nat) :=
  match c with
  | none => none
  | some p => some (p.2, p.1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swapSome

/--
info: swapSome.certified.refines : CoveredJoinsEntryRefines
  (swapSome.certified.input.headerProgram swapSome.certified.inline_closure)
  (swapSome.certified.input.headerRuntime swapSome.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [swapSome.certified.input.declaration]))
  [swapSome.certified.input.declaration] swapSome.certified.input.declaration swapSome.certified.input.function 3
  swapSome.certified.layouts swapSome.certified.fieldLayouts
-/
#guard_msgs in
#check @swapSome.certified.refines

/-- The entry of a cell, as `Std.DTreeMap.Internal.Cell.getEntry?`. -/
def getEntry? {α : Type} {β : α → Type} [Ord α] {k : α} (c : Cell α β (compare k)) :
    Option ((a : α) × β a) :=
  match c.inner with
  | none => none
  | some p => some ⟨p.1, p.2⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getEntry?

/--
info: getEntry?.certified.refines : CoveredJoinsEntryRefines
  (getEntry?.certified.input.headerProgram getEntry?.certified.inline_closure)
  (getEntry?.certified.input.headerRuntime getEntry?.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
  (Source.Model.prims.withPartialApply
    (GlobalInfo.ofDecls
      (List.map Closing.Input.declaration
        [getEntry?.certified.callee.CertiLeanTest.Heap.NestedResetClaims.getEntry?._redArg.input,
          getEntry?.certified.input])))
  (List.map Closing.Input.declaration
    [getEntry?.certified.callee.CertiLeanTest.Heap.NestedResetClaims.getEntry?._redArg.input,
      getEntry?.certified.input])
  getEntry?.certified.input.declaration getEntry?.certified.input.function 3 getEntry?.certified.layoutsTop
  getEntry?.certified.fieldLayoutsTop
-/
#guard_msgs in
#check @getEntry?.certified.refines

/-- The concatenation of two lists, as `List.append`. -/
def append {α : Type} : List α → List α → List α
  | [], bs => bs
  | a :: as, bs => a :: append as bs

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.NestedResetClaims.append (witness hole, without node checks): let _x.16 := CertiLeanTest.Heap.NestedResetClaims.append._redArg x.14 x.15; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes append

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean append

/-- `refines` of `append` is the claim of the counted route: its member resets the list and calls
itself. -/
example := (append.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLeanTest.Heap.NestedResetClaims
