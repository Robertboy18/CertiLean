/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision
import Std.Data.DTreeMap.Internal.Cell
import Std.Data.DTreeMap.Internal.Zipper

/-!
# `certilean` on a wrapper of a body that begins with object `cases`

`ofOption` is a copy of `Std.DTreeMap.Internal.Cell.ofOption`. Lean 4.35 compiles it to a wrapper
`let _x := ofOption._redArg k v?; return _x` of the member `ofOption._redArg`, which begins with
`cases v?` and releases `v?` in its `some` arm by `lean_dec_ref_known` with the object count of the
cell, and calls `ofEq._redArg`. The covered route for object `cases` took only a module whose first
body is a `cases`, so certify rejected `ofOption` with a hole at the call of `ofOption._redArg`.
The route now also takes a module whose first body is a wrapper of its second member, a body that
begins with object `cases` on a parameter (`CoveredRoute.casesWrapper`), with the claim
`CoveredCasesEntryRefines` of the wrapper from `Closing.Input.coveredCasesWrapperRefines`: one
kernel evaluation of `checkCoveredCases` on the member, of `checkCoveredBody` on the wrapper over
the call table of the member, and of `checkCoveredBody` per other member. The route is general: it
takes every such wrapper whose bodies pass these checks; `ofOption` is one example.

`step` is a copy of `Std.DTreeMap.Internal.Zipper.step`, also a wrapper of a `_redArg` member that
begins with object `cases`, whose member calls `prependMap`, which calls itself: the costs of a
recursive module do not exist (`CoveredRoute.costs?`), so this route does not take it. The counted
route (`Tactic.Certify.CountedRoute`), one of the last passes, has no costs and certifies it with
the claim `HeaderRouteModuleCallRefines`; `certilean_before_passes` pins the decision before these
passes.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open Std.DTreeMap.Internal

namespace CertiLeanTest.Heap.CoveredWrapper

/-- A copy of `Std.DTreeMap.Internal.Cell.ofEq`. -/
def ofEq {α : Type} {β : α → Type} [Ord α] {k : α → Ordering} (k' : α) (v' : β k')
    (hcmp : ∀ [Std.OrientedOrd α], k k' = .eq) : Cell α β k :=
  ⟨some ⟨k', v'⟩, by intro _ p hp; obtain rfl := Option.some_inj.1 hp; simpa using hcmp⟩

/-- A copy of `Std.DTreeMap.Internal.Cell.ofOption`. -/
def ofOption {α : Type} {β : α → Type} [Ord α] (k : α) (v? : Option (β k)) :
    Cell α β (compare k) :=
  match v? with
  | none => .empty
  | some v => ofEq k v Std.compare_self

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofOption

/-- `refines` of `ofOption` is the claim of the covered route for object `cases` of the wrapper in
the module of `ofOption`, `ofOption._redArg` and `ofEq._redArg`, at cost 1, the cost of the call
of `ofOption._redArg` (the increment of the value in its `some` arm). -/
example : CoveredCasesEntryRefines
    (ofOption.certified.input.headerProgram ofOption.certified.inline_closure)
    (ofOption.certified.input.headerRuntime ofOption.certified.inline_closure)
    Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls
      [ofOption.certified.input.declaration,
    ofOption.certified.callee.CertiLeanTest.Heap.CoveredWrapper.ofOption._redArg.input.declaration,
    ofOption.certified.callee.CertiLeanTest.Heap.CoveredWrapper.ofEq._redArg.input.declaration]))
    [ofOption.certified.input.declaration,
    ofOption.certified.callee.CertiLeanTest.Heap.CoveredWrapper.ofOption._redArg.input.declaration,
    ofOption.certified.callee.CertiLeanTest.Heap.CoveredWrapper.ofEq._redArg.input.declaration]
    ofOption.certified.input.declaration ofOption.certified.input.function 1 :=
  ofOption.certified.refines

/-- A copy of `Std.DTreeMap.Internal.Zipper.prependMap`. -/
def prependMap {α : Type} {β : α → Type} : Impl α β → Zipper α β → Zipper α β
  | .leaf, it => it
  | .inner _ k v l r, it => prependMap l (.cons k v r it)

/-- A copy of `Std.DTreeMap.Internal.Zipper.step`. -/
def step {α : Type} {β : α → Type} :
    Zipper α β → Std.IterStep (Std.IterM (α := Zipper α β) Id ((a : α) × β a)) ((a : α) × β a)
  | .done => .done
  | .cons k v t it => .yield ⟨prependMap t it⟩ ⟨k, v⟩

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Heap.CoveredWrapper.step (witness hole): let _x.21 := CertiLeanTest.Heap.CoveredWrapper.step._redArg x.20; the residual CertiLeanTest.Heap.CoveredWrapper.step.certified.residual is open: ∀ (hole : Code Purity.impure), hole ∈ step.certified.holes → CalleeBodyReady step.certified.input.programCertificate step.certified.program (dispatcher step.certified.program) dispatcherIds [step.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [step.certified.declaration])) step.certified.input.functions (step.certified.ready.callee step.certified.program (dispatcher step.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes step

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean step

/-- `refines` of `step` is the claim of the counted route: `prependMap` in its module calls
itself. -/
example := (step.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

end CertiLeanTest.Heap.CoveredWrapper
