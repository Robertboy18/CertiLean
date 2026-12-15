/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Data.DTreeMap.Internal.Cell

/-!
# Wrappers of a member with reset blocks or join points

Lean 4.35 compiles a function with erased type arguments, such as `Sum.getRight?`,
`Std.DTreeMap.Internal.Cell.getKey?` or `Prod.swap`, to a wrapper `let y := f._redArg x; return y`
and its member `f._redArg`, whose body is an object `cases` on `x` with reset blocks or join
points. The search before the kernel evaluation leaves a hole at the call of `f._redArg`, so
certify rejected each wrapper with that hole. certify now takes such a wrapper by the covered
route for a wrapper of a joins member (`CoveredJoinsWrapperRoute.certify?`): `f.certified.refines`
is `CoveredJoinsEntryRefines` in the module of `f._redArg` and `f`, at the budget of the member
and the layouts `f.certified.layoutsTop` of the wrapper's argument, from
`Closing.Input.coveredJoinsWrapperRefines`, which holds for every program; the three functions
here are examples of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open Std.DTreeMap.Internal

namespace CertiLeanTest.Heap.JoinsWrapperRoute

/-- The right value of a sum, as `Sum.getRight?`. -/
def getRight? {α β : Type} : α ⊕ β → Option β
  | .inr b => some b
  | .inl _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getRight?

/-- `refines` of `getRight?` is the claim of the covered route for a wrapper of a joins member, at
budget 1. -/
example : CoveredJoinsEntryRefines
    (getRight?.certified.input.headerProgram getRight?.certified.inline_closure)
    (getRight?.certified.input.headerRuntime getRight?.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [getRight?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getRight?._redArg.input,
          getRight?.certified.input])))
    (List.map Closing.Input.declaration
      [getRight?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getRight?._redArg.input,
        getRight?.certified.input])
    getRight?.certified.input.declaration getRight?.certified.input.function 1
    getRight?.certified.layoutsTop :=
  getRight?.certified.refines

/-- The key of a cell, as `Std.DTreeMap.Internal.Cell.getKey?`. -/
def getKey? {α : Type} {β : α → Type} [Ord α] {k : α} (c : Cell α β (compare k)) : Option α :=
  match c.inner with
  | none => none
  | some p => some p.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean getKey?

/-- `refines` of `getKey?`, at budget 2. -/
example : CoveredJoinsEntryRefines
    (getKey?.certified.input.headerProgram getKey?.certified.inline_closure)
    (getKey?.certified.input.headerRuntime getKey?.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [getKey?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getKey?._redArg.input,
          getKey?.certified.input])))
    (List.map Closing.Input.declaration
      [getKey?.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.getKey?._redArg.input,
        getKey?.certified.input])
    getKey?.certified.input.declaration getKey?.certified.input.function 2
    getKey?.certified.layoutsTop :=
  getKey?.certified.refines

/-- The swapped pair, as `Prod.swap`. -/
def swap {α β : Type} (p : α × β) : β × α := (p.2, p.1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swap

/-- `refines` of `swap`, at budget 2. -/
example : CoveredJoinsEntryRefines
    (swap.certified.input.headerProgram swap.certified.inline_closure)
    (swap.certified.input.headerRuntime swap.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls (List.map Closing.Input.declaration
        [swap.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.swap._redArg.input,
          swap.certified.input])))
    (List.map Closing.Input.declaration
      [swap.certified.callee.CertiLeanTest.Heap.JoinsWrapperRoute.swap._redArg.input,
        swap.certified.input])
    swap.certified.input.declaration swap.certified.input.function 2
    swap.certified.layoutsTop :=
  swap.certified.refines

end CertiLeanTest.Heap.JoinsWrapperRoute
