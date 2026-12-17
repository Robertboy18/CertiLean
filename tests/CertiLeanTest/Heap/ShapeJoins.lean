/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.ShapeJoins
import CertiLean.Tactic.Axioms
import CertiLeanTest.Heap.TreeAt

/-!
# Shapes of a body with a join point

Over the tree values of `Heap.TreeAt` (`SExp`, the shape `treeAt entries none`), `pickOf` is the
impure body

```
def pickOf (@& e : tobj) : tobj :=
  jp k (g : tobj) := return g
  cases e | lit => jmp k e | app => let f := proj[0] e; jmp k f
```

* `module_checked`: `checkModuleJoins` accepts it with `e`, `f`, `g` and the result at
  `treeAt entries none` (kernel evaluation); `codeShape_rejected`: `checkModule` rejects it (it
  rejects every join point).
* `unbound_rejected`: the same body without the join point (a jump to `k` out of scope) is
  rejected; `arguments_rejected`: a join parameter claimed at another shape than the jump
  arguments is rejected.
* `calls`: every closed call of the module in the top-half semantics keeps the shapes and returns
  a value of its result shape (`closedCall_callsShapedJoins`), an instance of the premise
  `ModuleJoinsShaped`.
* `caller_checked`: a caller body with a join point and a call of `pickOf` in a `cases` arm,
  ```
  jp r (s : tobj) := return s
  cases e | lit => jmp r e | app => let f := proj[0] e; let h := pickOf f; jmp r h
  ```
  passes `joinShapeOk` over `[pickOf]` at the signature that claims the parameter shapes of
  `pickOf` at every name and no result shape, with no join point in scope: an instance of the
  premise of the caller route over a body with join points
  (`CalleeEntryReady.joinHeaderCallerRefines`).
-/

namespace CertiLeanTest.Heap.ShapeJoins

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Simulation.Concrete.Heap

/-- The join point `k`. -/
def k : FVarId := uniqFVarId 3

/-- The parameter `g` of `k`. -/
def g : FVarId := uniqFVarId 4

/-- `jp k (g : tobj) := return g`. -/
def joinK : FunDecl .impure :=
  ⟨k, `k, #[{ fvarId := g, binderName := `g, type := TreeAt.ty, borrow := false }], TreeAt.ty,
    .return g⟩

/-- The `cases` on `e` whose arms jump to `k` with `e` and with the head `f`. -/
def casesJump : Code .impure :=
  TreeAt.casesE (.jmp k #[.fvar TreeAt.e])
    (.let { fvarId := TreeAt.f, binderName := `f, type := TreeAt.ty, value := .oproj 0 TreeAt.e }
      (.jmp k #[.fvar TreeAt.f]))

/-- The declaration `pickOf` with the body `body`. -/
def declaration (body : Code .impure) : Decl .impure :=
  { TreeAt.declaration body with name := `pickOf }

/-- `pickOf`. -/
def pickOf : Decl .impure := declaration (.jp joinK casesJump)

/-- The shape witness: `e`, `f`, `g` and the result of `pickOf` are `SExp` values. -/
def signature : ShapeSignature where
  locals _ localId :=
    if localId == TreeAt.e || localId == TreeAt.f || localId == g then
      some (.treeAt TreeAt.entries none)
    else none
  result name := if name == `pickOf then some (.treeAt TreeAt.entries none) else none

/-- The witness is accepted. -/
theorem module_checked : checkModuleJoins [pickOf] signature = true := by decide +kernel

/-- `checkModule` rejects the join point. -/
theorem codeShape_rejected : checkModule [pickOf] signature = false := by decide +kernel

/-- The jumps without the join point in scope are rejected. -/
theorem unbound_rejected : checkModuleJoins [declaration casesJump] signature = false := by
  decide +kernel

/-- A witness that claims for `g` the constructor shape of `lit` alone, which the jump arguments
need not have, is rejected. -/
theorem arguments_rejected :
    checkModuleJoins [pickOf]
      { signature with
        locals := fun name localId =>
          if localId == g then some (.constructor [.ofInfo TreeAt.litInfo])
          else signature.locals name localId } = false := by
  decide +kernel

/-- The signature claims no result shape for the modeled externs. -/
theorem primNames_unclaimed :
    (Source.primNames.all fun name => (signature.result name).isNone) = true := by
  decide +kernel

/-- **Shaped calls.** Every closed call of the module in the top-half semantics keeps the shapes
and returns a value of its result shape. -/
theorem calls :
    CallsShaped [pickOf] signature
      (Source.closedCall (rt := Source.Model.rt) [pickOf] Source.Model.prim Source.Model.enter
        Source.Model.leave) :=
  closedCall_callsShapedJoins TreeAt.literal TreeAt.boxing
    (CallsShaped.prim fun name member =>
      Option.isNone_iff_eq_none.mp (List.all_eq_true.mp primNames_unclaimed name member))
    (checkModuleJoins_sound module_checked)

/-- The join point `r` of the caller body. -/
def r : FVarId := uniqFVarId 6

/-- The parameter `s` of `r`. -/
def s : FVarId := uniqFVarId 7

/-- The result `h` of the call of `pickOf`. -/
def h : FVarId := uniqFVarId 8

/-- `jp r (s : tobj) := return s`. -/
def joinR : FunDecl .impure :=
  ⟨r, `r, #[{ fvarId := s, binderName := `s, type := TreeAt.ty, borrow := false }], TreeAt.ty,
    .return s⟩

/-- The caller body: a join point `r` and a call of `pickOf` on the head `f` in the `app` arm. -/
def callerBody : Code .impure :=
  .jp joinR (TreeAt.casesE (.jmp r #[.fvar TreeAt.e])
    (.let { fvarId := TreeAt.f, binderName := `f, type := TreeAt.ty, value := .oproj 0 TreeAt.e }
      (.let { fvarId := h, binderName := `h, type := TreeAt.ty,
              value := .fap `pickOf #[.fvar TreeAt.f] }
        (.jmp r #[.fvar h]))))

/-- The signature of the caller route: the parameter shapes of `pickOf` at every name, no result
shape. -/
def callerSignature : ShapeSignature := ⟨fun _ => signature.locals `pickOf, fun _ => none⟩

/-- The caller body passes `joinShapeOk` over `[pickOf]` with no join point in scope. -/
theorem caller_checked :
    joinShapeOk [pickOf] callerSignature [] (signature.locals `pickOf) none callerBody = true := by
  decide +kernel

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms module_checked codeShape_rejected unbound_rejected arguments_rejected
  primNames_unclaimed calls caller_checked

end CertiLeanTest.Heap.ShapeJoins
