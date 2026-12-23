/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.ResultCtorsCall
import CertiLeanTest.Ownership.Call

/-!
# The constructor of the value of a constant, as a `cases`

`viaConst := let c := constCell; let s := forward c; return s` passes `forward`, whose parameter
is assumed to be a cell of `C`, the value of the constant `constCell := let c := ctor C[◾];
return c`. The checker knows no constructor of the value of a call, so it rejects `viaConst` with
`Rule.argCtorUnknown` when it checks the assumption at the calls. With `cases c` of the one
alternative `C` after that `let` (`Program.annotateResults [(constCell, C)]`) it accepts the
program; every closed call of the program is a closed call of its annotation
(`closedCall_annotateResults`) when the closed calls of `constCell` return cells of `C`. In the
concrete model they do, as the body of `constCell` returns a value of `C` (`ReturnsCtor`,
`resultTags_closedCall_model`), when the primitive calls of `constCell` do, as when the primitive
calls are only of the function `g` outside the program (`closedCall_annotateResultCtors_outside`),
and as the primitive relation of the concrete model does, since `constCell` is named like no
modeled extern (`resultTags_prim`).
-/

namespace CertiLeanTest.Ownership.ResultCtors

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Source CertiLean.Source.Ownership
open CertiLeanTest.Ownership CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call

/-- The constructor `C` (index 0, one object field). -/
def cellC : CtorInfo := ctorInfo `C 0 1

/-- `C` assumed of the one parameter of `forward`. -/
def constCtors : List (Name × List (Option CtorInfo)) := [(`forward, [some cellC])]

/-- `constCell := let c : obj := ctor C[◾]; return c`, with `c = _uniq.4`. -/
def constCellDecl : Decl .impure where
  toSignature := { name := `constCell, levelParams := [], type := obj, params := #[] }
  value := .code <|
    .let { fvarId := uniqFVarId 4, binderName := `c, type := obj,
           value := .ctor cellC #[.erased] }
      (.return (uniqFVarId 4))
  recursive := false
  inlineAttr? := none

/-- `viaConst := let c : obj := constCell; let s : tobj := forward c; return s`, with
`c = _uniq.5` and `s = _uniq.6`. -/
def viaConstDecl : Decl .impure where
  toSignature := { name := `viaConst, levelParams := [], type := tobj, params := #[] }
  value := .code <|
    .let { fvarId := uniqFVarId 5, binderName := `c, type := obj,
           value := .fap `constCell #[] }
      (.let { fvarId := uniqFVarId 6, binderName := `s, type := tobj,
              value := .fap `forward #[.fvar (uniqFVarId 5)] }
        (.return (uniqFVarId 6)))
  recursive := false
  inlineAttr? := none

/-- The program `[forward, constCell, viaConst]`. -/
def constProgram : Program :=
  { decls := [forwardDecl tobj, constCellDecl, viaConstDecl], prims := [] }

/-- The witness that imports `g`, which borrows nothing. -/
def constWitness : Witness := { imports := [(`g, [false])] }

/-- The constructor of the value of `constCell`. -/
def constResults : List (Name × CtorInfo) := [(`constCell, cellC)]

/-- With `C` assumed of the parameter of `forward` and checked at the calls, `check` rejects the
program: `viaConst` passes `forward` the value of `constCell`, of unknown constructor
(`Rule.argCtorUnknown`). It accepts the program annotated with the constructor of the value of
`constCell`. -/
theorem viaConst_annotated :
    Ownership.check constProgram constWitness constCtors constCtors = false ∧
      (checkDecl constProgram constWitness viaConstDecl [] constCtors
        matches .error .argCtorUnknown) = true ∧
      Ownership.check (constProgram.annotateResults constResults) constWitness constCtors
        constCtors = true := by
  decide +kernel

/-- The bodies of the declarations that `constResults` names return values of their
constructors: the body of `constCell` returns a value of `C`. -/
theorem constCell_returnsCtor : ∀ d ∈ constProgram.decls, ∀ info,
    constResults.lookup d.name = some info → ∀ body, d.value = .code body →
      ReturnsCtor info body := by
  intro d hd info hinfo body hbody
  simp only [constProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · have hnone : constResults.lookup (forwardDecl tobj).name = none := rfl
    rw [hnone] at hinfo
    cases hinfo
  · have hcell : constResults.lookup constCellDecl.name = some cellC := rfl
    rw [hcell] at hinfo
    cases hinfo
    cases hbody
    exact .ctor rfl
  · have hnone : constResults.lookup viaConstDecl.name = none := rfl
    rw [hnone] at hinfo
    cases hinfo

/-- Every closed call of `constProgram` in the concrete model is a closed call of the annotated
program that `check` accepts (`viaConst_annotated`), when the primitive calls of `constCell`
return values of `C`. -/
example {primitives : Runtime.Primitives} (plain : primitives.smallTags = false)
    {prim : CallRel (ghostRC (Runtime.model primitives))}
    (hprim : ResultTags prim constResults) {f : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value}
    (h : closedCall constProgram.decls prim Model.enter Model.leave f values state state' result) :
    closedCall (constProgram.annotateResults constResults).decls prim Model.enter Model.leave f
      values state state' result :=
  closedCall_annotateResults_model plain hprim constCell_returnsCtor h

/-- `resultCtors` finds the constructor of the value of `constCell` in its body, and `check`
accepts the program annotated with what it finds. -/
theorem viaConst_resultCtors :
    Ownership.check (constProgram.annotateResults (resultCtors constProgram.decls)) constWitness
      constCtors constCtors = true := by
  decide +kernel

/-- Every closed call of `constProgram` in the concrete model is a closed call of the program
annotated with the constructors that `resultCtors` finds, which `check` accepts
(`viaConst_resultCtors`), when the primitive calls of `constCell` return values of `C`. -/
example {primitives : Runtime.Primitives} (plain : primitives.smallTags = false)
    {prim : CallRel (ghostRC (Runtime.model primitives))}
    (hprim : ResultTags prim (resultCtors constProgram.decls)) {f : Name}
    {values : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value}
    (h : closedCall constProgram.decls prim Model.enter Model.leave f values state state' result) :
    closedCall (constProgram.annotateResults (resultCtors constProgram.decls)).decls prim
      Model.enter Model.leave f values state state' result :=
  closedCall_annotateResultCtors_model plain (by decide) hprim h

/-- `g`, the function that `forward` calls, is the name of no declaration of `constProgram`. -/
theorem g_outside : ∀ d ∈ constProgram.decls, d.name ≠ `g := by
  intro d hd
  simp only [constProgram, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide

/-- With primitive calls only of `g`, the function outside `constProgram` that `forward` calls,
every closed call of `constProgram` in the concrete model is a closed call of the program annotated
with the constructors that `resultCtors` finds, with no premise on the results of calls
(`closedCall_annotateResultCtors_outside`). -/
example {primitives : Runtime.Primitives} (plain : primitives.smallTags = false)
    {prim : CallRel (ghostRC (Runtime.model primitives))} {f : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value}
    (h : closedCall constProgram.decls (fun f values state state' result =>
      f = `g ∧ prim f values state state' result) Model.enter Model.leave f values state state'
      result) :
    closedCall (constProgram.annotateResults (resultCtors constProgram.decls)).decls
      (fun f values state state' result => f = `g ∧ prim f values state state' result)
      Model.enter Model.leave f values state state' result :=
  closedCall_annotateResultCtors_outside plain (by decide)
    (fun _ _ _ _ _ hcall d hd hname => g_outside d hd (hname.trans hcall.1)) h

/-- The same at any primitives with the bound on the tags of a `cases` turned off: no premise on the
switch (`closedCall_annotateResultCtors_withSmallTags`). -/
example (primitives : Runtime.Primitives)
    {prim : CallRel (ghostRC (Runtime.model (primitives.withSmallTags false)))} {f : Name}
    {values : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value}
    (h : closedCall constProgram.decls (fun f values state state' result =>
      f = `g ∧ prim f values state state' result) Model.enter Model.leave f values state state'
      result) :
    closedCall (constProgram.annotateResults (resultCtors constProgram.decls)).decls
      (fun f values state state' result => f = `g ∧ prim f values state state' result)
      Model.enter Model.leave f values state state' result :=
  closedCall_annotateResultCtors_withSmallTags primitives (by decide)
    (fun _ _ _ _ _ hcall d hd hname => g_outside d hd (hname.trans hcall.1)) h

/-- The ownership contract of the closed calls of `constProgram` with primitive calls only of `g`,
from caller states that meet `inv`, follows from that of the closed calls of the program annotated
with the constructors that `resultCtors` finds (`OwningCall.of_annotateResultCtors`). -/
example {base primitives primitives' : Runtime.Primitives}
    (plain : primitives.smallTags = false)
    {prim : CallRel (ghostRC (Runtime.model primitives))}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {function : Name}
    {values owned borrowed : List Runtime.Value}
    (h : Invariant.OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall (constProgram.annotateResults (resultCtors constProgram.decls)).decls
              (fun f values state state' result => f = `g ∧ prim f values state state' result)
              Model.enter Model.leave function values state state' result }
      primitives' function values owned borrowed) :
    Invariant.OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall constProgram.decls
              (fun f values state state' result => f = `g ∧ prim f values state state' result)
              Model.enter Model.leave function values state state' result }
      primitives' function values owned borrowed :=
  Invariant.OwningCall.of_annotateResultCtors plain (by decide)
    (fun _ _ _ _ _ hcall d hd hname => g_outside d hd (hname.trans hcall.1)) h

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- `constCell`, the one function with a constructor in `resultCtors constProgram.decls`, is named
like no modeled extern. -/
theorem constCell_undeclared : ∀ entry ∈ resultCtors constProgram.decls, entry.1 ∉ primNames := by
  decide +kernel

/-- In the concrete model, every closed call of `constProgram` over the primitive relation
`Model.prim` is a closed call of the program annotated with the constructors that `resultCtors`
finds, with no premise on the results of calls (`resultTags_prim`). -/
example {primitives : Runtime.Primitives} (plain : primitives.smallTags = false) {f : Name}
    {values : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value}
    (h : closedCall (rt := ghostRC (Runtime.model primitives)) constProgram.decls Model.prim
      Model.enter Model.leave f values state state' result) :
    closedCall (rt := ghostRC (Runtime.model primitives))
      (constProgram.annotateResults (resultCtors constProgram.decls)).decls Model.prim
      Model.enter Model.leave f values state state' result :=
  closedCall_annotateResultCtors_model plain (by decide) (resultTags_prim constCell_undeclared) h

/-- The ownership contract of the closed calls of `constProgram` over the modeled externs
(`Model.prims.call`), from caller states that meet `inv`, follows from that of the closed calls of
the program annotated with the constructors that `resultCtors` finds
(`OwningCall.of_annotateResultCtors_model`, `resultTags_prim`). -/
example {base primitives' : Runtime.Primitives}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {function : Name}
    {values owned borrowed : List Runtime.Value}
    (h : Invariant.OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall (rt := ghostRC (Runtime.model Model.prims))
              (constProgram.annotateResults (resultCtors constProgram.decls)).decls
              Model.prims.call Model.enter Model.leave function values state state' result }
      primitives' function values owned borrowed) :
    Invariant.OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall (rt := ghostRC (Runtime.model Model.prims)) constProgram.decls
              Model.prims.call Model.enter Model.leave function values state state' result }
      primitives' function values owned borrowed :=
  Invariant.OwningCall.of_annotateResultCtors_model rfl (by decide)
    (resultTags_prim constCell_undeclared) h

end CertiLeanTest.Ownership.ResultCtors
