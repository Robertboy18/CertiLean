/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Reached
public import CertiLean.Tactic.Certify.Route.Submodule

/-! # Closed source calls at reached memories of a larger checked module -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Use a counted execution at the very same declaration and program.
A source call on the smaller module still runs with the larger table of
callees when their definitions and partial application arities agree.
The original primitives include the full range of scalar tags. -/
theorem CountedReachedRuns.submodule {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {P Q : List (Decl .impure)} {nat : Bool}
    {tables : Source.Model.Externs}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedReachedRuns program runtime ids
      ((Source.Model.routePrims tables false).closeCalls Q) entries function declaration code)
    (sub : P ⊆ Q) (ok : Submodule.arities P Q = true) (allows : (nat && !tables.on) = false) :
    CountedReachedRuns program runtime ids ((Submodule.source nat).closeCalls P)
      entries function declaration code := by
  intro args state entry result final typed pre bind run
  let rt := Runtime.model ((Submodule.source nat).closeCalls P)
  let c := ((Source.Model.routePrims tables false).closeCalls Q).call
  let pap := Runtime.closurePartialApply (GlobalInfo.ofDecls Q)
  refine runs args state entry result final typed pre ?_ ?_
  · exact (bindParams_withPartialApply (rt := Source.withCall rt c) (partialApply := pap)
      _ _ _).trans ((Source.bindParams_withCall (rt := rt) c _ _ _).trans bind)
  · exact exec_withPartialApply (rt := Source.withCall rt c) (partialApply := pap)
      (Submodule.pap ok) (Source.exec_mono (rt := rt) (c := c) (Submodule.callFrom sub ok allows) run)

/-- At a declaration without void parameters, every argument of the
source call is passed to the Clight function, in the original order. -/
theorem CountedReachedRuns.keepAll {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedReachedRuns program runtime ids primitives
      (nonvoidEntries declaration.params.toList) function declaration code)
    (all : declaration.params.toList.all (fun p => !p.type.isVoid) = true) :
    CountedReachedRuns program runtime ids primitives id function declaration code := by
  have eq : nonvoidEntries (α := CertiLean.Runtime.Value) declaration.params.toList = id :=
    funext fun _ => nonvoidEntries_of_nonvoid fun p mem =>
      by simpa using List.all_eq_true.mp all p mem
  rw [eq] at runs
  exact runs

end CertiLean.EndToEnd
