/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.CasesLayoutSteps
import CertiLeanTest.Ownership.CasesLayout

/-!
# Instances of the steps that keep the layouts

* `prim_let_layoutsKept`: every `let` of the source model whose calls are the modeled externs
  (`Model.Prim`) keeps the layouts, the instance of the premises of `evalLet_layoutsKept`.
* `write_layoutsHold`, `bindParams_layoutsHold`: the instances of `LayoutsHold.write` and
  `LayoutsHold.bindParams` at a variable outside `types`.
* `setTag_not_kept`: a tag change of a present cell to another tag does not keep the layouts, so
  a check that keeps the layouts rejects `setTag`.
-/

namespace CertiLeanTest.Ownership.CasesLayoutSteps

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.CasesLayout

/-- Every `let` of the source model with the modeled externs as its calls keeps the layouts. -/
theorem prim_let_layoutsKept {state state' : CertiLean.Runtime.State} {ty : Expr}
    {value : LetValue .impure} {result : Value}
    (h : CertiLean.EvalLet
      (CertiLean.Source.withCall (CertiLean.Source.ghostRC (model CertiLean.Source.Model.prims))
        CertiLean.Source.Model.Prim) state ty value state' result) :
    LayoutsKept state state' :=
  evalLet_layoutsKept prims_keepsLayouts (fun _ _ _ _ _ _ _ hcall => LayoutsKept.prim hcall) h

/-- A write of a variable `y` other than the typed variable `x` keeps its layout. -/
theorem write_layoutsHold (value : Value) :
    LayoutsHold optionLayouts [(⟨`x⟩, ``Option)]
      ((CertiLean.Runtime.State.empty.write ⟨`x⟩ (.tagged 0)).write ⟨`y⟩ value) :=
  LayoutsHold.write (by decide) (tagged_layoutsHold ⟨`x⟩)

/-- Binding a parameter `y` other than the typed variable `x` keeps its layout. -/
theorem bindParams_layoutsHold (value : Value) (ty : Expr) (bound : CertiLean.Runtime.State)
    (hbind : CertiLean.bindParams (CertiLean.Source.ghostRC (model CertiLean.Source.Model.prims))
      [{ fvarId := ⟨`y⟩, binderName := `y, type := ty, borrow := false }] [value]
      (CertiLean.Runtime.State.empty.write ⟨`x⟩ (.tagged 0)) = some bound) :
    LayoutsHold optionLayouts [(⟨`x⟩, ``Option)] bound :=
  LayoutsHold.bindParams rfl hbind (tagged_layoutsHold ⟨`x⟩)

/-- A tag change of a present constructor cell below the next address to another tag does not keep
the layouts: for every state and every such cell. -/
theorem setTag_not_kept {state : CertiLean.Runtime.State} {address : Address}
    {object : HeapObject} {tag : Nat} (hlookup : state.heap address = some object)
    (hlt : address < state.next) (htag : tag ≠ object.header.tag) :
    ¬ LayoutsKept state (state.replaceObject address (object.withTag tag)) := by
  intro h
  obtain ⟨old, hold, hshape⟩ := h.2 address hlt _ (Heap.insert_self _ _ _)
  rw [hlookup, Option.some.injEq] at hold
  subst hold
  exact htag hshape.1

end CertiLeanTest.Ownership.CasesLayoutSteps
