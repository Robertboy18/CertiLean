/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-!
# Spine arguments from tree shapes

A closure call whose callee cases on a field it projects from a parameter asks of its caller that
the argument is a spine value (`ParametersSpines`): at `indices = [1]`, a list whose every tail is a
constructor value. The shape checker carries parameter shapes through every checked call
(`ParametersShaped`), and a value of the tree shape `tree layouts recursive` is a spine value at
`recursive` (`SpineConstructors.of_treeHolds`). This module joins the two.

* `spinesShaped context spines params`: for every parameter of `params` and every entry of `spines`
  at that parameter, `context` claims a tree shape whose recursive positions are the entry's
  positions (a decidable check).
* `ParametersShaped.parametersSpines`: arguments with the parameter shapes of `context` that pass
  `spinesShaped` have `ParametersSpines spines`.

All results hold for every state, shape context, list of spines and list of parameters.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.Simulation.Concrete.Heap

/-- `spinesShaped context spines params`: for every parameter `param` of `params` and every entry
`(param.fvarId, indices)` of `spines`, `context` claims the shape `tree layouts indices` for
`param`, for some `layouts`. -/
def spinesShaped (context : ShapeContext) (spines : List (FVarId × List Nat))
    (params : List (Param .impure)) : Bool :=
  params.all fun param => spines.all fun entry =>
    entry.1 != param.fvarId || (context param.fvarId).any fun
      | .tree _ recursive => recursive == entry.2
      | _ => false

/-- **Spine arguments from shapes.** Arguments with the parameter shapes of `context`
(`ParametersShaped`), which claims a tree shape at the positions of every entry of `spines` at a
parameter (`spinesShaped`), are spine values at those positions (`ParametersSpines`): each tree
value is a spine value (`SpineConstructors.of_treeHolds`). -/
theorem _root_.CertiLean.Simulation.Concrete.Heap.ParametersShaped.parametersSpines
    {context : ShapeContext} {state : CertiLean.Runtime.State}
    {spines : List (FVarId × List Nat)} {params : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value}
    (shaped : ParametersShaped context state.heap params arguments)
    (checked : spinesShaped context spines params = true) :
    ParametersSpines spines state params arguments := by
  induction params generalizing arguments with
  | nil => intro parameter argument member; simp at member
  | cons param params ih =>
      cases arguments with
      | nil => intro parameter argument member; simp at member
      | cons argument arguments =>
          obtain ⟨head, tail⟩ := shaped
          simp only [spinesShaped, List.all_cons, Bool.and_eq_true] at checked
          intro parameter value member indices inSpines
          rw [List.zip_cons_cons, List.mem_cons] at member
          rcases member with same | member
          · simp only [Prod.mk.injEq] at same
            obtain ⟨rfl, rfl⟩ := same
            have found := List.all_eq_true.mp checked.1 (parameter.fvarId, indices) inSpines
            simp only [bne_self_eq_false, Bool.false_or] at found
            cases claimed : context parameter.fvarId with
            | none => simp [claimed] at found
            | some shape =>
                rw [claimed, Option.any_some] at found
                have holds := head shape claimed
                cases shape with
                | tree layouts recursive =>
                    simp only [beq_iff_eq] at found
                    subst found
                    cases holds with
                    | tree _ _ _ tree => exact SpineConstructors.of_treeHolds rfl tree
                | _ => simp at found
          · exact ih tail checked.2 parameter value member indices inSpines

end CertiLean.CompCert.V318.Concrete.Runtime
