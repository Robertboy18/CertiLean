/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.SpineShaped

/-!
# Instances of the spine arguments from tree shapes

The check `spinesShaped` passes for an object parameter `x` at the spine `[(x, [1])]` (the spine of
a body that cases on the tail of a list parameter) under a list tree shape claim, and fails under
a constructor shape claim or a tree claim at other positions; the shaped argument `lean_box(0)`
(the empty list) then has the entry premise `ParametersSpines` by
`ParametersShaped.parametersSpines`. Each example is one instance; the theorem holds for every
shape context, list of spines and list of parameters.
-/

namespace CertiLeanTest.Closure.SpineShaped

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.Simulation.Concrete.Heap
open CertiLean.CompCert.V318.Concrete.Runtime

/-- An object parameter `x`. -/
def xParam : Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := ImpureType.object
  borrow := false

/-- A context that claims the tree shape of no layouts at the recursive position `1` (the tail of
a list cell) for every local. -/
def listContext : ShapeContext := fun _ => some (.tree [] [1])

/-- The check passes for `x` at the spine `[(x, [1])]` under the list tree claim. -/
example : spinesShaped listContext [(xParam.fvarId, [1])] [xParam] = true := by decide

/-- The check fails under a constructor shape claim. -/
example : spinesShaped (fun _ => some (.constructor [])) [(xParam.fvarId, [1])] [xParam] = false :=
  by decide

/-- The check fails under a tree claim at other positions. -/
example : spinesShaped (fun _ => some (.tree [] [0])) [(xParam.fvarId, [1])] [xParam] = false := by
  decide

/-- The check ignores spines of locals that are no parameter. -/
example : spinesShaped (fun _ => none) [(⟨`y⟩, [1])] [xParam] = true := by decide

/-- The tree-shaped argument `lean_box(0)` of `x` is a spine value at `[1]`, in every state. -/
example (state : CertiLean.Runtime.State) :
    ParametersSpines [(xParam.fvarId, [1])] state [xParam] [.tagged 0] :=
  have shaped : ParametersShaped listContext state.heap [xParam] [.tagged 0] :=
    ⟨fun _ found => by cases found; exact .tree _ _ _ (.tagged 0 (by decide)), trivial⟩
  shaped.parametersSpines (by decide)

end CertiLeanTest.Closure.SpineShaped
