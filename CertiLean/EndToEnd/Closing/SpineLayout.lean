/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.TypedLayout
public import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-! # Constructor spines from argument trees

The positions read by a recursive loop determine the paths to inspect.
For a list traversal along field 1, field 0 can even contain a closure.
`ArgumentTree.Spine` and `ArgumentTree.Spine.layout` are in Closing/Closure/RootsReached.lean, where
the closure claims at laid-out arguments use them (`ParametersSpineTrees`).
-/

@[expose] public section

namespace CertiLean.Runtime.ArgumentTree

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Check the parameter spine requirements directly on the allocation trees, position by
position: the case of `EndToEnd.ParametersSpineTrees.layout` where each argument is the value of
the tree at its own position. -/
theorem parametersSpines {spines : List (FVarId × List Nat)}
    {params : List (Param .impure)} {trees : List ArgumentTree}
    (shape : ∀ p tree, (p, tree) ∈ params.zip trees →
      ∀ indices, (p.fvarId, indices) ∈ spines → Spine indices tree)
    (s : State) :
    ParametersSpines spines (layoutAll s trees).1 params (layoutAll s trees).2 :=
  EndToEnd.ParametersSpineTrees.layout s fun p _ pair indices selected => by
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp pair
    obtain ⟨param, valued⟩ := List.getElem?_zip_eq_some.mp found
    have bound : i < trees.length :=
      layoutAll_length s trees ▸ (List.getElem?_eq_some_iff.mp valued).1
    exact ⟨i, trees[i], List.getElem?_eq_getElem bound, valued, shape p _
      (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
        ⟨param, List.getElem?_eq_getElem bound⟩⟩) indices selected⟩

end CertiLean.Runtime.ArgumentTree
