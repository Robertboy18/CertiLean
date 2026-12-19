/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.TypedLayout
import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-! # Constructor spines from argument trees

The positions read by a recursive loop determine the paths to inspect.
For a list traversal along field 1, field 0 can even contain a closure.
-/

namespace CertiLean.Runtime.ArgumentTree

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A spine follows only the selected fields, stopping at a bounded tag
or a constructor with no such field. -/
inductive Spine (indices : List Nat) : ArgumentTree → Prop where
  | tagged (n : Nat) (fits : n < UInt32.size) : Spine indices (.tagged n)
  | ctor (info : CtorInfo) (fields : List ArgumentTree)
      (children : ∀ i ∈ indices, ∀ child, fields[i]? = some child → Spine indices child) :
      Spine indices (.ctor info fields)

/-- Recover the allocation of one field and the extension that followed it. -/
private theorem fieldLayout (s : State) (trees : List ArgumentTree) (i : Nat) (v : Value)
    (atIndex : (layoutAll s trees).2[i]? = some v) :
    ∃ tree start, trees[i]? = some tree ∧ (tree.layout start).2 = v ∧
      (layoutAll s trees).1.ExtendsBelow (tree.layout start).1 := by
  induction trees generalizing s i with
  | nil => simp [layoutAll] at atIndex
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [layoutAll] at atIndex
      exact ⟨x, s, rfl, atIndex, layoutAll_extends _ _⟩
    | succ j =>
      exact ih (x.layout s).1 j (by simpa [layoutAll] using atIndex)

/-- A structural spine is a heap spine, even after allocating later siblings. -/
theorem Spine.layout {indices : List Nat} {tree : ArgumentTree} (h : Spine indices tree)
    (s : State) {t : State} (later : t.ExtendsBelow (tree.layout s).1) :
    SpineConstructors indices t (tree.layout s).2 := by
  induction h generalizing s with
  | tagged n fits => exact .tagged n fits
  | ctor info fields _ ih =>
    let base := (layoutAll s fields).1
    let values := (layoutAll s fields).2
    refine .heap base.next (HeapObject.initialConstructor info values) ?_ values _ _ rfl ?_
    · rw [later.2 base.next (Nat.lt_succ_self _)]
      exact base.allocateConstructor_lookup _ _
    · intro i selected v atIndex
      obtain ⟨child, start, pos, rfl, rest⟩ := fieldLayout s fields i v atIndex
      exact ih i selected child pos start (rest.trans ((State.ExtendsBelow.allocate _ _).trans later))

/-- Check the parameter spine requirements directly on the allocation trees. -/
theorem parametersSpines {spines : List (FVarId × List Nat)}
    {params : List (Param .impure)} {trees : List ArgumentTree}
    (shape : ∀ p tree, (p, tree) ∈ params.zip trees →
      ∀ indices, (p.fvarId, indices) ∈ spines → Spine indices tree)
    (s : State) :
    ParametersSpines spines (layoutAll s trees).1 params (layoutAll s trees).2 := by
  induction params generalizing s trees with
  | nil => simp [ParametersSpines]
  | cons p ps ih =>
    cases trees with
    | nil => simp [ParametersSpines, layoutAll]
    | cons x xs =>
      intro q v pair indices selected
      rw [layoutAll, List.zip_cons_cons, List.mem_cons] at pair
      rcases pair with same | tail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact (shape _ x (by simp) indices selected).layout s (layoutAll_extends _ _)
      · apply ih (trees := xs) _ (x.layout s).1 q v tail indices selected
        exact fun r tree pos => shape r tree (by simp [pos])

end CertiLean.Runtime.ArgumentTree
