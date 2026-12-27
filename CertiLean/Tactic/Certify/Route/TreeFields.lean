/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Route.HeaderTags

/-! # Header comparisons with arbitrary constructor sizes -/

@[expose] public section

namespace CertiLean.EndToEnd.EntrySwitch
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- Constructor layouts paired with the positions of recursive fields. -/
abbrev Rows := List (ConstructorLayout × List Nat)

/-- Add any field counts for a tag, retaining its recursive positions. -/
def moreRows (rows : Rows) (ls : List ConstructorLayout) : Rows :=
  (ls.flatMap fun l => rows.filterMap fun (old, is) =>
    if old.tag == l.tag then some (l, is) else none) ++ rows

/-- A recursive projection checked on the original rows is still recursive. -/
theorem moreRows.keeps {rows : Rows} (ls : List ConstructorLayout) {tag i}
    (ok : recursiveAt rows tag i = true) :
    recursiveAt (moreRows rows ls) tag i = true := by
  apply List.all_eq_true.mpr
  rintro ⟨l, is⟩ mem
  rcases List.mem_append.mp mem with extra | old
  · obtain ⟨layout, _, h⟩ := List.mem_flatMap.mp extra
    obtain ⟨⟨prev, indices⟩, found, eq⟩ := List.mem_filterMap.mp h
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i same
    cases Option.some.inj eq
    simpa only [beq_iff_eq.mp same] using List.all_eq_true.mp ok _ found
  · exact List.all_eq_true.mp ok _ old

/-- Keep the projection policy. Uniform trees can use any layout. A
tag-dependent tree can use any layout with the specified tag. -/
def flexible (shapes : ShapeContext) (ls : List ConstructorLayout) : ShapeContext :=
  fun x => match shapes x with
    | some (.tree old is) => some (.tree (ls ++ old) is)
    | some (.treeAt rows tag) => some (.treeAt (moreRows rows ls) tag)
    | other => other

/-- The comparison follows the same recursive positions, with the actual
layouts of the caller's constructors available at every node. -/
def TreeFields (shapes : ShapeContext) (ps : List (Param .impure))
    (args : List CertiLean.Runtime.Value) (s : CertiLean.Runtime.State) : Prop :=
  ParametersShaped (flexible shapes (heapLayouts s)) s.heap ps args

/-- Adding layouts never invalidates a tree under the old tag policy. -/
theorem moreRows.tree {heap rows tag v} (ls : List ConstructorLayout)
    (held : TreeAtHolds heap rows tag v) : TreeAtHolds heap (moreRows rows ls) tag v := by
  induction held with
  | tagged t n fits => exact .tagged t n fits
  | heap t a o found l is mem matched known _ children =>
    exact .heap t a o found l is (List.mem_append_right _ mem) matched known
      fun _ _ _ payload _ _ index field => children payload index field

/-- Every old parameter shape is sufficient under the extended layouts. -/
theorem TreeFields.original {shapes ps args s}
    (held : ParametersShaped shapes (CertiLean.Runtime.State.heap s) ps args) :
    TreeFields shapes ps args s := by
  induction ps generalizing args with
  | nil => cases args <;> trivial
  | cons p ps ih =>
    cases args with
    | nil => trivial
    | cons v vs =>
      refine ⟨?_, ih held.2⟩
      have prev := held.1
      unfold flexible
      cases eq : shapes p.fvarId with
      | none => exact Shaped.none _ _
      | some shape =>
        have h := prev _ eq
        cases shape <;> try exact Shaped.of_holds h
        case tree =>
          cases h with
          | tree _ _ _ t => exact Shaped.of_holds (.tree _ _ _
              (t.mono (fun _ mem => List.mem_append_right _ mem) (fun _ mem => mem)))
        case treeAt =>
          cases h with
          | treeAt _ _ _ t => exact Shaped.of_holds (.treeAt _ _ _ (moreRows.tree _ t))

/-- Instantiate the checked body with the layouts of this heap. -/
theorem treeFields {program shapes function d code}
    (runs : ∀ ls, HeaderContractShapedCallRefines program (flexible shapes ls) function d code) :
    CountedReachedRuns program (headerContractRuntime program)
      Program.GeneratedMainInlineHeader.identifiers.projection (Source.Model.prims.closeCalls [d])
      id function d code (TreeFields shapes d.params.toList) := by
  intro args s b v last typed held
  exact (runs (heapLayouts s)).reachedRuns args s b v last typed held

/-- Every layout in an arbitrary collection belongs to that collection. -/
theorem layoutRefl (ls : List ConstructorLayout) :
    (ls.all fun l => decide (l ∈ ls)) = true := by simp

/-- The two shape tests may each depend on the layout parameter. -/
theorem both {x y : Bool} (a : x = true) (b : y = true) : (x && y) = true :=
  Bool.and_eq_true_iff.mpr ⟨a, b⟩

/-- Projecting a recursive field produces the same tree without a known tag. -/
theorem field (rows : Rows) (ls : List ConstructorLayout) (tag : Option Nat) (i : Nat)
    (present : recursiveAt rows tag i = true) :
    ShapeImplies (fieldShape (some (.treeAt (moreRows rows ls) tag)) i)
      (some (.treeAt (moreRows rows ls) none)) = true := by
  simp [fieldShape, moreRows.keeps ls present, ShapeImplies.refl]

/-- Comparing a tag-dependent layout table to itself always succeeds. -/
theorem rowsRefl (rows : Rows) : decide (rows = rows) = true := by simp

end CertiLean.EndToEnd.EntrySwitch
