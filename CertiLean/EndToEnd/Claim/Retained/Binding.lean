/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.Retained.Layout

/-!
# Reading a laid-out argument at the source entry

`parameterSlot arg params` is the index of the parameter of `params` that binds `arg`: the last one
with the name of `arg`, since `bindParams` writes the parameters in order and a later one of the
same name overwrites an earlier one.

`Image.read_bound`: when the images `images` are buildable at `depth`, `arg` has the slot `index`
in `params`, `images[index]? = some i`, the values `args` are an `EndToEnd.InitialLayout` of the
trees of `images` in the source state `state`, and `bindParams` binds `params` to `args` in the
fresh frame `Model.enter state` with the result `entry`, then `arg` holds in `entry` a value that
reads back as `i` at `depth`.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Find the argument of a local in the source parameter list. As with binding,
later parameters take precedence if a name occurs more than once. -/
def parameterSlot (arg : FVarId) : List (Param .impure) → Option Nat
  | [] => none
  | p :: ps =>
    match parameterSlot arg ps with
    | some n => some (n + 1)
    | none => if arg.name = p.fvarId.name then some 0 else none

/-- Binding leaves the heap intact. The final value of the requested local
is given by its slot, or by the starting frame when it has no slot. -/
private theorem binding {primitives : Primitives} {params : List (Param .impure)}
    {values : List Value} {state entry : State}
    (bound : bindParams (model primitives) params values state = some entry) (arg : FVarId) :
    entry.heap = state.heap ∧ entry.read arg =
      match parameterSlot arg params with
      | some i => values[i]?
      | none => state.read arg := by
  induction params generalizing state values with
  | nil =>
    cases values with
    | nil => cases bound; exact ⟨rfl, rfl⟩
    | cons => cases bound
  | cons p ps ih =>
    cases values with
    | nil => cases bound
    | cons v vs =>
      obtain ⟨heap, read⟩ := ih (state := state.write p.fvarId v) (values := vs) bound
      refine ⟨heap, ?_⟩
      rw [read, parameterSlot]
      cases parameterSlot arg ps with
      | some n => rfl
      | none =>
        by_cases eq : arg.name = p.fvarId.name <;> simp [State.read, State.write, eq]

/-- Recover the source readback equation from the layout equality. -/
private theorem readAll_of_layout {depth : Nat} {images : List Image}
    {s state : State} {args : List Value}
    (fit : ∀ i ∈ images, i.Buildable depth)
    (laid : ArgumentTree.layoutAll s (images.map Image.tree) = (state, args)) :
    Image.readAll (Image.read? depth state) args = some images := by
  have reads := Image.readAll_layout fit s
  rw [laid] at reads
  exact reads

/-- From a real argument layout and checked parameter binding, recover the local
chosen by the compiler and its encoded value at the source entry. -/
theorem Image.read_bound {program : CompCert.V318.Concrete.CheckedProgram}
    {primitives : Primitives} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {images : List Image}
    {depth index : Nat} {arg : FVarId} {i : Image}
    (fit : ∀ child ∈ images, child.Buildable depth)
    (slot : parameterSlot arg params = some index) (selected : images[index]? = some i)
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model primitives) params args (Model.enter state) = some entry) :
    ∃ v, entry.read arg = some v ∧ Image.read? depth entry v = some i := by
  obtain ⟨_, _, _, _, _, _, laid⟩ := layout
  have reads := readAll_of_layout fit laid
  obtain ⟨v, found, image⟩ := Image.readAll_getElem? reads _ _ selected
  obtain ⟨heap, read⟩ := binding bound arg
  rw [slot] at read
  exact ⟨v, read.trans found, (congrFun (Image.read?_heap_eq (s := state) heap depth) v).trans image⟩

end CertiLean.Source.Claim
