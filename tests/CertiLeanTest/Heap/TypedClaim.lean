/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Typed
import CertiLean.EndToEnd.Recording

/-!
# Instances of the premises of the typed claim of the shaped route

`CertiLean.EndToEnd.Closing.Typed` states the claim of the shaped route from the typing of the
arguments: the argument of a parameter to which a type context gives the layouts of the
constructors of its inductive type is a value of one of those constructors
(`ParametersRepresent`). This file instantiates each premise at `Option`, for one parameter
`x : tobj`:

* `none_represents`: `lean_box(0)` is a value of `Option.none`; `some_represents`: the address of
  a fresh `Option.some` object is a value of `Option.some`;
* `big_not_represents`: the tagged payload `UInt32.size` is a value of no constructor of `Option`
  (the representation excludes it, while every constructor shape needs a payload below
  `UInt32.size`);
* `optionTypes_covers`: the type context with both layouts covers the constructor shape of both
  (`TypeContext.Covers`, by evaluation); `one_not_covered`, `tree_not_covered`,
  `untyped_not_covered`: it covers neither the constructor shape of `Option.some` alone nor a
  tree shape, and a shape without type layouts is not covered;
* `some_parametersRepresent` and `some_shaped`: an instance of `ParametersRepresent` and the
  parameter shapes that `ParametersRepresent.shaped` derives from it;
* `represent_none`, `represent_some`, `option_represents`: the representation of the elements of
  `Option Nat` by layouts (`Source.Claim.Represent.layout`) at both constructors, and
  `Represent.layout_represents` at the layouts of `Option`.

These are instances at one type and one parameter; the theorems they instantiate hold for every
layout, type context, shape context and parameter list.
-/

namespace CertiLeanTest.Heap.TypedClaim

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Simulation.Concrete.Heap
open CertiLean.EndToEnd

/-- The object parameter `x`. -/
def parameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := `x
  type := tobj
  borrow := false

/-- The layouts of the constructors of `Option`. -/
def optionLayouts : List ConstructorLayout :=
  [ConstructorLayout.ofInfo noneInfo, ConstructorLayout.ofInfo someInfo]

/-- The type context that gives every local the layouts of `Option`. -/
def optionTypes : TypeContext := fun _ => some optionLayouts

/-- The shape context that claims the constructor shape of both layouts for every local. -/
def optionShapes : ShapeContext := fun _ => some (.constructor optionLayouts)

/-- `lean_box(0)` is a value of `Option.none` in every heap. -/
theorem none_represents (heap : CertiLean.Runtime.Heap) :
    (ConstructorLayout.ofInfo noneInfo).Represents heap (.tagged 0) :=
  .inl ⟨rfl, rfl, rfl, rfl⟩

/-- The state with one fresh `Option.some` object whose field is `lean_box(7)`. -/
def someState : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate
    (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged 7])).1

/-- The address of that object is a value of `Option.some`. -/
theorem some_represents :
    (ConstructorLayout.ofInfo someInfo).Represents someState.heap
      (.heap CertiLean.Runtime.State.empty.next) :=
  .inr ⟨_, _, rfl,
    CertiLean.Runtime.State.allocate_lookup CertiLean.Runtime.State.empty
      (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged 7]),
    rfl, _, _, _, rfl, rfl, rfl, rfl⟩

/-- The tagged payload `UInt32.size` is a value of no constructor of `Option`, in every heap. -/
theorem big_not_represents (heap : CertiLean.Runtime.Heap) :
    ¬ ∃ layout ∈ optionLayouts, layout.Represents heap (.tagged UInt32.size) := by
  rintro ⟨layout, member, ⟨fields, -, -, same⟩ | ⟨_, _, same, -⟩⟩
  · simp only [optionLayouts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · injection same with same
      exact absurd same (by decide)
    · exact absurd fields (by decide)
  · cases same

/-- The type context of `Option` covers the constructor shape of both layouts. -/
theorem optionTypes_covers : optionTypes.Covers optionShapes [parameter] = true := by decide

/-- It does not cover the constructor shape of `Option.some` alone. -/
theorem one_not_covered :
    optionTypes.Covers (fun _ => some (.constructor [ConstructorLayout.ofInfo someInfo]))
      [parameter] = false := by decide

/-- It does not cover a tree shape. -/
theorem tree_not_covered :
    optionTypes.Covers (fun _ => some (.tree optionLayouts [0])) [parameter] = false := by decide

/-- A shape of a parameter without type layouts is not covered. -/
theorem untyped_not_covered :
    TypeContext.Covers (fun _ => none) optionShapes [parameter] = false := by decide

/-- The argument `.heap 0` of `x` in `someState` represents a value of `Option`. -/
theorem some_parametersRepresent :
    ParametersRepresent optionTypes someState.heap [parameter]
      [.heap CertiLean.Runtime.State.empty.next] := by
  refine ⟨fun layouts same => ?_, trivial⟩
  cases same
  exact ⟨ConstructorLayout.ofInfo someInfo, by decide, some_represents⟩

/-- So it has the parameter shape of `optionShapes` (`ParametersRepresent.shaped`). -/
theorem some_shaped :
    ParametersShaped optionShapes someState.heap [parameter]
      [.heap CertiLean.Runtime.State.empty.next] :=
  ParametersRepresent.shaped optionTypes_covers some_parametersRepresent

/-- The layout of the constructor of an element of `Option Nat`. -/
def optionLayout : Option Nat → ConstructorLayout
  | none => .ofInfo noneInfo
  | some _ => .ofInfo someInfo

/-- `lean_box(0)` represents `none` by layouts. -/
theorem represent_none :
    (Source.Claim.Represent.layout optionLayout).holds someState none (.tagged 0) :=
  none_represents _

/-- The fresh object represents `some 3` by layouts. -/
theorem represent_some :
    (Source.Claim.Represent.layout optionLayout).holds someState (some 3)
      (.heap CertiLean.Runtime.State.empty.next) :=
  some_represents

/-- A value that represents an element of `Option Nat` by layouts is a value of a constructor of
`optionLayouts`. -/
theorem option_represents {b : Option Nat} {v : CertiLean.Runtime.Value}
    (holds : (Source.Claim.Represent.layout optionLayout).holds someState b v) :
    ∃ layout ∈ optionLayouts, layout.Represents someState.heap v :=
  Source.Claim.Represent.layout_represents holds fun b => by
    cases b <;> simp [optionLayout, optionLayouts]

end CertiLeanTest.Heap.TypedClaim
