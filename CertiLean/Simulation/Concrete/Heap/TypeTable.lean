/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# Values of the types of a type table

The shapes of the shape checker (`ObjectShape`) are structural approximations of the values of
inductive types: the shape `constructor layouts` holds of every tagged payload below
`UInt32.size`, and the shapes `tree`, `treeAt` and `fields` say what the object fields at some
positions hold. This module states the typing of a value instead, recursively, and proves that
it gives those shapes, for every heap:

* `TypeTable`: at each index, the layouts of the constructors of a type, each with the object-field
  positions of its constructor that hold values of a type of the table, with the index of that
  type; `TypeTable.Holds table heap type value`: `value` is the tagged payload of a layout of
  `type` without fields (`lean_box(tag)`), or the address of an object of `heap` that matches a
  layout of `type` and whose object fields at the positions of that layout are values of their
  types, recursively;
* `TypeTable.CoversShape table type shape`: a Boolean check that every value of `type` has the
  shape `shape`, and `TypeTable.Holds.shape`, its proof: the layouts of `type` are among those of
  the shape, with tags below `UInt32.size`; the recursive positions of a `tree` or `treeAt` shape
  hold values of `type` again wherever the layout has the field; the positions of a `fields` shape
  hold values of a type whose layouts the shape claims; the typed shape of the table at `type`
  holds when every tag of the table is below `UInt32.size` (`TypeTable.Holds.typed`);
* `TableContext`, `ParametersOfTypes table types heap parameters arguments`: the argument of each
  parameter to which `types` gives a type index is a value of that type; `TypeTable.Covers` checks
  `TypeTable.CoversShape` at the parameters, and `ParametersOfTypes.shaped` gives
  `ParametersShaped` from it.

At a table whose entries are the layouts of all the constructors of inductive types, from the
compiler's layout of each constructor (`ConstructorLayout.ofInfo`), with the object fields whose
types are those types, `TypeTable.Holds` is the typing of the values as Lean's code generator
represents them, up to the fields at other positions.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF

/-- A type table: at each index, the layouts of the constructors of a type, each with the
object-field positions of its constructor that hold values of a type of the table, with the index
of that type. -/
abbrev TypeTable := List (List (ConstructorLayout × List (Nat × Nat)))

/-- The layouts of the type `type` of `table`, each with its typed positions; none past the end. -/
def TypeTable.entries (table : TypeTable) (type : Nat) :
    List (ConstructorLayout × List (Nat × Nat)) :=
  table[type]?.getD []

/-- `table.Holds heap type value`: `value` is a value of the type `type` of `table` in `heap`: the
tagged payload `layout.tag` (`lean_box(tag)`) of a layout of `type` without object field, machine
word field or scalar byte, or the address of an object of `heap` that matches a layout of `type`
and whose object field at each position `index` of that layout with the type `child` is a value
of `child`. -/
inductive TypeTable.Holds (table : TypeTable) (heap : CertiLean.Runtime.Heap) :
    Nat → CertiLean.Runtime.Value → Prop where
  | tagged (type : Nat) (layout : ConstructorLayout) (children : List (Nat × Nat))
      (member : (layout, children) ∈ table.entries type) (objectFields : layout.objectFields = 0)
      (usizeFields : layout.usizeFields = 0) (scalarBytes : layout.scalarBytes = 0) :
      TypeTable.Holds table heap type (.tagged layout.tag)
  | heap (type : Nat) (address : CertiLean.Runtime.Address)
      (object : CertiLean.Runtime.HeapObject) (lookup : heap address = some object)
      (layout : ConstructorLayout) (children : List (Nat × Nat))
      (member : (layout, children) ∈ table.entries type) (matched : layout.Matches object)
      (fields : ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃index child field⦄, (index, child) ∈ children → objectFields[index]? = some field →
          TypeTable.Holds table heap child field) :
      TypeTable.Holds table heap type (.heap address)

/-- `table.Within type layouts`: every layout of the type `type` is a member of `layouts`, with a
tag below `UInt32.size`. -/
def TypeTable.Within (table : TypeTable) (type : Nat) (layouts : List ConstructorLayout) : Bool :=
  (table.entries type).all fun entry =>
    decide (entry.1 ∈ layouts) && decide (entry.1.tag < UInt32.size)

/-- `TypeTable.Recurs type entry positions`: every position of `positions` at which the layout of
`entry` has an object field is a position of `entry` with the type `type`. -/
def TypeTable.Recurs (type : Nat) (entry : ConstructorLayout × List (Nat × Nat))
    (positions : List Nat) : Bool :=
  positions.all fun index =>
    !decide (index < entry.1.objectFields) || decide ((index, type) ∈ entry.2)

/-- `table.Tagged`: the tag of every layout of every type of `table` is below `UInt32.size`. -/
def TypeTable.Tagged (table : TypeTable) : Bool :=
  table.all fun entries => entries.all fun entry => decide (entry.1.tag < UInt32.size)

/-- `table.CoversShape type shape`: every value of the type `type` of `table` has the shape `shape`
(`TypeTable.Holds.shape`). For every shape but `live`, the layouts of `type` are among the layouts
the shape claims; for every shape their tags are below `UInt32.size`. At a `tree` shape, every
recursive position at which a layout has an object field holds a value of `type` again
(`TypeTable.Recurs`); at a `treeAt` shape without a known tag, the same at the positions of the
entry of each layout; at a `fields` shape, each of its positions at which a layout has an object
field holds a value of a type whose layouts are among those the shape claims there
(`TypeTable.Within`). A `treeAt` shape with a known tag is not covered. The typed shape
`typed table type` is covered at the type `type` of the table itself when every tag of the table
is below `UInt32.size` (`TypeTable.Tagged`). -/
def TypeTable.CoversShape (table : TypeTable) (type : Nat) : ObjectShape → Bool
  | .live => (table.entries type).all fun entry => decide (entry.1.tag < UInt32.size)
  | .constructor layouts => table.Within type layouts
  | .tree layouts recursive => table.Within type layouts &&
      (table.entries type).all fun entry => TypeTable.Recurs type entry recursive
  | .fields positions => (table.entries type).all fun entry =>
      decide (entry.1.tag < UInt32.size) && positions.all fun position =>
        !decide (position.1 < entry.1.objectFields) || entry.2.any fun child =>
          child.1 == position.1 && table.Within child.2 position.2
  | .treeAt entries none => (table.entries type).all fun entry =>
      decide (entry.1.tag < UInt32.size) && entries.any fun treeEntry =>
        treeEntry.1 == entry.1 && TypeTable.Recurs type entry treeEntry.2
  | .treeAt _ (some _) => false
  | .typed table' type' => decide (table' = table) && decide (type' = type) && table.Tagged

/-- A value of a type whose layouts are among `layouts`, with tags below `UInt32.size`, has the
shape `constructor layouts`. -/
theorem TypeTable.Holds.constructor {table : TypeTable} {heap : CertiLean.Runtime.Heap}
    {type : Nat} {value : CertiLean.Runtime.Value} {layouts : List ConstructorLayout}
    (holds : table.Holds heap type value) (within : table.Within type layouts = true) :
    (ObjectShape.constructor layouts).Holds heap value := by
  simp only [TypeTable.Within, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at within
  cases holds with
  | tagged _ layout _ member => exact .constructorTagged layouts _ (within _ member).2
  | heap _ address object lookup layout _ member matched =>
      exact .constructorHeap layouts address object lookup layout (within _ member).1 matched

/-- A value of a type that covers a tree shape is a tree value of it. -/
theorem TypeTable.Holds.tree {table : TypeTable} {heap : CertiLean.Runtime.Heap} {type : Nat}
    {value : CertiLean.Runtime.Value} {layouts : List ConstructorLayout}
    {recursive : List Nat} (holds : table.Holds heap type value)
    (covers : table.CoversShape type (.tree layouts recursive) = true) :
    TreeHolds heap layouts recursive value := by
  revert covers
  induction holds with
  | tagged type layout children member =>
      intro covers
      simp only [TypeTable.CoversShape, TypeTable.Within, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at covers
      exact .tagged _ (covers.1 _ member).2
  | heap type address object lookup layout children member matched _ children_holds =>
      intro covers
      have whole := covers
      simp only [TypeTable.CoversShape, TypeTable.Within, TypeTable.Recurs, List.all_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_lt] at covers
      refine .heap address object lookup layout (covers.1 _ member).1 matched
        fun objectFields usizeFields scalarBytes payload index field position found => ?_
      have below := matched.index_lt payload found
      have typed := (covers.2 _ member index position).resolve_left (Nat.not_le.mpr below)
      exact children_holds payload typed found whole

/-- A value of a type that covers a `treeAt` shape without a known tag is a value of
`TreeAtHolds`. -/
theorem TypeTable.Holds.treeAt {table : TypeTable} {heap : CertiLean.Runtime.Heap}
    {type : Nat} {value : CertiLean.Runtime.Value}
    {entries : List (ConstructorLayout × List Nat)} (holds : table.Holds heap type value)
    (covers : table.CoversShape type (.treeAt entries none) = true) :
    TreeAtHolds heap entries none value := by
  revert covers
  induction holds with
  | tagged type layout children member =>
      intro covers
      simp only [TypeTable.CoversShape, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at covers
      exact .tagged none _ (covers _ member).1
  | heap type address object lookup layout children member matched _ children_holds =>
      intro covers
      have whole := covers
      simp only [TypeTable.CoversShape, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, beq_iff_eq] at covers
      obtain ⟨⟨treeLayout, positions⟩, treeMember, same, recurs⟩ := (covers _ member).2
      simp only at same
      subst same
      simp only [TypeTable.Recurs, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_lt, decide_eq_true_eq] at recurs
      refine .heap none address object lookup _ positions treeMember matched (by simp)
        fun objectFields usizeFields scalarBytes payload index field position found => ?_
      have below := matched.index_lt payload found
      have typed := (recurs index position).resolve_left (Nat.not_le.mpr below)
      exact children_holds payload typed found whole

/-- A value of a type that covers a fields shape has it. -/
theorem TypeTable.Holds.fields {table : TypeTable} {heap : CertiLean.Runtime.Heap}
    {type : Nat} {value : CertiLean.Runtime.Value}
    {positions : List (Nat × List ConstructorLayout)} (holds : table.Holds heap type value)
    (covers : table.CoversShape type (.fields positions) = true) :
    (ObjectShape.fields positions).Holds heap value := by
  simp only [TypeTable.CoversShape, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, List.any_eq_true,
    beq_iff_eq] at covers
  cases holds with
  | tagged _ layout _ member => exact .fieldsTagged positions _ (covers _ member).1
  | heap _ address object lookup layout children member matched fields =>
      refine .fieldsHeap positions address object lookup
        fun objectFields usizeFields scalarBytes payload index fieldLayouts field found read => ?_
      have below := matched.index_lt payload read
      obtain ⟨⟨childIndex, child⟩, childMember, same, within⟩ :=
        ((covers _ member).2 (index, fieldLayouts) (by
          obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
          simp)).resolve_left
          (Nat.not_le.mpr below)
      simp only at same
      subst same
      exact (fields payload childMember read).constructor within

/-- A value of a type of a table whose tags are below `UInt32.size` (`TypeTable.Tagged`) is a
value of `TypedHolds` at that type. -/
theorem TypeTable.Holds.typed {table : TypeTable} {heap : CertiLean.Runtime.Heap}
    {type : Nat} {value : CertiLean.Runtime.Value} (holds : table.Holds heap type value)
    (tagged : table.Tagged = true) : TypedHolds heap table type value := by
  induction holds with
  | tagged type layout children member =>
      refine .tagged type layout.tag ?_
      simp only [TypeTable.Tagged, List.all_eq_true, decide_eq_true_eq] at tagged
      simp only [TypeTable.entries] at member
      cases found : table[type]? with
      | none => rw [found] at member; cases member
      | some entries =>
          rw [found] at member
          exact tagged entries (List.mem_of_getElem? found) _ member
  | heap type address object lookup layout children member matched _ next =>
      exact .heap type address object lookup layout children member matched next

/-- **A value of a type has every shape that the type covers** (`TypeTable.CoversShape`), in
every heap. -/
theorem TypeTable.Holds.shape {table : TypeTable} {heap : CertiLean.Runtime.Heap}
    {type : Nat} {value : CertiLean.Runtime.Value} {shape : ObjectShape}
    (holds : table.Holds heap type value) (covers : table.CoversShape type shape = true) :
    shape.Holds heap value := by
  match shape, covers with
  | .live, covers =>
      simp only [TypeTable.CoversShape, List.all_eq_true, decide_eq_true_eq] at covers
      cases holds with
      | tagged _ layout _ member =>
          exact .liveTagged _ (Nat.lt_trans (covers _ member) uint32Size_lt_smallNatBound)
      | heap _ address object lookup => exact .liveHeap address object lookup
  | .constructor _, covers => exact holds.constructor covers
  | .tree _ _, covers => exact .tree _ _ _ (holds.tree covers)
  | .fields _, covers => exact holds.fields covers
  | .treeAt _ none, covers => exact .treeAt _ _ _ (holds.treeAt covers)
  | .typed _ _, covers =>
      simp only [TypeTable.CoversShape, Bool.and_eq_true, decide_eq_true_eq] at covers
      obtain ⟨⟨rfl, rfl⟩, tagged⟩ := covers
      exact .typed _ _ _ (holds.typed tagged)

/-- A table context: for a local, the index of its type in a type table, when the claim gives it
one. -/
abbrev TableContext := FVarId → Option Nat

/-- `ParametersOfTypes table types heap parameters arguments`: the argument at each position of a
parameter to which `types` gives a type index is a value of that type of `table` in `heap`
(`TypeTable.Holds`). Extra parameters or arguments impose nothing. -/
def ParametersOfTypes (table : TypeTable) (types : TableContext)
    (heap : CertiLean.Runtime.Heap) (parameters : List (Param .impure))
    (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ ⦃index : Nat⦄ ⦃parameter : Param .impure⦄ ⦃argument : CertiLean.Runtime.Value⦄,
    parameters[index]? = some parameter →
    arguments[index]? = some argument → ∀ type, types parameter.fvarId = some type →
      table.Holds heap type argument

/-- `table.Covers types shapes parameters`: every parameter of `parameters` to which `shapes` gives
a shape has a type index in `types` that covers it (`TypeTable.CoversShape`). -/
def TypeTable.Covers (table : TypeTable) (types : TableContext) (shapes : ShapeContext)
    (parameters : List (Param .impure)) : Bool :=
  parameters.all fun parameter =>
    match shapes parameter.fvarId, types parameter.fvarId with
    | none, _ => true
    | some shape, some type => table.CoversShape type shape
    | some _, none => false

/-- **Arguments of their types are shaped.** When the type indices `types` cover `shapes` at the
parameters (`TypeTable.Covers`), arguments that are values of the types of their parameters have
the parameter shapes. -/
theorem ParametersOfTypes.shaped {table : TypeTable} {types : TableContext}
    {shapes : ShapeContext} {heap : CertiLean.Runtime.Heap} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      table.Covers types shapes parameters = true →
      ParametersOfTypes table types heap parameters arguments →
      ParametersShaped shapes heap parameters arguments
  | [], arguments, _, _ => by cases arguments <;> trivial
  | _ :: _, [], _, _ => trivial
  | parameter :: parameters, argument :: arguments, covers, typed => by
      simp only [TypeTable.Covers, List.all_cons, Bool.and_eq_true] at covers
      refine ⟨fun shape found => ?_, ParametersOfTypes.shaped covers.2
        fun index parameter' argument' parameterAt argumentAt => typed
          (show (parameter :: parameters)[index + 1]? = some parameter' from parameterAt)
          (show (argument :: arguments)[index + 1]? = some argument' from argumentAt)⟩
      have first := covers.1
      rw [found] at first
      cases known : types parameter.fvarId with
      | none => rw [known] at first; cases first
      | some type =>
          rw [known] at first
          exact (typed (show (parameter :: parameters)[0]? = some parameter from rfl)
            (show (argument :: arguments)[0]? = some argument from rfl) type known).shape first

end CertiLean.Simulation.Concrete.Heap
