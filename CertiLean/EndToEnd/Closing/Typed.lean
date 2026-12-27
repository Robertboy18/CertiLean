/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped.Module
public import CertiLean.Source.Claim.Represent

/-!
# The typed claim of the shaped route: arguments that are values of their types

The claim of the shaped route (`ShapedCallRefines`, `ShapedModuleCallRefines`) takes the premise
`ParametersShaped shapes`: each argument has the shape that the shape context claims for its
parameter. The shape `ObjectShape.constructor layouts` is a structural approximation of a value
of an inductive type: any tagged payload below `UInt32.size`, or an object of the heap that
matches one of `layouts`. This module states the claim from the typing of the arguments instead
and proves it from the shaped one, for every program:

* `ConstructorLayout.Represents layout heap value`: `value` is a value of a constructor of the
  layout `layout` as Lean's code generator builds it: `lean_box(tag)` (the tagged payload
  `layout.tag`) when the layout has no field, otherwise the address of an object of `heap` that
  matches `layout`;
* `ConstructorLayout.Represents.holds`: such a value has the shape `ObjectShape.constructor
  layouts` for every list `layouts` that contains `layout`, when the tag of `layout` is below
  `UInt32.size` (one proof for every layout); `Source.Claim.Represent.layout` is the same relation
  as a representation of the elements of a type `B` by the layouts of their constructors, and
  `Source.Claim.Represent.layout_represents` gives the premise of `ParametersRepresent` from it;
* `TypeContext`: the layouts of all the constructors of the inductive type of a parameter;
  `ParametersRepresent types heap parameters arguments`: position by position, the argument of
  each parameter to which `types` gives layouts is a value of a constructor of one of them;
* `TypeContext.Covers types shapes parameters`: a Boolean check that every parameter to which
  `shapes` gives a shape has a constructor shape whose layouts contain every layout that `types`
  gives it, each with a tag below `UInt32.size`; `ParametersRepresent.shaped`: under it, typed
  arguments are shaped;
* `TypedModuleCallRefines`: the claim of `ShapedModuleCallRefines` with `ParametersRepresent
  types` in place of `ParametersShaped shapes`; `ShapedModuleCallRefines.typed` and
  `ShapedCallRefines.typed` prove it from the shaped claims under `TypeContext.Covers`.

A tagged payload of `UInt32.size` or more never reaches the constructor shape: the representation
gives a tagged value only as the tag of a layout without fields, and `TypeContext.Covers` checks
that tag. Proof scope: (1) at a type context that gives every parameter with a shape the layouts
of all the constructors of its inductive type, which is the typing of the arguments.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF

/-- `layout.Represents heap value`: `value` is a value of a constructor of the layout `layout` in
`heap`: the tagged payload `layout.tag` (`lean_box(tag)`) when the layout has no object field, no
machine-word scalar field and no scalar byte, or the address of an object of `heap` that matches
`layout`. Lean's code generator builds the first for a layout without fields and the second for
every other layout; the relation is wider than that: its second disjunct has no condition on the
fields, so it also admits an allocated object of a layout without fields. -/
def ConstructorLayout.Represents (layout : ConstructorLayout) (heap : CertiLean.Runtime.Heap)
    (value : CertiLean.Runtime.Value) : Prop :=
  (layout.objectFields = 0 ∧ layout.usizeFields = 0 ∧ layout.scalarBytes = 0 ∧
      value = .tagged layout.tag) ∨
    ∃ address object, value = .heap address ∧ heap address = some object ∧ layout.Matches object

/-- **A value of a constructor has the constructor shape of every list of layouts that contains
its layout**, when the tag of the layout is below `UInt32.size`: the tagged payload of a layout
without fields is a tagged payload below `UInt32.size`, and an object that matches the layout
matches a member of the list. -/
theorem ConstructorLayout.Represents.holds {layout : ConstructorLayout}
    {heap : CertiLean.Runtime.Heap} {value : CertiLean.Runtime.Value}
    (represents : layout.Represents heap value) {layouts : List ConstructorLayout}
    (member : layout ∈ layouts) (fits : layout.tag < UInt32.size) :
    (ObjectShape.constructor layouts).Holds heap value := by
  rcases represents with ⟨-, -, -, rfl⟩ | ⟨address, object, rfl, lookup, matched⟩
  · exact .constructorTagged layouts layout.tag fits
  · exact .constructorHeap layouts address object lookup layout member matched

/-- A type context: for a local, the layouts of all the constructors of its inductive type, when
the claim gives it some. -/
abbrev TypeContext := FVarId → Option (List ConstructorLayout)

/-- `ParametersRepresent types heap parameters arguments`: position by position, the argument of
each parameter to which `types` gives layouts is a value of a constructor of one of them in `heap`
(`ConstructorLayout.Represents`). Extra parameters or arguments impose nothing. -/
def ParametersRepresent (types : TypeContext) (heap : CertiLean.Runtime.Heap) :
    List (Param .impure) → List CertiLean.Runtime.Value → Prop
  | parameter :: parameters, argument :: arguments =>
      (∀ layouts, types parameter.fvarId = some layouts →
        ∃ layout ∈ layouts, layout.Represents heap argument) ∧
        ParametersRepresent types heap parameters arguments
  | _, _ => True

/-- `TypeContext.CoversShape layouts? shape`: the shape `shape` of a parameter follows from its
type layouts `layouts?`: there is no shape, or it is the constructor shape of layouts `claimed`
and every type layout is a member of `claimed` with a tag below `UInt32.size`. -/
def TypeContext.CoversShape (layouts? : Option (List ConstructorLayout)) :
    Option ObjectShape → Bool
  | none => true
  | some (.constructor claimed) =>
      match layouts? with
      | some layouts => layouts.all fun layout =>
          claimed.contains layout && decide (layout.tag < UInt32.size)
      | none => false
  | some _ => false

/-- `types.Covers shapes parameters`: `TypeContext.CoversShape` at every parameter of
`parameters`, between its layouts in `types` and its shape in `shapes`. -/
def TypeContext.Covers (types : TypeContext) (shapes : ShapeContext)
    (parameters : List (Param .impure)) : Bool :=
  parameters.all fun parameter =>
    TypeContext.CoversShape (types parameter.fvarId) (shapes parameter.fvarId)

/-- A value of a constructor of one of the type layouts `layouts?` has every shape that those
layouts cover (`TypeContext.CoversShape`). -/
theorem TypeContext.CoversShape.shaped {layouts? : Option (List ConstructorLayout)}
    {shape : Option ObjectShape} {heap : CertiLean.Runtime.Heap}
    {value : CertiLean.Runtime.Value} (covers : TypeContext.CoversShape layouts? shape = true)
    (typed : ∀ layouts, layouts? = some layouts →
      ∃ layout ∈ layouts, layout.Represents heap value) :
    Shaped heap shape value := by
  intro required same
  subst same
  cases required
  case constructor claimed =>
    cases layouts? with
    | none => simp [TypeContext.CoversShape] at covers
    | some layouts =>
        obtain ⟨layout, member, represents⟩ := typed layouts rfl
        simp only [TypeContext.CoversShape, List.all_eq_true, Bool.and_eq_true,
          List.contains_iff_mem, decide_eq_true_eq] at covers
        obtain ⟨claimedMember, fits⟩ := covers layout member
        exact represents.holds claimedMember fits
  all_goals simp [TypeContext.CoversShape] at covers

/-- **Typed arguments are shaped.** When `types` covers `shapes` at the parameters
(`TypeContext.Covers`), arguments whose values are values of constructors of the type layouts of
their parameters have the parameter shapes. -/
theorem ParametersRepresent.shaped {types : TypeContext} {shapes : ShapeContext}
    {heap : CertiLean.Runtime.Heap} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      types.Covers shapes parameters = true →
      ParametersRepresent types heap parameters arguments →
      ParametersShaped shapes heap parameters arguments
  | [], arguments, _, _ => by cases arguments <;> trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, covers, ⟨typed, rest⟩ => by
      simp only [TypeContext.Covers, List.all_cons, Bool.and_eq_true] at covers
      exact ⟨TypeContext.CoversShape.shaped covers.1 typed,
        ParametersRepresent.shaped covers.2 rest⟩

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.Source.Claim

open CertiLean.Simulation.Concrete.Heap

/-- The elements of `B` as the values of the constructor layouts `layoutOf b`
(`ConstructorLayout.Represents`): `lean_box(tag)` for a layout without fields, otherwise an object
of the heap that matches the layout. At the layouts of the constructors of an inductive type
(`ConstructorLayout.ofInfo`), it is the representation of its values that Lean's code generator
builds, up to the contents of their fields. -/
def Represent.layout {B : Type} (layoutOf : B → ConstructorLayout) : Represent B where
  holds s b v := (layoutOf b).Represents s.heap v

/-- A value that represents an element of `B` by layouts, all of which are members of `layouts`,
is a value of a constructor of one of `layouts`: the premise of `ParametersRepresent` at a
parameter with the type layouts `layouts`. -/
theorem Represent.layout_represents {B : Type} {layoutOf : B → ConstructorLayout}
    {s : CertiLean.Runtime.State} {b : B} {v : CertiLean.Runtime.Value}
    (holds : (Represent.layout layoutOf).holds s b v) {layouts : List ConstructorLayout}
    (members : ∀ b, layoutOf b ∈ layouts) :
    ∃ layout ∈ layouts, layout.Represents s.heap v :=
  ⟨layoutOf b, members b, holds⟩

end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
`TypedModuleCallRefines program runtime projectionIds primitives types P function declaration
code`: for every list of arguments `arguments` with the generated types of the parameters of
`declaration` whose arguments at the parameters to which `types` gives layouts are values of
constructors of those layouts in the heap of a source state `state` (`ParametersRepresent`), every
binding `entryState` of the parameters to `arguments` in the frame `Source.Model.enter state` and
every run of `code` from `entryState` to `result` in `bodyState`, both in the model of the closed
calls of the module `P` over `primitives`, give a `ClightCallRun` of `function` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`. It is `ShapedModuleCallRefines` with `ParametersRepresent types` in place of
`ParametersShaped`; at the layouts of all the constructors of the inductive types of the
parameters its premises are the typing of the arguments (compiler IR → C refinement).
-/
def TypedModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (types : TypeContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersRepresent types state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

/-- **The typed claim from the shaped claim of a module**, for every program, runtime interface,
module and shape context: when the type context `types` covers `shapes` at the parameters of
`declaration` (`TypeContext.Covers`), `ShapedModuleCallRefines` gives `TypedModuleCallRefines`
(`ParametersRepresent.shaped`). -/
theorem ShapedModuleCallRefines.typed {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} (types : TypeContext)
    (covers : types.Covers shapes declaration.params.toList = true)
    (refines : ShapedModuleCallRefines program runtime projectionIds primitives shapes P function
      declaration code) :
    TypedModuleCallRefines program runtime projectionIds primitives types P function declaration
      code :=
  fun arguments state entryState bodyState result typed represent bound execution =>
    refines arguments state entryState bodyState result typed (represent.shaped covers) bound
      execution

/-- **The typed claim from the shaped claim of one declaration**: `ShapedModuleCallRefines.typed`
at the module `[declaration]`, of which `ShapedCallRefines` is the shaped claim. -/
theorem ShapedCallRefines.typed {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (types : TypeContext)
    (covers : types.Covers shapes declaration.params.toList = true)
    (refines : ShapedCallRefines program runtime projectionIds primitives shapes function
      declaration code) :
    TypedModuleCallRefines program runtime projectionIds primitives types [declaration] function
      declaration code :=
  ShapedModuleCallRefines.typed (P := [declaration]) types covers refines

end CertiLean.CompCert.V318.Concrete.Runtime
