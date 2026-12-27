/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Typed
public import CertiLean.Simulation.Concrete.Heap.TypeTable

/-!
# The table-typed claims of the shaped route

The typed claims of the shaped route (`TypedModuleCallRefines`, `CountedTypedCallRefines`,
`CountedTypedModuleCallRefines`) take the premise `ParametersRepresent types`, which says of each
argument only that it is a value of a constructor of its type: it gives the constructor shapes,
not the tree shapes of a parameter that the body walks down (`TypeContext.CoversShape` declines
them). This module restates the premise of the claims of the shaped route over a type table
instead (`ParametersOfTypes`, `TypeTable.Holds`: a value of an inductive type of the table whose
object fields of the types of the table are values of their types, recursively), which gives
every shape the type covers, the tree shapes among them (`TypeTable.Holds.shape`), and proves the
restated claims from the shaped claims, for every program:

* `TableTypedModuleCallRefines`, `CountedTableTypedCallRefines` and
  `CountedTableTypedModuleCallRefines`: the claims of `ShapedModuleCallRefines`,
  `CountedShapedCallRefines` and `CountedShapedModuleCallRefines` with `ParametersOfTypes table
  types` in place of `ParametersShaped shapes`;
* `ShapedModuleCallRefines.tableTyped`, `ShapedCallRefines.tableTyped`,
  `CountedShapedCallRefines.tableTyped` and `CountedShapedModuleCallRefines.tableTyped` prove them
  from the shaped claims under `TypeTable.Covers` (`ParametersOfTypes.shaped`).

Proof scope: (1), that of the shaped claims they come from, and on the counted forms under
`CountsReady` of the entry. Each is the shaped claim with its premise restated over a table, not
a typing result: `table` and `types` are arbitrary. Certify's meta code makes them from the
inductive types of the parameters, and no theorem says that the table is the typing of those
types, so that it is the typing is trusted. At a table with fewer layouts than the constructors
of a type the premise says more than the typing, and at the empty table `TypeTable.Covers` holds
and `ParametersOfTypes` holds of no argument, so the claim is vacuous there.
-/

@[expose] public section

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
`TableTypedModuleCallRefines program runtime projectionIds primitives table types P function
declaration code`: `ShapedModuleCallRefines` with `ParametersOfTypes table types` in place of
`ParametersShaped`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration` whose arguments at the parameters to which `types` gives a type index
are values of those types of `table` in the heap of a source state `state`, every binding
`entryState` of the parameters to `arguments` in the frame `Source.Model.enter state` and every
run of `code` from `entryState` to `result` in `bodyState`, both in the model of the closed calls
of the module `P` over `primitives`, give a `ClightCallRun` of `function` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`.
-/
def TableTypedModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (table : TypeTable)
    (types : TableContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersOfTypes table types state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

/--
`CountedTableTypedCallRefines program runtime projectionIds primitives table types function
declaration code`: `CountedShapedCallRefines` with `ParametersOfTypes table types` in place of
`ParametersShaped`: as `TableTypedModuleCallRefines` at the module `[declaration]`, with a
`CountedClightCallRun` of `function` at headroom `0`.
-/
def CountedTableTypedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (table : TypeTable)
    (types : TableContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersOfTypes table types state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0 arguments state
      (Source.Model.leave state bodyState) result

/--
`CountedTableTypedModuleCallRefines program runtime projectionIds primitives table types P
function declaration code`: `CountedShapedModuleCallRefines` with `ParametersOfTypes table types`
in place of `ParametersShaped`: as `CountedTableTypedCallRefines`, in the model of the closed calls
of the module `P`, from the arguments of the parameters that are not void (`nonvoidEntries`).
-/
def CountedTableTypedModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (table : TypeTable)
    (types : TableContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersOfTypes table types state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **The table-typed claim from the shaped claim of a module**, for every program, runtime
interface, module and shape context: when the type indices `types` of `table` cover `shapes` at
the parameters of `declaration` (`TypeTable.Covers`), `ShapedModuleCallRefines` gives
`TableTypedModuleCallRefines` (`ParametersOfTypes.shaped`): the shaped claim with its premise
restated over `table`, by compiler IR → C refinement, not a typing result, and vacuous at the empty table. -/
theorem ShapedModuleCallRefines.tableTyped {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (table : TypeTable) (types : TableContext)
    (covers : table.Covers types shapes declaration.params.toList = true)
    (refines : ShapedModuleCallRefines program runtime projectionIds primitives shapes P function
      declaration code) :
    TableTypedModuleCallRefines program runtime projectionIds primitives table types P function
      declaration code :=
  fun arguments state entryState bodyState result typed ofTypes bound execution =>
    refines arguments state entryState bodyState result typed (ofTypes.shaped covers) bound
      execution

/-- **The table-typed claim from the shaped claim of one declaration**:
`ShapedModuleCallRefines.tableTyped` at the module `[declaration]`, of which `ShapedCallRefines`
is the shaped claim. -/
theorem ShapedCallRefines.tableTyped {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (table : TypeTable) (types : TableContext)
    (covers : table.Covers types shapes declaration.params.toList = true)
    (refines : ShapedCallRefines program runtime projectionIds primitives shapes function
      declaration code) :
    TableTypedModuleCallRefines program runtime projectionIds primitives table types
      [declaration] function declaration code :=
  ShapedModuleCallRefines.tableTyped (P := [declaration]) table types covers refines

/-- **The table-typed counted claim from the counted shaped claim of one declaration**, for every
program, runtime interface and shape context, under `TypeTable.Covers`
(`ParametersOfTypes.shaped`): the counted shaped claim with its premise restated over `table`, at
compiler IR → C refinement, not a typing result, and vacuous at the empty table. -/
theorem CountedShapedCallRefines.tableTyped {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} (table : TypeTable) (types : TableContext)
    (covers : table.Covers types shapes declaration.params.toList = true)
    (refines : CountedShapedCallRefines program runtime projectionIds primitives shapes function
      declaration code) :
    CountedTableTypedCallRefines program runtime projectionIds primitives table types function
      declaration code :=
  fun arguments state entryState bodyState result typed ofTypes bound execution =>
    refines arguments state entryState bodyState result typed (ofTypes.shaped covers) bound
      execution

/-- **The table-typed counted claim from the counted shaped claim of a module**: as
`CountedShapedCallRefines.tableTyped`, for `CountedShapedModuleCallRefines` and
`CountedTableTypedModuleCallRefines`. -/
theorem CountedShapedModuleCallRefines.tableTyped {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (table : TypeTable) (types : TableContext)
    (covers : table.Covers types shapes declaration.params.toList = true)
    (refines : CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P
      function declaration code) :
    CountedTableTypedModuleCallRefines program runtime projectionIds primitives table types P
      function declaration code :=
  fun arguments state entryState bodyState result typed ofTypes bound execution =>
    refines arguments state entryState bodyState result typed (ofTypes.shaped covers) bound
      execution

end CertiLean.CompCert.V318.Concrete.Runtime
