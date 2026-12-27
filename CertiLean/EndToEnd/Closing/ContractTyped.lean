/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.HeaderCountedShaped
public import CertiLean.Simulation.Concrete.Heap.TypeTable

/-!
# The typed claim of the contract shaped route

The claim of the contract shaped route (`HeaderContractShapedCallRefines`, a `ShapedCallRefinesAt`
at every entry world and entry heap) takes the premise `ParametersShaped shapes`: each argument
has the shape that the shape context claims for its parameter, a constructor, tree, `treeAt` or
fields shape. This module restates that premise over a type table (`ParametersOfTypes`,
`TypeTable.Holds`) and proves the restated claim from the shaped claim, for every program:

* `TableCallRefinesAt`: `ShapedCallRefinesAt` with `ParametersOfTypes table types` in place of
  `ParametersShaped shapes`, and `ShapedCallRefinesAt.ofTypes`, its proof from
  `ShapedCallRefinesAt` under `TypeTable.Covers` (`ParametersOfTypes.shaped`);
* `HeaderContractTypedCallRefines` and `HeaderContractShapedCallRefines.typed`: the same at every
  entry world and entry heap of the contract route.

Proof scope: (1) under the entry premise of the contract route (the counts at headroom `0` and the
tie of the big-number ghost), that of the shaped claim. The typed claim is the shaped claim with
its premise restated over a table, not a typing result: `table` and `types` are arbitrary.
Certify's meta code makes them from the inductive types of the parameters with all their
constructors, and no theorem says that the table is the typing of those types, so that it is the
typing is trusted. At the empty table `TypeTable.Covers` holds and `ParametersOfTypes` holds of no
argument, so the claim is vacuous there.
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
`TableCallRefinesAt good program runtime projectionIds primitives table types function declaration
code`: `ShapedCallRefinesAt good` with `ParametersOfTypes table types` in place of
`ParametersShaped`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration` whose arguments at the parameters to which `types` gives a type index
are values of those types of `table` in the heap of a source state `state`, every binding
`entryState` of the parameters to `arguments` in the frame `Source.Model.enter state` and every run
of `code` from `entryState` to `result` in `bodyState`, both in the model of the closed calls of
`[declaration]` over `primitives`, give a `ClightCallRunAt good` of `function` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`.
-/
def TableCallRefinesAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (table : TypeTable) (types : TableContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value)
    (state entryState bodyState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersOfTypes table types state.heap declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt good program runtime projectionIds function
      (GeneratedValueType · declaration.type) arguments state (Source.Model.leave state bodyState)
      result

/-- **The typed claim at an entry premise from the shaped claim at it**, for every entry premise,
program, runtime interface and shape context: when the type indices `types` of `table` cover
`shapes` at the parameters of `declaration` (`TypeTable.Covers`), `ShapedCallRefinesAt good` gives
`TableCallRefinesAt good` (`ParametersOfTypes.shaped`). -/
theorem ShapedCallRefinesAt.ofTypes
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (table : TypeTable) (types : TableContext)
    (covers : table.Covers types shapes declaration.params.toList = true)
    (refines : ShapedCallRefinesAt good program runtime projectionIds primitives shapes function
      declaration code) :
    TableCallRefinesAt good program runtime projectionIds primitives table types function
      declaration code :=
  fun arguments state entryState bodyState result typed ofTypes bound execution =>
    refines arguments state entryState bodyState result typed (ofTypes.shaped covers) bound
      execution

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- `HeaderContractShapedCallRefines` with `ParametersOfTypes table types` in place of
`ParametersShaped shapes`: `TableCallRefinesAt` at the entry premise and the runtime of the
contract route, at every entry world `entry` and entry heap `entryHeap`. -/
def HeaderContractTypedCallRefines (program : CheckedProgram) (table : TypeTable)
    (types : TableContext) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    TableCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims table types
      function declaration code

/-- **The typed claim of the contract shaped route from its shaped claim**, for every program:
when the type indices `types` of `table` cover `shapes` at the parameters of `declaration`
(`TypeTable.Covers`), `HeaderContractShapedCallRefines` gives `HeaderContractTypedCallRefines`
(`ShapedCallRefinesAt.ofTypes` at every entry world and entry heap): the shaped claim with its
premise restated over `table`, by compiler IR → C refinement, not a typing result, and vacuous at the empty
table. -/
theorem HeaderContractShapedCallRefines.typed {program : CheckedProgram} {shapes : ShapeContext}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (table : TypeTable) (types : TableContext)
    (covers : table.Covers types shapes declaration.params.toList = true)
    (refines : HeaderContractShapedCallRefines program shapes function declaration code) :
    HeaderContractTypedCallRefines program table types function declaration code :=
  fun entry entryHeap => (refines entry entryHeap).ofTypes table types covers

end CertiLean.EndToEnd
