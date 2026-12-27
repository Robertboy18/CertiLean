/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Wrapper
public import CertiLean.EndToEnd.Closing.Typed

/-!
# The typed claims of the counted shaped route

The claims of the counted shaped route (`CountedShapedCallRefines` of one declaration,
`CountedShapedModuleCallRefines` of a module) take the premise `ParametersShaped shapes`, as the
claims of the shaped route do. This module states them from the typing of the arguments
(`ParametersRepresent`, see `TypedModuleCallRefines`) instead and proves them from the counted
shaped claims, for every program:

* `CountedTypedCallRefines` and `CountedTypedModuleCallRefines`: the claims of
  `CountedShapedCallRefines` and `CountedShapedModuleCallRefines` with `ParametersRepresent types`
  in place of `ParametersShaped shapes`;
* `CountedShapedCallRefines.typed` and `CountedShapedModuleCallRefines.typed` prove them from the
  counted shaped claims under `TypeContext.Covers` (`ParametersRepresent.shaped`).

Proof scope: (1) under `CountsReady` of the entry (the counted run starts from a caller memory
with `CountsReady 0`) at a type context that gives every parameter with a shape the layouts of
all the constructors of its inductive type.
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
`CountedTypedCallRefines program runtime projectionIds primitives types function declaration
code`: `CountedShapedCallRefines` with `ParametersRepresent types` in place of
`ParametersShaped`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration` whose arguments at the parameters to which `types` gives layouts are
values of constructors of those layouts in the heap of a source state `state`, every binding
`entryState` of the parameters to `arguments` in the frame `Source.Model.enter state` and every
run of `code` from `entryState` to `result` in `bodyState`, both in the model of the closed calls
of `[declaration]` over `primitives`, give a `CountedClightCallRun` of `function` at headroom `0`
from `state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`.
-/
def CountedTypedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (types : TypeContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersRepresent types state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0 arguments state
      (Source.Model.leave state bodyState) result

/--
`CountedTypedModuleCallRefines program runtime projectionIds primitives types P function
declaration code`: `CountedShapedModuleCallRefines` with `ParametersRepresent types` in place of
`ParametersShaped`: as `CountedTypedCallRefines`, in the model of the closed calls of the module
`P`, from the arguments of the parameters that are not void (`nonvoidEntries`).
-/
def CountedTypedModuleCallRefines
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
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **The typed counted claim from the counted shaped claim of one declaration**, for every
program, runtime interface and shape context: when the type context `types` covers `shapes` at the
parameters of `declaration` (`TypeContext.Covers`), `CountedShapedCallRefines` gives
`CountedTypedCallRefines` (`ParametersRepresent.shaped`). -/
theorem CountedShapedCallRefines.typed {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (types : TypeContext)
    (covers : types.Covers shapes declaration.params.toList = true)
    (refines : CountedShapedCallRefines program runtime projectionIds primitives shapes function
      declaration code) :
    CountedTypedCallRefines program runtime projectionIds primitives types function declaration
      code :=
  fun arguments state entryState bodyState result typed represent bound execution =>
    refines arguments state entryState bodyState result typed (represent.shaped covers) bound
      execution

/-- **The typed counted claim from the counted shaped claim of a module**: as
`CountedShapedCallRefines.typed`, for `CountedShapedModuleCallRefines` and
`CountedTypedModuleCallRefines`. -/
theorem CountedShapedModuleCallRefines.typed {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (types : TypeContext) (covers : types.Covers shapes declaration.params.toList = true)
    (refines : CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P
      function declaration code) :
    CountedTypedModuleCallRefines program runtime projectionIds primitives types P function
      declaration code :=
  fun arguments state entryState bodyState result typed represent bound execution =>
    refines arguments state entryState bodyState result typed (represent.shaped covers) bound
      execution

end CertiLean.CompCert.V318.Concrete.Runtime
