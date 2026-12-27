/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Typed
public import CertiLean.Simulation.Concrete.Body.FieldShaped
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall

/-!
# The typed claims of the shaped route with parameter claims

The claims of the shaped route on a field of a parameter (`FieldShapedCallRefines`) and on a body
with scalar and `size_t` field reads (`ScalarShapedCallRefinesWith`) take the premise
`ParametersShaped shapes` beside the parameter claims `ParametersClaimed claims`. This module
states them from the typing of the arguments (`ParametersRepresent`, see `TypedModuleCallRefines`)
in place of `ParametersShaped` and proves them from those claims, for every program:

* `FieldTypedCallRefines` and `ScalarTypedCallRefinesWith`: the claims of
  `FieldShapedCallRefines` and `ScalarShapedCallRefinesWith` with `ParametersRepresent types` in
  place of `ParametersShaped shapes`;
* `FieldShapedCallRefines.typed` and `ScalarShapedCallRefinesWith.typed` prove them from those
  claims under `TypeContext.Covers` (`ParametersRepresent.shaped`).

Proof scope: (1) under `ParametersClaimed` of the entry (and, for `ScalarTypedCallRefinesWith`, the
caller memory of `ScalarCallReady`), at a type context that gives every parameter with a shape the
layouts of all the constructors of its inductive type.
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
`FieldTypedCallRefines program runtime projectionIds primitives types claims function declaration
code`: `FieldShapedCallRefines` with `ParametersRepresent types` in place of `ParametersShaped`:
every run of `code` from the binding of typed arguments whose arguments at the parameters to which
`types` gives layouts are values of constructors of those layouts and that meet the parameter
claims of `claims`, in the model of the closed calls of `[declaration]` over `primitives`, gives a
`ClightCallRun` of `function` (compiler IR → C refinement, refinement).
-/
def FieldTypedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (types : TypeContext)
    (claims : ClaimContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersRepresent types state.heap declaration.params.toList arguments →
    ParametersClaimed claims state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

/--
`ScalarTypedCallRefinesWith program runtime projectionIds primitives types claims counted P
function declaration code`: `ScalarShapedCallRefinesWith` with `ParametersRepresent types` in
place of `ParametersShaped`: as `FieldTypedCallRefines`, in the model of the closed calls of the
module `P`, giving a `ReadyCallRun` of `function` at `ScalarCallReady counted`.
-/
def ScalarTypedCallRefinesWith
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (types : TypeContext)
    (claims : ClaimContext)
    (counted : Bool)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersRepresent types state.heap declaration.params.toList arguments →
    ParametersClaimed claims state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ReadyCallRun program runtime projectionIds (ScalarCallReady counted) function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- **The typed claim from the claim of the shaped route on a field of a parameter**, for every
program, runtime interface, shape context and claim context: when the type context `types` covers
`shapes` at the parameters of `declaration` (`TypeContext.Covers`), `FieldShapedCallRefines`
gives `FieldTypedCallRefines` (`ParametersRepresent.shaped`). -/
theorem FieldShapedCallRefines.typed {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {claims : ClaimContext} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} (types : TypeContext)
    (covers : types.Covers shapes declaration.params.toList = true)
    (refines : FieldShapedCallRefines program runtime projectionIds primitives shapes claims
      function declaration code) :
    FieldTypedCallRefines program runtime projectionIds primitives types claims function
      declaration code :=
  fun arguments state entryState bodyState result typed represent claimed bound execution =>
    refines arguments state entryState bodyState result typed (represent.shaped covers) claimed
      bound execution

/-- **The typed claim from the claim of the shaped route on scalar field reads**: as
`FieldShapedCallRefines.typed`, for `ScalarShapedCallRefinesWith` (and so for
`ScalarShapedCallRefines`, its instance at `counted = false`) and `ScalarTypedCallRefinesWith`. -/
theorem ScalarShapedCallRefinesWith.typed {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {claims : ClaimContext}
    {counted : Bool} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} (types : TypeContext)
    (covers : types.Covers shapes declaration.params.toList = true)
    (refines : ScalarShapedCallRefinesWith program runtime projectionIds primitives shapes claims
      counted P function declaration code) :
    ScalarTypedCallRefinesWith program runtime projectionIds primitives types claims counted P
      function declaration code :=
  fun arguments state entryState bodyState result typed represent claimed bound execution =>
    refines arguments state entryState bodyState result typed (represent.shaped covers) claimed
      bound execution

end CertiLean.CompCert.V318.Concrete.Runtime
