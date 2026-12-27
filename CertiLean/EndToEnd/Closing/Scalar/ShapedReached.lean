/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.StaticsReached
public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShapedModule

/-!
# The counted scalar shaped claims at memories reached from an initial world with statics

`CountedScalarShapedCallRefines` and `CountedScalarShapedModuleCallRefines`
(`Simulation/Concrete/Body/Counted/ScalarShapedCall.lean`, `ScalarShapedModule.lean`: the
counted shaped bodies with scalar or `size_t` field reads) conclude a
`CountedClightCallReturnAt` at headroom 0 from every caller memory that is related to the source
state, has its counts (`CountsReady 0`) and relates the scalar areas of the constructor objects of
the source heap (`ScalarHeapReady`). At every memory reached from an initial world with statics by
emitted closure placements, constructor objects and stores into the reserved blocks
(`ClosureStaticReached`) the relation and the counts hold (`CountedClightCallReturnAt.staticReached`
at the room `1 + 0 < 2 ^ 31`), so only `ScalarHeapReady` stays a premise on the memory:

* `CountedScalarShapedStaticReachedAt`: the claim of the module form from every such memory;
* `CountedScalarShapedModuleCallRefines.staticReached` and its one-line corollary
  `CountedScalarShapedCallRefines.staticReached` (the module `[declaration]`).

Both hold for every program, runtime, projection identifiers, primitives, shape context, module,
function and body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ParametersShaped)

/--
`CountedScalarShapedStaticReachedAt program runtime projectionIds primitives shapes P function
declaration code`: `CountedScalarShapedModuleCallRefines` from the memories reached from an initial
world with statics. For every list of arguments `arguments` with the generated types of the
parameters of `declaration` and the parameter shapes `shapes` claims, in the heap of a source state
`state`, every binding `entryState` of the parameters to `arguments` in the frame
`Source.Model.enter state` and every run of `code` from `entryState` to `result` in `bodyState`,
both in the model of the closed calls of `P` over `primitives`, give a
`CountedClightCallReturnReached` of `function` to headroom `0` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`: from every reached memory with `ScalarHeapReady` at `state`, with no premise on
its counts, its relation to `state` or the validity of its reserved blocks.
-/
def CountedScalarShapedStaticReachedAt
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (shapes : ShapeContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value)
    (state entryState bodyState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturnReached
      (fun _ allocation memory => ScalarHeapReady allocation state memory) program runtime
      projectionIds function (GeneratedValueType · declaration.type) 0 arguments state
      (Source.Model.leave state bodyState) result

/-- **The counted scalar shaped module claim at memories reached from a world with statics.**
Every `CountedScalarShapedModuleCallRefines` gives `CountedScalarShapedStaticReachedAt`
(`CountedClightCallReturnAt.staticReached` at headroom 0). For every program, runtime, projection
identifiers, primitives, shape context, module, function and body. -/
theorem CountedScalarShapedModuleCallRefines.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : CountedScalarShapedModuleCallRefines program runtime projectionIds primitives shapes
      P function declaration code) :
    CountedScalarShapedStaticReachedAt program runtime projectionIds primitives shapes P function
      declaration code :=
  fun arguments state entryState bodyState result typed shaped bound exec =>
    (refines arguments state entryState bodyState result typed shaped bound exec).staticReached
      (by decide)

/-- **The counted scalar shaped claim at memories reached from a world with statics**:
`CountedScalarShapedModuleCallRefines.staticReached` at the module `[declaration]`. -/
theorem CountedScalarShapedCallRefines.staticReached {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : CountedScalarShapedCallRefines program runtime projectionIds primitives shapes
      function declaration code) :
    CountedScalarShapedStaticReachedAt program runtime projectionIds primitives shapes
      [declaration] function declaration code :=
  CountedScalarShapedModuleCallRefines.staticReached (P := [declaration]) refines

end CertiLean.CompCert.V318.Concrete.Runtime
