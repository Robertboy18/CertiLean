/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Callee
import CertiLean.Simulation.Concrete.Body.Counted
import CertiLean.EndToEnd.CallChain.Mid

/-!
# Tests of the lowering theorem of a module

`lower_refines` on the module `chainDeclarations` of `EndToEnd.CallChain`: `leaf` boxes its
`UInt8` parameter and returns `Option.some` of the box, and `mid` returns `leaf x`. Each is a
`ReadyCallee` over the top-half primitives with the partial applications at the arities of the
module (`EndToEnd.CallChain.leafReadyCallee`, `midReadyCallee`): its generated callee, the function map
`EndToEnd.CallChain.functions` and the certificate of its body (`leafReady`, `midReady`, one
kernel evaluation of the body validator each). The module names no modeled extern
(`Source.Model.Prim.eq_none`), so `lower_refines` gives `CallsRefine` for the closed calls of
the module (`chain_callsRefine`) and the `ClightCallRun` of `mid`'s lowered function for every run
of its body in the closed model
(`mid_clightCallRun`). `lower_entryCountedCallRun` gives the `EntryCountedCallRun` of `mid`'s
lowered function at headroom `0` from `mid`'s certificate as a `CountedBodyReady` body without
reference-count instructions (`mid_entryCountedCallRun`), and
`lower_entryCountedCallRun_of_arguments` the same from every caller state and argument list of
the parameter type (`mid_entryCountedCallRun_of_arguments`). `lower_countedCallRun` adds the
counts after the return for runs whose final heap holds only constructors with room for the final
headroom (`mid_countedCallRun`).
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.CallChain
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Body.Module

/-- **The closed calls of `[leaf, mid]` refine.** `lower_refines` with `chainReadyCallees`: the
typed calls of the model `closeCalls chainDeclarations Source.Model.prims` are `ClightCallRun`s of
the lowered functions of `leaf` and `mid`. -/
theorem chain_callsRefine {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds) :
    CallsRefine checked runtime projectionIds chainDeclarations functions
      (Source.Model.prims.closeCalls chainDeclarations).call :=
  (lower_refines checked_input (chainReadyCallees boxing constructor)
    (fun _ _ _ _ _ primitive => Source.Model.Prim.eq_none (by decide +kernel) primitive)).1

/-- **A run of `mid`'s body is a run of its lowered function.** `lower_refines` with
`chainReadyCallees`: every run of `mid`'s body in the closed model, entered with an argument of
the parameter type, is a `ClightCallRun` of `midLowered.function`. -/
theorem mid_clightCallRun {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {arguments : List CertiLean.Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped midDeclaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations))
        midDeclaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations)) .empty
        entryState midCode (.returned result bodyState)) :
    ClightCallRun checked runtime projectionIds midLowered.function
      (GeneratedValueType · midDeclaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  (lower_refines checked_input (chainReadyCallees boxing constructor)
    (fun _ _ _ _ _ primitive => Source.Model.Prim.eq_none (by decide +kernel) primitive)).2
    midDeclaration (by simp) midCode
    midValue_eq midLowered.function (by rw [midDeclaration_name]; simp [functions]) arguments
    state entryState result bodyState typed bound execution

/-- **A counted run of `mid`'s body.** `lower_entryCountedCallRun` with `chainReadyCallees` and
`mid`'s certificate as a `CountedBodyReady` body without reference-count instructions
(`.ready midReady` at headroom `0`): every run of `mid`'s body in the closed model, entered with an
argument of the parameter type at a source state with the shapes `shapes` and counts above
`floor`, is an `EntryCountedCallRun` of `midLowered.function` at headroom `0`. -/
theorem mid_entryCountedCallRun {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {shapes : ShapeContext} {floor : FVarId → Nat}
    {arguments : List CertiLean.Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped midDeclaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations))
        midDeclaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (entryShapes : HeapInvariant shapes entryState)
    (entryAbove : CountsAbove floor entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations)) .empty
        entryState midCode (.returned result bodyState)) :
    EntryCountedCallRun checked runtime projectionIds midLowered.function
      (GeneratedValueType · midDeclaration.type) 0 arguments state
      (Source.Model.leave state bodyState) result :=
  lower_entryCountedCallRun checked_input (chainReadyCallees boxing constructor)
    (outside_of_eq_none (chainReadyCallees boxing constructor) fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (midCallee runtime) rfl
    (.ready (headroom := 0) midReady) typed bound entryShapes entryAbove execution

/-- No shape claims: every argument list has the parameter shapes of the empty shape context. -/
theorem parametersShaped_none (heap : CertiLean.Runtime.Heap) :
    ∀ (parameters : List (Param .impure)) (arguments : List CertiLean.Runtime.Value),
      ParametersShaped (fun _ => none) heap parameters arguments
  | _ :: parameters, _ :: arguments =>
      ⟨Shaped.none _ _, parametersShaped_none heap parameters arguments⟩
  | [], _ => trivial
  | _ :: _, [] => trivial

/-- **A counted call of `mid` from the caller's side.** `lower_entryCountedCallRun_of_arguments`
with `chainReadyCallees` and `mid`'s certificate as a `CountedBodyReady` body at headroom `0`, the
empty shape context and the zero floor: for every caller state whose objects lie below `next` and
every argument list of the parameter type, the parameters bind, and every run of `mid`'s body in
the closed model from the entry is an `EntryCountedCallRun` of `midLowered.function`. The shape
and floor premises are discharged by `parametersShaped_none` and `ParametersAbove.zero`. -/
theorem mid_entryCountedCallRun_of_arguments {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {arguments : List CertiLean.Runtime.Value} {state : Runtime.State}
    (typed : ParametersTyped midDeclaration.params.toList arguments)
    (below : state.HeapBelowNext) :
    ∃ entryState,
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations))
          midDeclaration.params.toList arguments (Source.Model.enter state) = some entryState ∧
        ∀ {bodyState : Runtime.State} {result : CertiLean.Runtime.Value},
          Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations))
              .empty entryState midCode (.returned result bodyState) →
            EntryCountedCallRun checked runtime projectionIds midLowered.function
              (GeneratedValueType · midDeclaration.type) 0 arguments state
              (Source.Model.leave state bodyState) result :=
  lower_entryCountedCallRun_of_arguments checked_input (chainReadyCallees boxing constructor)
    (outside_of_eq_none (chainReadyCallees boxing constructor) fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (midCallee runtime) rfl
    (.ready (headroom := 0) (floor := fun _ => 0) midReady) typed
    (parametersShaped_none _ _ _) (ParametersAbove.zero _ _ _) below

/-- **A counted run of `mid`'s body with the counts after the return.** `lower_countedCallRun`
with `chainReadyCallees` and `mid`'s certificate at headroom `0`: every run of `mid`'s body in the
closed model, entered as in `mid_entryCountedCallRun`, whose final heap holds only counted
constructors (not `.uncounted`) with counts that have room for increments by `finalHeadroom`, is a `CountedClightCallRun` of
`midLowered.function` from headroom `0` to `finalHeadroom`. -/
theorem mid_countedCallRun {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {shapes : ShapeContext} {floor : FVarId → Nat} {finalHeadroom : Nat}
    {arguments : List CertiLean.Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped midDeclaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations))
        midDeclaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (entryShapes : HeapInvariant shapes entryState)
    (entryAbove : CountsAbove floor entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls chainDeclarations)) .empty
        entryState midCode (.returned result bodyState))
    (constructors :
      ∀ address object, bodyState.heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes) ∧
          object.header.references.IncrementFits finalHeadroom ∧
            object.header.references ≠ .uncounted) :
    CountedClightCallRun checked runtime projectionIds midLowered.function
      (GeneratedValueType · midDeclaration.type) 0 finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  lower_countedCallRun checked_input (chainReadyCallees boxing constructor)
    (outside_of_eq_none (chainReadyCallees boxing constructor) fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (midCallee runtime) rfl
    (.ready (headroom := 0) midReady) typed bound entryShapes entryAbove execution constructors

end CertiLeanTest.Body.Module
