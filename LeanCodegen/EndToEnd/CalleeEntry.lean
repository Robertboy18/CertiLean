/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.Simulation.Concrete.SelfTail.Entry

/-!
# The entry of a generated callee with scalar parameters, from the parameter check

A `GeneratedCallee` takes the lexical origins of its parameters as data, and its lowered C
parameters are read off them (`ParameterVariableData.clightParameters`). The origin of
a parameter is determined by the emitter context and the lowering state: its C name and type are
those of the parameter's local emission, and its binding is the one the lowering finds under that
name. So origins of parameters checked by `ParameterReady` read off the checked C parameters,
whichever origins they are (`clightParameters_eq_of_ready`).

* `parameterOrigins` chooses origins from a passing check `parametersReady`, and
  `clightParameters_parameterOrigins` gives their C parameters; `localType_of_parametersReady`
  gives the emitter types of the parameters. With `byValueType_of_parametersReady` and
  `sourceIdentifiersAgree_of_check` they give the parameter fields of a `GeneratedCallee` from
  two checks on the recorded data.
* For scalar arguments of the parameter types, `argumentsCasted_of_parametersReady` fixes their
  Clight values by the casts to the checked C parameter types, `parametersTyped_of_scalars` types
  them, and `argumentsRelation_scalars` relates them to their Clight values in every world.
* `SelfTailFunction.execution_closed_scalars` is the call of a self tail recursive generated
  function on scalar arguments from the empty heap: `SelfTailFunction.execution_closed` with
  these facts.
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- Origins of parameters checked by `ParameterReady` against C parameters read off those C
parameters. -/
theorem clightParameters_eq_of_ready {directContext : Direct.Context}
    {loweringState : ToClight.State} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (ParameterReady directContext loweringState.locals) parameters targets →
      ∀ origins :
        ParameterVariableData
          (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
          parameters,
        origins.clightParameters = targets
  | [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, .cons head tail, .cons origin rest => by
      obtain ⟨row, name, binding, _, _, emitted, lookup, identifier_eq, bindingType, _,
        targetType⟩ := head
      have name_eq : origin.sourceName = name := by
        have emission := origin.localEmission
        rw [emitted] at emission
        injection emission with emission
        injection emission with same
        exact same.symm
      have binding_eq : origin.binding = binding := by
        have found := origin.bindingLookup
        rw [name_eq, lookup] at found
        injection found with same
        exact same.symm
      simp only [ParameterVariableData.clightParameters,
        clightParameters_eq_of_ready tail rest, binding_eq, identifier_eq, bindingType,
        ← targetType]

/-- Origins of the parameters checked by `parametersReady`, chosen; every choice has the checked
C parameters (`clightParameters_parameterOrigins`). -/
noncomputable def parameterOrigins {directContext : Direct.Context}
    {loweringState : ToClight.State} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    (checked : parametersReady directContext loweringState.locals parameters targets = true) :
    ParameterVariableData
      (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
      parameters :=
  Classical.choice (entryOrigins (of_parametersReady checked))

/-- The C parameters of `parameterOrigins` are the checked C parameters. -/
theorem clightParameters_parameterOrigins {directContext : Direct.Context}
    {loweringState : ToClight.State} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    (checked : parametersReady directContext loweringState.locals parameters targets = true) :
    (parameterOrigins checked).clightParameters = targets :=
  clightParameters_eq_of_ready (of_parametersReady checked) _

/-- The emitter context gives each parameter checked by `parametersReady` its type. -/
theorem localType_of_parametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    (checked : parametersReady directContext locals parameters targets = true) :
    ∀ parameter ∈ parameters, directContext.localType parameter.fvarId = some parameter.type :=
  go (of_parametersReady checked)
where
  /-- `localType_of_parametersReady` from the `ParameterReady` facts. -/
  go : ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (ParameterReady directContext locals) parameters targets →
      ∀ parameter ∈ parameters, directContext.localType parameter.fvarId = some parameter.type
    | [], [], .nil, _, member => by simp at member
    | _ :: _, _ :: _, .cons head tail, parameter, member => by
        rcases List.mem_cons.mp member with rfl | member
        · obtain ⟨_, _, _, parameterType, localType, _⟩ := head
          rw [localType, parameterType]
        · exact go tail parameter member

/-! ## Scalar arguments -/

/-- Scalar arguments of the types of parameters checked by `ParameterReady` have Clight values
that the casts to the checked C parameter types fix. -/
theorem argumentsCasted_of_ready {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    (ready : List.Forall₂ (ParameterReady directContext locals) parameters targets)
    {arguments : List LeanCodegen.Runtime.Scalar}
    (typed :
      arguments.map LeanCodegen.Runtime.Scalar.impureType = parameters.map (·.type)) :
    ArgumentsCasted program runtime memory (targets.map Prod.snd)
      (arguments.map scalarValue) :=
  go (canonical_of_parametersReady ready typed)
where
  /-- `argumentsCasted_of_ready` from the canonical values. -/
  go : ∀ {targets : List (Clight.Ident × Clight.CType)} {values : List Value},
      List.Forall₂
          (fun (target : Clight.Ident × Clight.CType) (value : Value) =>
            ∃ chunk, accessMode target.2 = .byValue chunk ∧ Scalar.CanonicalFor target.2 value)
          targets values →
        ArgumentsCasted program runtime memory (targets.map Prod.snd) values
    | [], [], .nil => .nil
    | _ :: _, _ :: _, .cons ⟨_, _, canonical⟩ tail =>
        .cons (Scalar.cast_canonical (Memory.scalarContext program.composites)
          (memory := memory) canonical) (go tail)

/-- `argumentsCasted_of_ready` from a passing check `parametersReady`. -/
theorem argumentsCasted_of_parametersReady {program : CheckedProgram}
    {runtime : Runtime.Interface} {memory : Memory.State} {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    (checked : parametersReady directContext locals parameters targets = true)
    {arguments : List LeanCodegen.Runtime.Scalar}
    (typed :
      arguments.map LeanCodegen.Runtime.Scalar.impureType = parameters.map (·.type)) :
    ArgumentsCasted program runtime memory (targets.map Prod.snd)
      (arguments.map scalarValue) :=
  argumentsCasted_of_ready (of_parametersReady checked) typed

/-- Scalar arguments of the types of the parameters have the parameters' generated types. -/
theorem parametersTyped_of_scalars :
    ∀ {parameters : List (Param .impure)} {arguments : List LeanCodegen.Runtime.Scalar},
      arguments.map LeanCodegen.Runtime.Scalar.impureType = parameters.map (·.type) →
        ParametersTyped parameters (arguments.map .scalar)
  | [], [], _ => .nil
  | [], _ :: _, typed => by simp at typed
  | _ :: _, [], typed => by simp at typed
  | parameter :: _, argument :: _, typed => by
      simp only [List.map_cons, List.cons.injEq] at typed
      obtain ⟨head, tail⟩ := typed
      have generated : GeneratedValueType (.scalar argument) parameter.type := by
        rw [← head]
        exact .scalar argument
      exact .cons generated (parametersTyped_of_scalars tail)

/-- Every world relates scalar arguments to their Clight values. -/
theorem argumentsRelation_scalars (allocation : BlockAllocation) :
    ∀ arguments : List LeanCodegen.Runtime.Scalar,
      allocation.ArgumentsRelation (arguments.map .scalar) (arguments.map scalarValue)
  | [] => .nil
  | argument :: arguments =>
      .cons ⟨valueRelation_scalarValue _ argument, trivial⟩
        (argumentsRelation_scalars allocation arguments)

end LeanCodegen.EndToEnd

/-! ## The call of a self tail recursive function on scalar arguments -/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd

/--
**The call of a self tail recursive generated function on scalar arguments.** Let the parameters
of `f` pass the check `parametersReady` against the C parameters of its Clight function, and
`arguments` be scalars of the parameter types. When `bindParams` binds the parameters to the
arguments in the frame `Source.Model.enter Runtime.State.empty`, giving `entryState`, and the body
runs from `entryState` to `sourceResult` under the closed calls of `[f.callee.declaration]`, the
call of the Clight function on the Clight values of the arguments, from every memory, takes
Clight1 steps to a state related to `sourceResult`.
-/
theorem SelfTailFunction.execution_closed_scalars {program : CheckedProgram}
    {runtime : Runtime.Interface} (f : SelfTailFunction program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checked :
      parametersReady f.callee.directContext f.startState.locals
          f.callee.declaration.params.toList f.callee.lowered.function.parameters =
        true)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (memory : Memory.State) {arguments : List LeanCodegen.Runtime.Scalar}
    (typed :
      arguments.map LeanCodegen.Runtime.Scalar.impureType =
        f.callee.declaration.params.toList.map (·.type))
    {entryState : LeanCodegen.Runtime.State}
    (bound :
      bindParams (LeanCodegen.Runtime.model f.closedPrimitives)
          f.callee.declaration.params.toList (arguments.map .scalar)
          (Source.Model.enter LeanCodegen.Runtime.State.empty) =
        some entryState)
    {sourceResult : ExecResult (LeanCodegen.Runtime.model f.closedPrimitives)}
    (execution :
      Exec (LeanCodegen.Runtime.model f.closedPrimitives) JoinEnv.empty entryState
        f.callee.code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal f.callee.lowered.function) (arguments.map scalarValue)
            continuation memory)
          traces targetState ∧
        ResultRelation program runtime f.closedPrimitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState :=
  f.execution_closed continuation
    (AllocationStateRelation.ofEmptyHeap (reserved := fun _ => False) rfl rfl)
    (argumentsRelation_scalars _ arguments)
    (argumentsCasted_of_parametersReady checked typed) (parametersTyped_of_scalars typed) bound
    execution

end LeanCodegen.CompCert.V318.Concrete.Runtime
