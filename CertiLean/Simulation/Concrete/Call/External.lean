/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Module

/-!
# Calls of an external function of the runtime from a generated `let`

In the C file of a module, a function of another module is an `EF_external` declaration, so its
call in a generated `let` is an external call of the runtime: the Clight call steps into the
calling state of the external function, which steps by one external call of the runtime
interface to its return state, which returns to the caller's frame. This file states the
refinement of such a call as `ClightCallRunAt` states it for an internal function, and builds the
target outcome of the `let` from it through `FundefCallRunAt` (in `Call/Module.lean`), the call
run of a function definition, internal or external.

* `ArgumentsCasted.transfer`: the casts of the concrete model read neither the program nor the
  runtime (`Scalar.cast` reads only the pointer validity of its context), so argument values
  fixed by the casts in one concrete model are fixed by them in every other.
* `ExternalCallRunAt good program runtime projectionIds external parameterTypes ...`: the external
  call of `external` refines one source call: from every world, source state and memory related
  as for `ClightCallRunAt` (and satisfying `good`), with argument values related to the source
  arguments and fixed by the casts to `parameterTypes`, the runtime interface has an external call
  of `external` whose result is related to the source result in a memory related to the final
  source state, in a world that extends the caller's and keeps the reserved blocks.
* `ExternalCallRunAt.fundefCallRunAt`: such an external call is a `FundefCallRunAt` of every
  `EF_external` definition of `external` with the parameter types `parameterTypes` (two steps:
  `Step.externalFunction` and `Step.returnState`).

With `LetCallOutcome.nonempty_of_fundefRun_of_avoids` (in `Call/Module.lean`), an
`ExternalCallRunAt` of the callee gives the target outcome of the generated `let` of the call.

Proof scope: simulation lemmas of the concrete model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Values fixed by the casts of the concrete model of `program` over `runtime` are fixed by the
casts of the concrete model of every program over every runtime: `Scalar.cast` reads only the
pointer validity of its context, which reads neither. -/
theorem ArgumentsCasted.transfer {program program' : CheckedProgram}
    {runtime runtime' : Runtime.Interface} {memory : Memory.State} {types : List Clight.CType}
    {values : List Value} (casted : ArgumentsCasted program runtime memory types values) :
    ArgumentsCasted program' runtime' memory types values := by
  induction casted with
  | nil => exact .nil
  | cons cast _ inductionHypothesis => exact .cons cast inductionHypothesis

/--
The external call of `external` with the parameter types `parameterTypes` refines one source
call from `state` with arguments `arguments` that returned `result` in `finalState`, for the
worlds, source states and memories that satisfy `good`: from every world `allocation` and memory
`memory` related to `state` (`AllocationStateRelation`, avoiding a set `reserved` of valid blocks)
and satisfying `good`, and argument values related to `arguments` and fixed by the casts to
`parameterTypes`, the runtime interface has an external call of `external` on those values from
`memory` that returns a value related to `result` in a memory related to `finalState`, in a world
extending `allocation`, keeping the `reserved` blocks and satisfying `good`, and `result`
satisfies `resultTyped`.
-/
def ExternalCallRunAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (external : Clight.ExternalFunction)
    (parameterTypes : List Clight.CType)
    (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    AllocationStateRelation projectionIds reserved allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory parameterTypes argumentValues →
    ∃ trace resultValue finalMemory finalAllocation,
      runtime.externalCall external argumentValues memory trace resultValue finalMemory ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      good finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- **An external call that refines is a call run of its declaration.** An `ExternalCallRunAt
good` of `external` is a `FundefCallRunAt good` of every `EF_external` definition of `external`
with the parameter types `parameterTypes`, every result type and every calling convention: the
calling state steps by the external call of the runtime to the return state
(`Step.externalFunction`), which returns to the caller's frame with the result in the temporary
(`Step.returnState`). -/
theorem ExternalCallRunAt.fundefCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {external : Clight.ExternalFunction}
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      ExternalCallRunAt good program runtime projectionIds external parameterTypes resultTyped
        arguments state finalState result)
    (resultType : Clight.CType) (convention : Clight.CallingConvention) :
    FundefCallRunAt good program runtime projectionIds
      (.external external parameterTypes resultType convention) parameterTypes resultTyped
      arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related goodNow valid argumentsRelated casted
  obtain ⟨trace, resultValue, finalMemory, finalAllocation, call, rest⟩ :=
    run reserved allocation memory argumentValues related goodNow valid argumentsRelated casted
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    .cons (.externalFunction call) (.single .returnState), rest⟩

end CertiLean.CompCert.V318.Concrete.Runtime
