/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Unrebase
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Source.ClaimExternal

/-!
# Lean source → C correctness from the refinement of a closed call

A refinement of source calls (`CallsRefine`, compiler IR → C refinement) gives, for each typed source call of a
name, a `ClightCallRun` of the Clight function of that name: from every caller state related to
the source state, the call runs back to the caller with a value related to the source result.
This module turns such a refinement into total correctness (`TotalCorrect`) at Clight, over
`clightMemorySystem` (outcome: the returned value and the final memory):

* `ClightCallRun.returning`: a `ClightCallRun` from a related call state returns, at every call
  continuation, a value related to the source result to the call continuation, in a memory related
  to the final source state;
* `ClosedCallClaim`: for each represented input, a source call of the name, entered from the
  Clight call (`CallSource.Enters`), that is a typed call of the call relation, and whose results
  read back as the specification's value (`CallSource.ReadsBack`);
* `totalCorrect_of_callRuns`: from a closed set of Clight functions with functional external
  calls, and for each represented input a source call entered from the Clight call, with a
  `ClightCallRun` of the function, whose results read back as the specification's value, total correctness
  over `clightMemorySystem`;
* `totalCorrect_of_closedCall`: from `CallsRefine` for a call relation, a function of the
  name, a closed set of Clight functions with functional external calls, and a `ClosedCallClaim`,
  total correctness over `clightMemorySystem`; `totalCorrect_of_closedCall_values` is the form over
  `clightSystem` for outputs on the returned value. At the runtime of generated programs
  `GeneratedRuntime base program' ids`, the calls of the payload external functions
  (`GeneratedRuntime.Payload`) are functional when `base` has no transition for a payload
  (`GeneratedRuntime.ExcludesOn`, `GeneratedRuntime.externalsFunctional`).

`CallsRefine` is the first conclusion of `lower_refines` and the conclusion of
`callsRefine_closeCalls`; the theorems here take it as a hypothesis and depend on no other part of
these theorems. The first four hold for every runtime interface.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- **A `ClightCallRun` returns at every call continuation.** From a memory related to the
source state `state` in `allocation` avoiding the valid blocks `reserved`, and argument values
related to `arguments` and fixed by the casts to the parameter types of `function`, the call of
`function` with a call continuation `continuation` runs to the return of a value related to
`result` to `continuation.callContinuation`, in a memory that keeps the `reserved` blocks and is
related to `finalState` in a world extending `allocation`, and `result` satisfies
`resultTyped`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.returning
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    (call : continuation.IsCall) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues continuation memory) traces
        (.returning resultValue continuation.callContinuation finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one relation valid
      related casted
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  refine ⟨resultValue, finalMemory, finalAllocation, before, ?_, extension, frame, final,
    valueRelated, typed⟩
  rw [ClightSemantics.Continuation.callContinuation_of_isCall call]
  exact returned.rebase call

/-- The data of a source call: the caller blocks `reserved` that the call keeps, the world
`allocation` at the call, the source arguments, the source states before and after the call and
the source result. -/
structure CallSource where
  /-- The caller blocks that the call keeps. -/
  reserved : Block → Prop
  /-- The world at the call. -/
  allocation : BlockAllocation
  /-- The source arguments. -/
  arguments : List CertiLean.Runtime.Value
  /-- The source state at the call. -/
  state : CertiLean.Runtime.State
  /-- The source state after the call. -/
  finalState : CertiLean.Runtime.State
  /-- The source result. -/
  result : CertiLean.Runtime.Value

/-- The source call `s` is entered from the Clight call `x` of `function`: the memory of `x` is
related to `s.state` in `s.allocation` avoiding `s.reserved`, the `s.reserved` blocks are valid in
it, and the argument values of `x` are related to `s.arguments` in `s.allocation` and fixed by the
casts to the parameter types of `function`. -/
structure CallSource.Enters (s : CallSource) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function) (x : ClightCall program runtime) : Prop where
  /-- The memory of the call is related to the source state. -/
  relation : AllocationStateRelation projectionIds s.reserved s.allocation s.state x.memory
  /-- The kept blocks are valid in the memory of the call. -/
  valid : ∀ block, s.reserved block → x.memory.validBlock block
  /-- The argument values are related to the source arguments. -/
  related : s.allocation.ArgumentsRelation s.arguments x.arguments
  /-- The argument values are fixed by the casts to the parameter types. -/
  casted :
    ArgumentsCasted program runtime x.memory (function.parameters.map Prod.snd) x.arguments

/-- The results of the source call `s` read back as `b` at the Clight call `x`: every returned
value related to `s.result` in a world extending `s.allocation`, in a final memory that keeps the
`s.reserved` blocks of the memory of `x` and is related to `s.finalState` in that world, is an
outcome that `O` relates to `b`. -/
def CallSource.ReadsBack (s : CallSource) {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} (projectionIds : ProjectionHeaderClight.Identifiers)
    {B : Type} (O : Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State))
    (x : ClightCall program runtime) (b : B) : Prop :=
  ∀ (finalAllocation : BlockAllocation) (resultValue : Value) (finalMemory : Memory.State),
    s.allocation.Extends finalAllocation →
    x.memory.PreservesReservedBlocks s.reserved finalMemory →
    AllocationStateRelation projectionIds s.reserved finalAllocation s.finalState finalMemory →
    finalAllocation.ValueRelation s.result resultValue →
    O.Rep x b (resultValue, finalMemory)

/-- **The source side of a closed-call claim.** For every input `a` represented by the Clight call
`x` of `function`, some source call is entered from `x` (`CallSource.Enters`), is a typed call of
`name` in the call relation `calls` of the module `P` (`typedCalls`), and reads back as `f a`
(`CallSource.ReadsBack`). -/
structure ClosedCallClaim (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (name : Name) (function : Clight.Function) {A B : Type}
    (I : Inputs A (ClightCall program runtime))
    (O : Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State)) (f : A → B) :
    Prop where
  /-- Each represented input has a source call entered from its Clight call, made by `calls`,
  that reads back as the specification's value. -/
  source : ∀ a x, I.Rep a x → ∃ s : CallSource,
    s.Enters program runtime projectionIds function x ∧
      typedCalls P calls name s.arguments s.state s.finalState s.result ∧
      s.ReadsBack projectionIds O x (f a)

/-- **Lean source → C correctness from call runs.** Let the set `S` of Clight functions be closed under calls
into itself and into the external functions of `E` (`ClightSemantics.ExternalCallsClosed`) with
functional external calls, and `function` be in `S`. If for every input `a` represented by the
Clight call `x` some source call `s` is entered from `x` (`CallSource.Enters`), has a
`ClightCallRun` of `function`, and reads back as `f a` (`CallSource.ReadsBack`), then every
execution of `clightMemorySystem` from a represented call with a call continuation ends, and every
outcome (returned value and final memory) at which it ends represents `f a`. `stop` says that `I`
does not depend on the continuation. -/
theorem totalCorrect_of_callRuns {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {O : Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State)} {f : A → B}
    (runs : ∀ a x, I.Rep a x → ∃ (s : CallSource) (resultTyped : CertiLean.Runtime.Value → Prop),
      s.Enters program runtime projectionIds function x ∧
        ClightCallRun program runtime projectionIds function resultTyped s.arguments s.state
          s.finalState s.result ∧
        s.ReadsBack projectionIds O x (f a)) :
    TotalCorrect (clightMemorySystem program runtime function) (I.atCalls stop) O f := by
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed functional
      hfunction hx.2) ?_
  rintro a x ⟨hx, hk⟩
  obtain ⟨s, _, entry, run, readBack⟩ := runs a x hx
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      valueRelated, -⟩ :=
    run s.reserved s.allocation x.memory x.arguments function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one entry.relation
      entry.valid entry.related entry.casted
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨(resultValue, finalMemory),
    clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) hfunction
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    readBack finalAllocation resultValue finalMemory extension frame final valueRelated⟩

/-- **Lean source → C correctness from the refinement of a closed call.** Let the typed calls of
`calls` for the module `P` refine over `functions` (`CallsRefine`, for example the closed calls
of `lower_refines` or `callsRefine_closeCalls`), `functions` map `name` to `function`, the set
`S` of Clight functions be closed under calls into itself and into the external functions of `E`
(`ClightSemantics.ExternalCallsClosed`) with functional external calls, and `function` be in
`S`. If every represented input has a source call of `name` entered from its Clight call that
reads back as `f a` (`ClosedCallClaim`), then every execution of `clightMemorySystem` from a
represented call with a call continuation ends, and every outcome (returned value and final
memory) at which it ends represents `f a`. `stop` says that `I` does not depend on the
continuation. -/
theorem totalCorrect_of_closedCall {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefine program runtime projectionIds P functions calls)
    {name : Name} {function : Clight.Function} (mapped : functions name = some function)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {O : Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State)} {f : A → B}
    (claim : ClosedCallClaim program runtime projectionIds P calls name function I O f) :
    TotalCorrect (clightMemorySystem program runtime function) (I.atCalls stop) O f :=
  totalCorrect_of_callRuns closed functional hfunction stop fun a x hx =>
    let ⟨s, entry, call, readBack⟩ := claim.source a x hx
    ⟨s, _, entry, (refines name s.arguments s.state s.finalState s.result call function mapped).2,
      readBack⟩

/-- **For outputs on the returned value.** `totalCorrect_of_closedCall` for the outputs `O`
on the returned value, pulled back along `Prod.fst`, through `clightSystem_projection`: every
execution of `clightSystem` from a represented call with a call continuation ends, and every
value at which it ends represents `f a`. -/
theorem totalCorrect_of_closedCall_values {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefine program runtime projectionIds P functions calls)
    {name : Name} {function : Clight.Function} (mapped : functions name = some function)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {O : Outputs (ClightCall program runtime) B Concrete.Value} {f : A → B}
    (claim :
      ClosedCallClaim program runtime projectionIds P calls name function I (O.comap Prod.fst)
        f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop) O f :=
  (clightSystem_projection program runtime function).totalCorrect
    (totalCorrect_of_closedCall refines mapped closed functional hfunction stop claim)

end CertiLean.Source.Claim
