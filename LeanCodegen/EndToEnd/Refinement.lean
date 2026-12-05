/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ScalarRow
import LeanCodegen.EndToEnd.Runtime.IncludesOn
import LeanCodegen.Runtime.Header.Inline.Concrete
import LeanCodegen.Simulation.Concrete.Leaf

/-!
# The refinement statement of a generated C function

`Refines program function parameters code contract` is the statement the
closing theorem (`EndToEnd.Closing`) proves for one emitted declaration with
scalar parameters `parameters` and impure LCNF body `code`: for every runtime
interface, every primitive set satisfying `contract`, every choice of the
projection-helper identifiers, every list of scalar arguments of the
parameters' types, every memory and continuation, and every source execution
of `code` from `entryState parameters arguments`, the call of the Clight
function `function` on the Clight values of the arguments in the concrete
model `clightModel program runtime` takes Clight steps to a state related to
the same source result by `ResultRelation`.

`entryState parameters arguments` is the source state that binds each
parameter to its argument, with the empty heap. `Returns program function
arguments result` says that the call on `arguments` returns the Clight value
of the scalar `result`, from every memory and continuation of every runtime
interface. `Refines.returns` derives it from `Refines` and one source
execution under `literalPrimitives`, the primitive set whose only steps are
the concrete literal, box and unbox steps.

`ReturnsAt program runtime function arguments result` is the same statement at
the one runtime interface `runtime`, a parameter that a theorem may restrict by
a premise (a runtime that meets a contract); `Returns` is `ReturnsAt` at every
runtime interface (`returns_iff_forall_returnsAt`). `ReturnsAt.of_computes` is
the quantifier step from `Runtime.Header.Inline.Computes` (`∀ memory, ∃ final,
… ∧ ∀ continuation, ∃ traces, …`) to `ReturnsAt` (`∀ memory continuation,
∃ traces final, …`), and `Returns.of_computes` its form at every runtime
interface, which the call route of certify applies (`f.codegen.returns`).
`ReturnsAtCalls` is `ReturnsAt` from the call continuations only (`stop` or a caller frame), the
form of level 3 at Clight (`Source.Claim.ReturnsAtCalls.of_totalCorrect`), and at a runtime that
meets the helper contracts (`.of_generatedRuntime`); certify's `f.codegen.returnsAtCalls`.
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The source state at entry: each parameter holds its argument, the heap is empty. -/
def entryState :
    List (Param .impure) → List LeanCodegen.Runtime.Scalar → LeanCodegen.Runtime.State
  | parameter :: parameters, argument :: arguments =>
      (entryState parameters arguments).write parameter.fvarId (.scalar argument)
  | _, _ => .empty

/-- A local read in the entry state is a parameter's argument. -/
theorem entryState_read :
    ∀ {parameters : List (Param .impure)} {arguments : List LeanCodegen.Runtime.Scalar}
      {fvarId : FVarId} {value : LeanCodegen.Runtime.Value},
      (entryState parameters arguments).read fvarId = some value →
      ∃ parameter argument, (parameter, argument) ∈ parameters.zip arguments ∧
        parameter.fvarId = fvarId ∧ value = .scalar argument
  | [], _, _, _, read => by
      simp [entryState, LeanCodegen.Runtime.State.read,
        LeanCodegen.Runtime.State.empty] at read
  | _ :: _, [], _, _, read => by
      simp [entryState, LeanCodegen.Runtime.State.read,
        LeanCodegen.Runtime.State.empty] at read
  | parameter :: parameters, argument :: arguments, fvarId, value, read => by
      simp only [entryState, LeanCodegen.Runtime.State.write,
        LeanCodegen.Runtime.State.read] at read
      split at read
      · next sameName =>
          exact ⟨parameter, argument, List.mem_cons_self ..,
            EmitC.SemanticBridge.fvarId_eq_of_name_eq sameName.symm,
            (Option.some.inj read).symm⟩
      · obtain ⟨other, otherArgument, member, same, rfl⟩ := entryState_read read
        exact ⟨other, otherArgument, List.mem_cons_of_mem _ member, same, rfl⟩

/-- The entry state has the empty heap. -/
theorem entryState_heap :
    ∀ (parameters : List (Param .impure)) (arguments : List LeanCodegen.Runtime.Scalar),
      (entryState parameters arguments).heap = LeanCodegen.Runtime.Heap.empty
  | _ :: parameters, _ :: arguments => entryState_heap parameters arguments
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- The entry state has allocated no object. -/
theorem entryState_next :
    ∀ (parameters : List (Param .impure)) (arguments : List LeanCodegen.Runtime.Scalar),
      (entryState parameters arguments).next = 0
  | _ :: parameters, _ :: arguments => entryState_next parameters arguments
  | [], _ => rfl
  | _ :: _, [] => rfl

/--
The little-endian primitive set whose literal steps are the steps of the
concrete literal relation `LiteralEvaluation RuntimeLimits.lean64`, whose box
and unbox steps are the steps of the concrete relations `BoxEvaluation .little`
and `UnboxEvaluation .little`, and which has no other step.
-/
def literalPrimitives : LeanCodegen.Runtime.Primitives where
  byteOrder := .little
  literal := LeanCodegen.Runtime.LiteralEvaluation RuntimeLimits.lean64
  call _ _ _ _ _ := False
  partialApply _ _ _ _ _ := False
  applyClosure _ _ _ _ _ := False
  reset _ _ _ _ _ := False
  reuse _ _ _ _ _ _ _ := False
  box := LeanCodegen.Runtime.BoxEvaluation .little
  unbox := LeanCodegen.Runtime.UnboxEvaluation .little
  decrement _ _ _ _ _ _ _ := False
  delete _ _ _ := False

/--
The Clight function `function` of `program` refines the impure LCNF body
`code` with scalar parameters `parameters` under the primitive contract
`contract`: for every runtime interface, every primitive set satisfying
`contract`, every choice of projection-helper identifiers, every list of
scalar arguments whose impure types are the parameters' types, every memory
and continuation, and every source execution of `code` from
`entryState parameters arguments`, the call of `function` on the Clight
values of the arguments in `clightModel program runtime` takes Clight steps to
a state related to the same source result by `ResultRelation`
with the return continuation `continuation.callContinuation`.
-/
def Refines (program : CheckedProgram) (function : Clight.Function)
    (parameters : List (Param .impure)) (code : Code .impure)
    (contract : LeanCodegen.Runtime.Primitives → Prop) : Prop :=
  ∀ (runtime : Concrete.Runtime.Interface) (primitives : LeanCodegen.Runtime.Primitives),
    contract primitives →
    ∀ (projectionIds : ProjectionHeaderClight.Identifiers)
      (arguments : List LeanCodegen.Runtime.Scalar),
      arguments.map LeanCodegen.Runtime.Scalar.impureType = parameters.map (·.type) →
    ∀ (initialMemory : Memory.State)
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)),
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
          (entryState parameters arguments) code sourceResult →
      ∃ entryLocals rootAllocation traces targetState,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling (.internal function) (arguments.map scalarValue) continuation
              initialMemory)
            traces targetState ∧
          ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation sourceResult targetState

/--
The call of the Clight function `function` of `program` on the Clight values
of `arguments` returns the Clight value of `result`, from every memory and
continuation of every runtime interface. The returning state carries
`continuation.callContinuation`, the start continuation without its sequence,
loop and switch frames.
-/
def Returns (program : CheckedProgram) (function : Clight.Function)
    (arguments : List LeanCodegen.Runtime.Scalar) (result : LeanCodegen.Runtime.Scalar) :
    Prop :=
  ∀ (runtime : Concrete.Runtime.Interface) (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)),
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) (arguments.map scalarValue) continuation
          initialMemory)
        traces (.returning (scalarValue result) continuation.callContinuation finalMemory)

/--
A refinement whose contract holds for `literalPrimitives` gives `Returns` on
every typed argument list on which the body returns the scalar `result`
under `literalPrimitives`.
-/
theorem Refines.returns
    {program : CheckedProgram} {function : Clight.Function}
    {parameters : List (Param .impure)} {code : Code .impure}
    {contract : LeanCodegen.Runtime.Primitives → Prop}
    (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives)
    {arguments : List LeanCodegen.Runtime.Scalar}
    (typed : arguments.map LeanCodegen.Runtime.Scalar.impureType = parameters.map (·.type))
    {result : LeanCodegen.Runtime.Scalar} {finalState : LeanCodegen.Runtime.State}
    (execution :
      Exec (LeanCodegen.Runtime.model literalPrimitives) JoinEnv.empty
        (entryState parameters arguments) code (.returned (.scalar result) finalState)) :
    Returns program function arguments result := by
  intro runtime initialMemory continuation
  -- `Returns` does not mention the projection-helper identifiers, so any will do.
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    refines runtime literalPrimitives holds
      ⟨.one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one,
        .one, .one, .one, .one, .one, .one, .one, .one, .one, .one⟩
      arguments typed initialMemory continuation _ execution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, _, valueRelated⟩ := related
      have same :=
        valueRelated.representation.target_unique (valueRelation_scalarValue _ result)
      subst same
      exact ⟨traces, finalMemory, steps⟩
  | _ => cases related

/--
The call of the Clight function `function` of `program` on the Clight values of
`arguments` returns the Clight value of `result`, from every memory and
continuation of the one runtime interface `runtime`: `Returns` at `runtime`
(`returns_iff_forall_returnsAt`). The returning state carries
`continuation.callContinuation`. A theorem that proves it for every runtime
interface that meets a contract `C` states `∀ runtime, C runtime → ReturnsAt
program runtime function arguments result`, with `runtime` a parameter and `C`
a premise. The refinement of a row of certify at the dispatcher (level 1 at
`EndToEnd.dispatcher program`, the data runtime layers over the closure layer
over the empty interface) holds at that one fixed runtime interface, so a
`ReturnsAt` from it is at that runtime interface only, not at the runtime
interfaces of a contract.
-/
def ReturnsAt (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (arguments : List LeanCodegen.Runtime.Scalar)
    (result : LeanCodegen.Runtime.Scalar) : Prop :=
  ∀ (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)),
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) (arguments.map scalarValue) continuation
          initialMemory)
        traces (.returning (scalarValue result) continuation.callContinuation finalMemory)

/--
The call of the Clight function `function` of `program` on the Clight values of
`arguments` returns the Clight value of `result`, from every memory and every
call continuation (`stop` or a caller frame,
`ClightSemantics.Continuation.IsCall`) of the one runtime interface `runtime`:
`ReturnsAt` restricted to the continuations of the call states that Clight
executions reach, since a call pushes a caller frame (`ReturnsAt.atCalls`).
It is the form that level 3 at Clight gives (`Source.Claim.clightCallInputs`,
`ReturnsAtCalls.of_totalCorrect`), and the form an entry function needs: its
call of `function` has the continuation of a caller frame
(`entryProgram_runs_atCalls`). It gives `ReturnsAt` at the same runtime
interface (`ReturnsAt.of_atCalls`, EndToEnd/Runtime/ReturnsAt.lean): such a
run is the run from `stop` rebased (`ClightSemantics.Steps.rebase_returning`).
-/
def ReturnsAtCalls (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (arguments : List LeanCodegen.Runtime.Scalar)
    (result : LeanCodegen.Runtime.Scalar) : Prop :=
  ∀ (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)),
    continuation.IsCall →
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) (arguments.map scalarValue) continuation
          initialMemory)
        traces (.returning (scalarValue result) continuation.callContinuation finalMemory)

/-- A call that returns from every continuation returns from every call continuation. -/
theorem ReturnsAt.atCalls {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List LeanCodegen.Runtime.Scalar}
    {result : LeanCodegen.Runtime.Scalar}
    (returns : ReturnsAt program runtime function arguments result) :
    ReturnsAtCalls program runtime function arguments result :=
  fun initialMemory continuation _ => returns initialMemory continuation

/-- `Returns` is `ReturnsAt` at every runtime interface. -/
theorem returns_iff_forall_returnsAt {program : CheckedProgram} {function : Clight.Function}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar} :
    Returns program function arguments result ↔
      ∀ runtime, ReturnsAt program runtime function arguments result :=
  Iff.rfl

/-- **The quantifier step at one runtime interface.** When the call of `function` on the Clight
values of `arguments` `Computes` the Clight value of `result` at `runtime`
(`Runtime.Header.Inline.Computes`: for every memory some final memory, which preserves its
blocks, is reached on every continuation), the call returns it at `runtime` (`ReturnsAt`: for
every memory and continuation some final memory is reached): the final memory of a memory serves
every continuation. The preservation of the blocks is dropped. -/
theorem ReturnsAt.of_computes {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List LeanCodegen.Runtime.Scalar}
    {result : LeanCodegen.Runtime.Scalar}
    (computes : LeanCodegen.Runtime.Header.Inline.Computes program runtime function
      (arguments.map scalarValue) (scalarValue result)) :
    ReturnsAt program runtime function arguments result := by
  intro initialMemory continuation
  obtain ⟨finalMemory, _, run⟩ := computes initialMemory
  obtain ⟨traces, steps⟩ := run continuation
  exact ⟨traces, finalMemory, steps⟩

/-- **The quantifier step at every runtime interface**, the form of the call route of certify:
a call that `Computes` the Clight value of `result` at every runtime interface `Returns` it
(`ReturnsAt.of_computes` at each). The arguments are any scalars: an erased parameter of the
call route takes `.uint64 (taggedWord 0)`, whose Clight value is `lean_box(0)`. -/
theorem Returns.of_computes {program : CheckedProgram} {function : Clight.Function}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    (computes : ∀ runtime, LeanCodegen.Runtime.Header.Inline.Computes program runtime function
      (arguments.map scalarValue) (scalarValue result)) :
    Returns program function arguments result :=
  returns_iff_forall_returnsAt.2 fun _ => .of_computes (computes _)

/--
**A return from the call continuations at the generated runtime over `runtime` is one at `runtime`
when `runtime` meets the helper contracts at the external functions that the call reaches**
(`GeneratedRuntime.IncludesOn E`). When every state that the run of the call from `stop` reaches at
the generated runtime calls no external function outside `E` (`State.ExternalIn E`), that run is a
run at `runtime` (`GeneratedRuntime.Steps.of_includesOn`), and rebased onto a call continuation
(`Steps.rebase`) it is the return from that continuation. Outside `E` the two runtimes may differ.
For every program, runtime, set `E` and function.
-/
theorem ReturnsAtCalls.of_includesOn {program program' : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {E : Clight.ExternalFunction → Prop}
    (includes : GeneratedRuntime.IncludesOn E runtime program' ids) {function : Clight.Function}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    (within :
      ∀ {initialMemory : Memory.State} {traces : List runtime.Trace}
        {state : ClightSemantics.State
          (clightModel program (GeneratedRuntime runtime program' ids))},
        ClightSemantics.Steps (clightModel program (GeneratedRuntime runtime program' ids))
          (Clight1FunctionEntry program (GeneratedRuntime runtime program' ids))
          (.calling (.internal function) (arguments.map scalarValue) .stop initialMemory) traces
          state → state.ExternalIn E)
    (returns :
      ReturnsAtCalls program (GeneratedRuntime runtime program' ids) function arguments result) :
    ReturnsAtCalls program runtime function arguments result := by
  intro initialMemory continuation call
  obtain ⟨traces, finalMemory, steps⟩ := returns initialMemory .stop trivial
  have moved : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      (.calling (.internal function) (arguments.map scalarValue) .stop initialMemory) traces
      (.returning (scalarValue result) .stop finalMemory) :=
    GeneratedRuntime.Steps.of_includesOn includes within steps
  rw [ClightSemantics.Continuation.callContinuation_of_isCall call]
  exact ⟨traces, finalMemory, moved.rebase call⟩

/--
**A return from the call continuations at the generated runtime over `runtime` is one at `runtime`
when `runtime` meets the helper contracts at every external function**
(`GeneratedRuntime.IncludesOn (fun _ => True)`): `of_includesOn` at the set of all external
functions, whose every state is of `ExternalIn` (`State.externalIn_true`). For every program,
runtime and function; the generated runtime over every `base` meets the contracts
(`GeneratedRuntime.IncludesOn.generatedRuntime`).
-/
theorem ReturnsAtCalls.of_generatedRuntime {program program' : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    (includes : GeneratedRuntime.IncludesOn (fun _ => True) runtime program' ids)
    {function : Clight.Function}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    (returns :
      ReturnsAtCalls program (GeneratedRuntime runtime program' ids) function arguments result) :
    ReturnsAtCalls program runtime function arguments result :=
  .of_includesOn includes (fun _ => ClightSemantics.State.externalIn_true _) returns

end LeanCodegen.EndToEnd
