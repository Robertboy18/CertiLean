/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.ScalarRow
public import CertiLean.Simulation.Concrete.Leaf

/-!
# The refinement of a generated C function from one source state

`RefinesFrom program function primitives sourceState code arguments` is the statement of the closed
theorems of the recorded examples (`FlipLoop.execution_closed`, `ShiftLoop.execution_closed`, and
`EmptyByte.execution` for each primitive set): one primitive set, one source state and one list of
scalar arguments, and for every runtime interface, every choice of the projection-helper
identifiers, every memory and continuation and every source execution of `code` from `sourceState`,
the call of the Clight function `function` on the Clight values of the arguments in the concrete
model `clightModel program runtime` takes Clight steps to a state related to the same source result
by `ResultRelation`. `EndToEnd.Refines` quantifies in the same way over every primitive set of a
contract and every list of arguments of the parameter types, from the entry state of the parameters.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The Clight function `function` of `program` refines the impure LCNF body `code` from the source
state `sourceState` under the primitive set `primitives`, on the scalar arguments `arguments`:
for every runtime interface, every choice of projection-helper identifiers, every memory and
continuation, and every source execution of `code` from `sourceState`, the call of `function`
on the Clight values of `arguments` in `clightModel program runtime` takes Clight steps to a state
related to the same source result by `ResultRelation` with the return continuation
`continuation.callContinuation`.
-/
def RefinesFrom (program : CheckedProgram) (function : Clight.Function)
    (primitives : CertiLean.Runtime.Primitives) (sourceState : CertiLean.Runtime.State)
    (code : Code .impure) (arguments : List CertiLean.Runtime.Scalar) : Prop :=
  ∀ (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)},
    Exec (CertiLean.Runtime.model primitives) JoinEnv.empty sourceState code sourceResult →
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) (arguments.map scalarValue) continuation initialMemory)
          traces targetState ∧
        ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState

end CertiLean.EndToEnd
