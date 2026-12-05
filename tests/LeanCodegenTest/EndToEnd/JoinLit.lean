/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.JoinLit.Execution
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the closed theorem of `joinLit`

`joinLit b x` binds `y` to `3` or `x` by a `match` on `b` and returns `1` if `y == 0` and `y`
otherwise. Its generated C function declares a join point for the `if` and calls the header's
`lean_uint8_dec_eq`. `execution` at the fixed runtime `dispatcher checked` relates the call of
that function to every source execution of the body; `returns` at that runtime reads off the
returned byte. The examples instantiate them at the concrete primitives and at concrete
bytes and check their axioms.
-/

namespace LeanCodegenTest.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.JoinLit

/-- The source run of the body on `false` and `0` returns `1`; the call of the generated C
function on `0` and `0` takes Clight1 steps to a state related to that result. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ finalState entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) [.int 0, .int 0] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) primitives
          projectionIds continuation.callContinuation entryLocals rootAllocation
          (.returned (.scalar (.uint8 1)) finalState) targetState := by
  obtain ⟨finalState, sourceRun⟩ := sourceExecution false 0
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    execution (dispatcher checked) primitives primitives_call (fun _ _ _ _ literal => literal)
      projectionIds false 0 initialMemory continuation sourceRun
  exact ⟨finalState, entryLocals, rootAllocation, traces, targetState, steps, related⟩

/-- On `true` the function returns `3`, whatever `x` is. -/
example (x : UInt8) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 1, .int x.toUInt32] continuation
          initialMemory)
        traces (.returning (.int 3) continuation.callContinuation finalMemory) :=
  returns true x (dispatcher checked) initialMemory continuation

/-- On `false` and `0` the function returns `1`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 0] continuation initialMemory)
        traces (.returning (.int 1) continuation.callContinuation finalMemory) :=
  returns false 0 (dispatcher checked) initialMemory continuation

/-- On `false` and `200` the function returns `200`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 200] continuation
          initialMemory)
        traces (.returning (.int 200) continuation.callContinuation finalMemory) :=
  returns false 200 (dispatcher checked) initialMemory continuation

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms execution returns sourceExecution bodyCertificate

end LeanCodegenTest.EndToEnd.JoinLit
