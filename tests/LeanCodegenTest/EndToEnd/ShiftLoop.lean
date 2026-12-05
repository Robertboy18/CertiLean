/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ShiftLoop.Execution
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the closed theorem of `shiftLoop`

`shiftLoop b x y` calls itself once on `false`, `y` and `y` when `b` is `true`, and returns `x`.
Its generated C function assigns `b = _x_4` and `x = y`, leaves `y` unchanged, and jumps back to
`_start` instead of calling itself. `execution_closed` at the fixed runtime `dispatcher checked`
relates the call of that function to every source execution of the body under the closed calls of
the module; `returns` at that runtime reads off the returned byte. The examples
instantiate them at concrete bytes, instantiate the generic self tail recursion
`SelfTailFunction.closedRecursive` at `shiftLoop`, and check their axioms. The last example is
the statement of the retired `casesReady`.
-/

namespace LeanCodegenTest.EndToEnd.ShiftLoop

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
open LeanCodegen.EndToEnd.ShiftLoop

/-- The source run of the body on `true`, `7` and `9` makes the closed self call and returns `9`;
the call of the generated C function on `1`, `7` and `9` takes Clight1 steps to a state related
to that result. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ finalState entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) [.int 1, .int 7, .int 9] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          projectionIds continuation.callContinuation entryLocals rootAllocation
          (.returned (.scalar (.uint8 9)) finalState) targetState := by
  have result : shiftLoop true 7 9 = 9 := by simp [shiftLoop]
  obtain ⟨finalState, sourceRun⟩ := sourceExecution true 7 9
  rw [result] at sourceRun
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    execution_closed true 7 9 (dispatcher checked) projectionIds initialMemory continuation
      sourceRun
  exact ⟨finalState, entryLocals, rootAllocation, traces, targetState, steps, related⟩

/-- On `true`, `7` and `9` the function jumps back to `_start` once and returns `9`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 1, .int 7, .int 9] continuation
          initialMemory)
        traces (.returning (.int 9) continuation.callContinuation finalMemory) := by
  have result : shiftLoop true 7 9 = 9 := by simp [shiftLoop]
  have run := returns true 7 9 (dispatcher checked) initialMemory continuation
  rw [result] at run
  exact run

/-- On `false`, `200` and `1` the function returns `200` without jumping. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 200, .int 1] continuation
          initialMemory)
        traces (.returning (.int 200) continuation.callContinuation finalMemory) := by
  have result : shiftLoop false 200 1 = 200 := by simp [shiftLoop]
  have run := returns false 200 1 (dispatcher checked) initialMemory continuation
  rw [result] at run
  exact run

/-- The generic self tail recursion at `shiftLoop`: its body is a located recursive simulation
over the closed module `[declaration]` in every continuation. -/
example (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked (dispatcher checked)))
    (rootAllocation : BlockAllocation)
    (sourceResult : ExecResult (LeanCodegen.Runtime.model closedPrimitives)) :
    LocatedRecursive checked (dispatcher checked) closedPrimitives projectionIds directContext
      lowered continuation continuation targetLocals rootAllocation JoinEnv.empty sourceResult code
      [] :=
  (selfTailFunction (dispatcher checked)).closedRecursive

/-- The statement of the retired `casesReady`: `codeReady` proves this
premise in place by `cases_ready` (`cases_code_ready`). The `cases` on `b` has one alternative for
each constructor of `Bool`. -/
example :
    CasesReady globals
      (.mk ``UInt8 uint8 (uniqFVarId 1)
        ⟨[.ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 2)),
          .ctorAlt (constructor ``Bool.true 1) trueArm]⟩) := by
  cases_ready [globals, constructor]

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sourceExecution returns execution_closed

end LeanCodegenTest.EndToEnd.ShiftLoop
