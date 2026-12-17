/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Kernel
import CertiLean.Tactic.Axioms

/-!
# A once cell whose initializer reads another once cell

`twice x` adds `x` to `(pickC true).val + (pickC true).val`. Lean's compiler extracts two closed
terms of `UInt32`: `twice._closed_0`, the call `pickC true`, and `twice._closed_1`, the sum of two
reads of `_closed_0`. The C file reads `_closed_1` through `lean_uint32_once` in `twice`, and the
initializer of `_closed_1` reads `_closed_0` through `lean_uint32_once` again: a nested once cell.

`certilean twice` states `OnceNested.twice.certified.refines_initial_nested`
(`Once.addNestedInitialClaim`), the cold claim of `twice` from the initial memory of the program
at the runtime of depth 2, in which both cells are cold, with no premise left: the initializer of
`_closed_0` by the call route, that of `_closed_1` by `Closing.Input.CalleeEntryReady.onceInitRuns`
at depth 1 (its source run by tactics), and `twice` by `onceInitialRefinesAt`. Applied to the
source run of `twice x` (`top_run`) it gives `twice_returns`: from that memory the call of the
Clight function of `twice` returns a word related to `twice x`; on this path the initializer of
`_closed_1` runs and itself runs the initializer of `_closed_0`.

This is the client of the recursive composition with a nonempty inner table: the initializer of
`_closed_1` reads the one cell of `_closed_0`, so `onceInitRuns` builds its premise at depth 1
from the depth-0 premise of `_closed_0`, and `onceInitialRefinesAt` gives the depth-2 claim from
the initial memory. Every obligation is discharged in the generated proof: the source run of the
initializer of `_closed_1` by tactics, the shape of the bodies by `Eq.refl`, and the distinctness
of the two cells (`ownApart`) by `decide`, with `apart` trivial for one read
(`List.pairwise_singleton`); the theorems cover tables kept apart only.

Claim level: one example, two cells of `lean_uint32_once`; the claim is stated by certify for
every function whose body starts with one scalar once read whose chain of initializers ends at
one that the call route takes, each other a chain of calls. An initializer that branches stays
outside (`guarded`: certify states its claim under the warm cells only).
-/

namespace OnceNested

/-- `'a'` at `true`, `'b'` at `false`; not inlined, so `pickC true` stays a call. -/
@[noinline] def pickC (b : Bool) : Char := if b then 'a' else 'b'

/-- `x` plus twice the word of `pickC true`: two closed terms, the second reading the first. -/
def twice (x : UInt32) : UInt32 := x + ((pickC true).val + (pickC true).val)

end OnceNested

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceNested.twice

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd CertiLean.EmitC

namespace OnceNested

/-- The parameter of `twice`: `x`, a `UInt32`. -/
theorem top_params :
    twice.certified.nested.input.declaration.params.toList =
      [{ fvarId := uniqFVarId 8, binderName := .num `x 8, type := .const ``UInt32 [],
         borrow := false }] := by
  kernel_rfl

/-- The generated body of `twice`: the read of `_closed_1`, the sum `x + _closed_1`
(`UInt32.add`) and its return. -/
theorem top_code :
    twice.certified.nested.input.code =
      .let ⟨uniqFVarId 9, .num `_x 9, .const ``UInt32 [], .fap `OnceNested.twice._closed_1 #[]⟩
        (.let ⟨uniqFVarId 10, .num `_x 10, .const ``UInt32 [],
            .fap ``UInt32.add #[.fvar (uniqFVarId 8), .fvar (uniqFVarId 9)]⟩
          (.return (uniqFVarId 10))) := by
  kernel_rfl

/-- The cell of `_closed_1` holds the double word in the table of `twice`. -/
theorem top_stored :
    (OnceStatics.mk [twice.certified.nested.read.entry] twice.certified.nested.value).stored
        `OnceNested.twice._closed_1 =
      some (.scalar (.uint32 ((pickC true).val + (pickC true).val))) := by
  kernel_rfl

/-- `UInt32.add` has no cell in the table of `twice`. -/
theorem top_add_other :
    (OnceStatics.mk [twice.certified.nested.read.entry] twice.certified.nested.value).stored
      ``UInt32.add = none := by
  kernel_rfl

/-- The word `x` has the generated type of the parameter of `twice`. -/
theorem top_typed (x : UInt32) :
    ParametersTyped twice.certified.nested.input.declaration.params.toList
      [.scalar (.uint32 x)] := by
  rw [top_params]
  exact .cons (.scalar _) .nil

/-- **The source run of `twice x`** from every source state: the parameter is bound to `x`, the
body reads the warm cell of `_closed_1` and returns `twice x`. -/
theorem top_run (x : UInt32) (state : CertiLean.Runtime.State) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells
            (OnceStatics.mk [twice.certified.nested.read.entry]
              twice.certified.nested.value).stored).closeCalls
            [twice.certified.nested.input.declaration]))
        twice.certified.nested.input.declaration.params.toList [.scalar (.uint32 x)]
        (Source.Model.enter state) = some entryState ∧
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells
            (OnceStatics.mk [twice.certified.nested.read.entry]
              twice.certified.nested.value).stored).closeCalls
            [twice.certified.nested.input.declaration]))
        .empty entryState twice.certified.nested.input.code
        (.returned (.scalar (.uint32 (twice x))) bodyState) := by
  rw [top_params, top_code]
  let word := (pickC true).val + (pickC true).val
  let entered := (Source.Model.enter state).write (uniqFVarId 8) (.scalar (.uint32 x))
  let read := entered.write (uniqFVarId 9) (.scalar (.uint32 word))
  refine ⟨entered, read.write (uniqFVarId 10) (.scalar (.uint32 (x + word))), rfl, ?_⟩
  exact .letStep (.fullApply .nil (Source.closedCall_prim
      (CertiLean.Runtime.Primitives.withWarmCells_read_scalar top_stored)))
    (.letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
        (Source.closedCall_prim (CertiLean.Runtime.Primitives.withWarmCells_of_call
          top_add_other (Source.Model.Prim.row rfl))))
      (.return rfl))

/-- **`twice x` returns from the initial memory, both cells cold.** The program has an initial
memory from which, for every caller frame, the call of the Clight function of `twice` with the
word of `x` runs, at the runtime of depth 2, back to the caller with a word related to
`twice x`: certify's claim `twice.certified.refines_initial_nested` at the source run `top_run`,
with no cell of the caller world filled. -/
theorem twice_returns (x : UInt32) :
    ∃ memory, Global.initialMemory twice.certified.nested.input.program.input = some memory ∧
      ∀ (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel twice.certified.nested.input.program
            (onceColdDispatcherAt twice.certified.nested.input.program 2)))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel twice.certified.nested.input.program
            (onceColdDispatcherAt twice.certified.nested.input.program 2)))
        (continuation : ClightSemantics.Continuation
          (clightModel twice.certified.nested.input.program
            (onceColdDispatcherAt twice.certified.nested.input.program 2)))
        (temporary : Clight.Ident),
        ∃ (resultValue : Value) (finalMemory : Memory.State) (finalAllocation : BlockAllocation),
          ∃ traces,
          ClightSemantics.Steps
              (clightModel twice.certified.nested.input.program
                (onceColdDispatcherAt twice.certified.nested.input.program 2))
              (Laws.Clight1FunctionEntry twice.certified.nested.input.program
                (onceColdDispatcherAt twice.certified.nested.input.program 2))
            (.calling (.internal twice.certified.nested.input.function) [scalarValue (.uint32 x)]
              (.call (some temporary) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set temporary resultValue) finalMemory) ∧
          finalAllocation.ValueRelation (.scalar (.uint32 (twice x))) resultValue := by
  obtain ⟨memory, initialized, reserved, allocation, valid, -, -, ⟨state, related⟩, cold, claim⟩ :=
    twice.certified.refines_initial_nested
  refine ⟨memory, initialized, ?_⟩
  intro caller callerLocals callerTemps continuation temporary
  obtain ⟨entryState, bodyState, bound, execution⟩ := top_run x state
  obtain ⟨_, ready⟩ := twice.certified.nested.ready.toCalleeEntryReady.parametersReady
    (Closing.Input.nonvoid_of_nonvoidCheck (by kernel_rfl))
  have arguments := Source.Claim.argumentsRelation_immediates allocation
    [.scalar (.uint32 x)] (by simp [Source.Claim.Immediate.Fits])
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, -, -, valueRelated, -⟩ :=
    claim [.scalar (.uint32 x)] state entryState _ bodyState (top_typed x) bound execution
      reserved allocation memory (fun _ => none) [scalarValue (.uint32 x)] caller callerLocals
      callerTemps continuation temporary related valid cold (fun _ _ none => nomatch none)
      arguments (argumentsCasted_of_calleeParametersReady ready (top_typed x) arguments)
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, valueRelated⟩

end OnceNested

/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms OnceNested.twice.certified.refines_initial_nested OnceNested.top_run
  OnceNested.twice_returns

namespace OnceNested

/-- The reads of the cell of `pickC true` sit under a case in the initializer of the cell that
`guarded` reads. -/
def guarded (x : UInt32) : UInt32 :=
  x + (if (pickC true).val > 100 then (pickC true).val + 3 else (pickC true).val * 2)

end OnceNested

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceNested.guarded

/- Outside the route: the initializer of the cell that `guarded` reads branches, so certify
states the claim of `guarded` under the warm cells (`refines`) and no claim with no premise. -/
run_cmd do
  let env ← Lean.getEnv
  unless env.contains `OnceNested.guarded.certified.refines do
    Lean.throwError "no claim of guarded"
  if env.contains `OnceNested.guarded.certified.refines_initial_nested ||
      env.contains `OnceNested.guarded.certified.refines_initial_closed then
    Lean.throwError "a claim with no premise for guarded"
