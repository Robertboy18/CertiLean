/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.GeneratedClosures
import CertiLean.Tactic.Decide

/-!
# Closure goals of `certified_decide`

The roots of many goals of the toolchain corpus start with a partial application (`pap`) of a
lambda, so that they allocate a closure (`lean_alloc_closure`) before they call it.

* `allocation_unique`: in the Clight model of the dispatcher, the runtime of the total correctness claim of
  `certified_decide`, `lean_alloc_closure(function, 2, 1)` answers from every memory, with the
  fresh block of `closureAllocationMemory`, and every answer from that memory is that one, trace
  included (`EndToEnd.externalsFunctional_dispatcher_closures`,
  `ClosureRuntimeLayer.Includes.allocation`, `exists_closureAllocationMemory`).
* `eq_false_or_eq_true_certified`: the goal `∀ (b : Bool), b = true ∨ b = false` of
  `Bool.eq_false_or_eq_true` (Init/Data/Bool.lean:61, goal 4 of the toolchain corpus), whose root
  starts with `pap` of its lambda: its lowered body allocates a closure of the boxed lambda and
  passes it to the receiver `Bool.instDecidableForallOfDecidablePred._redArg`, which applies it
  twice. `certified_decide` proves it on the closure route (`ClosureRoute.certifyClosure`: the
  theorems `closureComputes` and `total` of the root), within the axioms propext,
  Classical.choice and Quot.sound.
* `eq_false_iff_certified`: the goal `∀ {b : Bool}, b = false ↔ b ≠ true` of `Bool.eq_false_iff`
  (Init/Data/Bool.lean:63, goal 5 of the toolchain corpus), whose root also allocates a closure of
  its boxed lambda; the lowered body of that lambda jumps (`goto`) to a join point label.
  `certified_decide` proves it on the closure route, and the `closureComputes` theorem of the root
  takes the jump with `CallsReturn.goto` (the statements from the label in the body, as
  `findLabel` finds them), within the axioms propext, Classical.choice and Quot.sound.
* `orderingByte_ne_zero_certified`: `orderingByte o ≠ 0` for every `o : Ordering`, where the
  three-way match of `orderingByte` is lowered to a `switch` in the body of the lambda; the
  `closureComputes` theorem of the root runs the case that the switch selects with
  `CallsReturn.switch`, within the same axioms.
* `eq_eq_of_isLE_of_isLE_swap_certified`: the goal
  `∀ {o : Ordering}, o.isLE → o.swap.isLE → o = .eq` of `Ordering.eq_eq_of_isLE_of_isLE_swap`
  (Init/Data/Ord/Basic.lean:205, goal 131 of the toolchain corpus), whose lambda decides
  `o = .eq` by the C function `l_instDecidableEqOrdering`: it compares the constructor indices
  with `lean_nat_dec_eq`, whose comparison calls the external `lean_is_scalar`, and drops them
  with the external `lean_dec`. The code of the closure runs at the quiet dispatcher
  (`Concrete.Runtime.Interface.quiet`), and the `closureComputes` theorem of the root takes these
  calls with `CallsReturn.external`, within the same axioms.
* `and_right_comm_certified`: the goal `∀ (x y z : Bool), (x && y && z) = (x && z && y)` of
  `Bool.and_right_comm` (Init/Data/Bool.lean:102, goal 17 of the toolchain corpus), whose root
  allocates a closure of its boxed lambda on no fixed argument, and the code of that closure and
  the code of the closure it allocates in turn allocate closures on one and on two fixed arguments
  (`lean_alloc_closure(function, 2, 1)` and `lean_alloc_closure(function, 3, 2)`), which the
  receiver applies, shared and then exclusive. `certified_decide` proves it on the closure route,
  and the `closureComputes` theorem of the root takes these applications with
  `CallsReturnOwned.applySharedFixedAt` and `CallsReturnOwned.applyExclusiveFixedAt`, within the
  same axioms.
* `applyOne_unique`: in the Clight model of `ClosureApplicationRuntimeLayer.extend program
  (dispatcher program)`, two answers of `lean_apply_1(closure, argument)` from the same memory
  agree, trace included, when the callees of `lean_apply_1` are in a set closed under calls
  (`EndToEnd.externalsFunctional_applyDispatcher`), whether the closure is exclusive or shared.
* `apply_unique`: the same for `lean_apply_n(closure, applied…)` at every fixed arity.
* `scalarIncrements`: the increments of the fixed arguments of a shared closure skip tagged
  scalars, so on two scalar arguments they leave memory unchanged, and that is their only answer
  (`ClosureApplicationRuntimeLayer.FixedIncrements.functional`).
-/

namespace CertiLean.Tactic.DecideTests.Closures

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- In the Clight model of the dispatcher, `lean_alloc_closure(function, 2, 1)` answers from every
memory with the fresh block of `closureAllocationMemory`, and every answer from that memory is
that one, trace included. -/
theorem allocation_unique (program' program : CheckedProgram) (memory : Memory.State)
    (function : Value) :
    ∃ finalMemory,
      (clightModel program' (dispatcher program)).externalCall
          (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
          [function, constructorNaturalValue 2, constructorNaturalValue 1] memory
          (dispatcher program).emptyTrace (.pointer memory.nextBlock Offset.zero) finalMemory ∧
        ∀ {trace result finalMemory'},
          (clightModel program' (dispatcher program)).externalCall
              (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
              [function, constructorNaturalValue 2, constructorNaturalValue 1] memory
              trace result finalMemory' →
            trace = (dispatcher program).emptyTrace ∧
              result = .pointer memory.nextBlock Offset.zero ∧ finalMemory' = finalMemory := by
  obtain ⟨finalMemory, transition⟩ := exists_closureAllocationMemory memory function 2 1
  have call := (closureRuntimeIncludes_dispatcher program).allocation (by decide) (by decide)
    (by decide) transition
  refine ⟨finalMemory, call, fun call' => ?_⟩
  obtain ⟨trace_eq, result_eq, memory_eq⟩ :=
    externalsFunctional_dispatcher_closures program' program (Or.inr (Or.inl rfl)) call call'
  exact ⟨trace_eq.symm, result_eq.symm, memory_eq.symm⟩

/--
info: 'CertiLean.Tactic.DecideTests.Closures.allocation_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms allocation_unique

/-- In the Clight model of `ClosureApplicationRuntimeLayer.extend program (dispatcher program)`,
two answers of `lean_apply_1(closure, argument)` from the same memory agree, trace included,
when the internal functions of `program` of a callee type are in a set `S` closed under calls
into itself and into the payload and closure externals (both the exclusive and the shared rule of
`ClosureApplicationRuntimeLayer.Call`). -/
theorem applyOne_unique (program' program : CheckedProgram) {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program (dispatcher program))
      (Laws.Clight1FunctionEntry program (dispatcher program)) S
      (fun external =>
        GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) callee)
    (callees : ∀ {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program (dispatcher program)).findFunction value =
          some (.internal function) →
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arity → S function)
    {closure argument result result' : Value} {memory finalMemory finalMemory' : Memory.State}
    {trace trace' : (dispatcher program).Trace}
    (h : (clightModel program'
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program))).externalCall
      (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      [closure, argument] memory trace result finalMemory)
    (h' : (clightModel program'
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program))).externalCall
      (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      [closure, argument] memory trace' result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' :=
  externalsFunctional_applyDispatcher program' program closed callees (Or.inr ⟨_, rfl⟩) h h'

/--
info: 'CertiLean.Tactic.DecideTests.Closures.applyOne_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms applyOne_unique

/-- In the same model, two answers of `lean_apply_n(closure, applied…)` at every fixed arity
`arity` (`n = arity.value`, 1 to 16) from the same memory agree, trace included, under the same
premises: the externals of every arity are in `ClosureApplicationRuntimeLayer.ApplyPayload`. -/
theorem apply_unique (program' program : CheckedProgram) {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program (dispatcher program))
      (Laws.Clight1FunctionEntry program (dispatcher program)) S
      (fun external =>
        GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) callee)
    (callees : ∀ {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program (dispatcher program)).findFunction value =
          some (.internal function) →
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arity → S function)
    (arity : ClosureApplicationHeaderClight.FixedArity)
    {closure result result' : Value} {applied : List Value}
    {memory finalMemory finalMemory' : Memory.State}
    {trace trace' : (dispatcher program).Trace}
    (h : (clightModel program'
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program))).externalCall
      (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
      (closure :: applied) memory trace result finalMemory)
    (h' : (clightModel program'
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program))).externalCall
      (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
      (closure :: applied) memory trace' result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' :=
  externalsFunctional_applyDispatcher program' program closed callees (Or.inr ⟨arity, rfl⟩) h h'

/--
info: 'CertiLean.Tactic.DecideTests.Closures.apply_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms apply_unique

/-- The increments of two tagged scalar fixed arguments (`lean_box(0)` and `lean_box(1)`, the words
1 and 3) leave memory unchanged, and every answer of them is that memory. -/
theorem scalarIncrements (memory : Memory.State) :
    ClosureApplicationRuntimeLayer.FixedIncrements memory [.long 1, .long 3] memory ∧
      ∀ {finalMemory},
        ClosureApplicationRuntimeLayer.FixedIncrements memory [.long 1, .long 3] finalMemory →
          finalMemory = memory := by
  have increments : ClosureApplicationRuntimeLayer.FixedIncrements memory [.long 1, .long 3]
      memory := .scalar rfl (.scalar rfl .nil)
  exact ⟨increments, fun increments' =>
    (ClosureApplicationRuntimeLayer.FixedIncrements.functional increments increments').symm⟩

/--
info: 'CertiLean.Tactic.DecideTests.Closures.scalarIncrements' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scalarIncrements

/-- `certified_decide` proves the goal of `Bool.eq_false_or_eq_true`, whose root allocates a
closure, on the closure route. -/
theorem eq_false_or_eq_true_certified : ∀ (b : Bool), b = true ∨ b = false := by
  certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Closures.eq_false_or_eq_true_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_false_or_eq_true_certified

-- The proof comes from the closure route: the root has its `closureComputes` theorem.
run_meta do
  let root := ``eq_false_or_eq_true_certified ++ `certified_decide_1_1
  unless (← Lean.getEnv).contains (root ++ `certified ++ `closureComputes) do
    throwError "{root} has no closureComputes theorem"

/-- `certified_decide` proves the goal of `Bool.eq_false_iff`, whose lambda jumps to a join point
(`goto`), on the closure route. -/
theorem eq_false_iff_certified : ∀ {b : Bool}, b = false ↔ b ≠ true := by
  certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Closures.eq_false_iff_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_false_iff_certified

/-- A byte for each `Ordering`, by a three-way match. -/
def orderingByte : Ordering → UInt8
  | .lt => 5
  | .eq => 7
  | .gt => 9

/-- `certified_decide` proves that `orderingByte` is never zero, on the closure route: the lambda
selects its case with a `switch`. -/
theorem orderingByte_ne_zero_certified : ∀ (o : Ordering), orderingByte o ≠ 0 := by
  certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Closures.orderingByte_ne_zero_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orderingByte_ne_zero_certified

/-- `certified_decide` proves the goal of `Ordering.eq_eq_of_isLE_of_isLE_swap`, whose lambda
calls the external functions `lean_is_scalar` and `lean_dec`, on the closure route. -/
theorem eq_eq_of_isLE_of_isLE_swap_certified :
    ∀ {o : Ordering}, o.isLE → o.swap.isLE → o = .eq := by
  certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Closures.eq_eq_of_isLE_of_isLE_swap_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_eq_of_isLE_of_isLE_swap_certified

-- The proofs come from the closure route, and its `closureComputes` theorems take the jump with
-- `CallsReturn.goto`, the switch with `CallsReturn.switch` and the external calls with
-- `CallsReturn.external`.
run_meta do
  for (goal, rule) in [(``eq_false_iff_certified, ``Runtime.Header.Inline.CallsReturn.goto),
      (``orderingByte_ne_zero_certified, ``Runtime.Header.Inline.CallsReturn.switch),
      (``eq_eq_of_isLE_of_isLE_swap_certified, ``Runtime.Header.Inline.CallsReturn.external)] do
    let name := goal ++ `certified_decide_1_1 ++ `certified ++ `closureComputes
    let some (.thmInfo info) := (← Lean.getEnv).find? name
      | throwError "{goal} has no closureComputes theorem"
    unless info.value.getUsedConstants.contains rule do
      throwError "{name} does not use {rule}"

/-- `certified_decide` proves the goal of `Bool.and_right_comm`, whose nested closures have fixed
arguments, on the closure route. -/
theorem and_right_comm_certified : ∀ (x y z : Bool), (x && y && z) = (x && z && y) := by
  certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.Closures.and_right_comm_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms and_right_comm_certified

-- The proof comes from the closure route, and its `closureComputes` theorem applies the closures
-- with fixed arguments by the shared and the exclusive rules of fixed arguments.
run_meta do
  let name := ``and_right_comm_certified ++ `certified_decide_1_1 ++ `certified ++ `closureComputes
  let some (.thmInfo info) := (← Lean.getEnv).find? name
    | throwError "and_right_comm_certified has no closureComputes theorem"
  for rule in [``Runtime.Header.Inline.CallsReturnOwned.applySharedFixedAt,
      ``Runtime.Header.Inline.CallsReturnOwned.applyExclusiveFixedAt] do
    unless info.value.getUsedConstants.contains rule do
      throwError "{name} does not use {rule}"

end CertiLean.Tactic.DecideTests.Closures
