/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Once.Cells
import CertiLean.Simulation.Concrete.Body.Once.Mark

/-!
# The source reads of once cells with initializers: instances

The closed term `c` of an empty cell whose initializer returns the tagged word of `1` without a
change of the state: its first read under `Primitives.withOnceCells` returns that word, marks it
persistent (a tagged word needs no mark) and leaves the state as it was, and the premises of
`Primitives.withOnceCells_reads` hold for it at the type of the words equal to that word. The same
cell filled with that word answers the warm read. The premises `coldCalls`, `initObject` and `reach` of the object once read
step `LocatedRecursiveWith.onceObjectReadLet` hold for `c`: every call of `c` on its empty cell is
the first read `ClosedConstantRead init none`, and every run of `init` returns an object that
reaches only constructors.
-/

namespace CertiLeanTest.OnceCells

open Lean
open CertiLean.Runtime

/-- The initializer of `c`: it returns the tagged word of `1` and changes nothing. -/
abbrev init : State → State → Value → Prop := fun state initialized value =>
  initialized = state ∧ value = .tagged 1

/-- The initializer of `c`, and no other. -/
def inits : Name → Option (State → State → Value → Prop) := fun name =>
  if name = `c then some init else none

/-- The first read of the empty cell of `c` runs its initializer and returns the tagged word. -/
theorem cold_read (primitives : Primitives) (state : State) :
    (primitives.withOnceCells (fun _ => none) inits).call `c [] state state (.tagged 1) := by
  rw [Primitives.withOnceCells_call_cold (init := init) rfl (by simp [inits])]
  exact ⟨rfl, .initial ⟨rfl, rfl⟩ (MarkPersistentRun.tail (.tagged 1 [] state) (.refl [] state))⟩

/-- The premises of `withOnceCells_reads` hold for `c` with an empty cell. -/
theorem cold_reads (primitives : Primitives) {arguments : List Value} {state state' : State}
    {result : Value}
    (call : (primitives.withOnceCells (fun _ => none) inits).call `c arguments state state'
      result) :
    (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ result = .tagged 1 ∧
      ∀ filledValue, (fun _ => none : Name → Option Value) `c = some filledValue →
        state' = state ∧ result = filledValue :=
  Primitives.withOnceCells_reads (init := init) (typed := fun value => value = .tagged 1)
    (by simp [inits])
    (fun run => by rw [run.1]) (fun run => run.2) (fun _ filled => by simp at filled) call

/-- The filled cell of `c` answers the warm read of the tagged word, whose state is unchanged. -/
theorem warm_read (primitives : Primitives) (state : State) :
    (primitives.withOnceCells (fun _ => some (.tagged 1)) inits).call `c [] state state
      (.tagged 1) := by
  rw [Primitives.withOnceCells_call_stored rfl]
  exact .read rfl fun _ same => nomatch same

/-- The premise `coldCalls` of `onceObjectReadLet` for `c`: every call of `c` on its empty cell is
the first read of the cell. -/
theorem cold_calls (primitives : Primitives) {arguments : List Value} {state state' : State}
    {result : Value}
    (call : (primitives.withOnceCells (fun _ => none) inits).call `c arguments state state'
      result)
    (empty : (fun _ => none : Name → Option Value) `c = none) :
    ClosedConstantRead init none state (some result) state' result := by
  rw [Primitives.withOnceCells_call_cold (init := init) empty (by simp [inits])] at call
  exact call.2

/-- The premise `initObject` of `onceObjectReadLet` for `c`: `init` returns an object. -/
theorem init_object {state initialized : State} {value : Value}
    (run : init state initialized value) : value.IsObject := by
  rw [run.2]
  trivial

/-- The premise `reach` of `onceObjectReadLet` for `c`: the result of `init` reaches only
constructors in the heap after the run. -/
theorem init_reach {state initialized : State} {value : Value}
    (run : init state initialized value) :
    CertiLean.CompCert.V318.Concrete.Runtime.ConstructorReach initialized.heap value := by
  rw [run.2]
  exact .tagged 1

end CertiLeanTest.OnceCells
