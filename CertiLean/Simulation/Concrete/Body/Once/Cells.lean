/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.Read

/-!
# Once cells with their initializers: the source reads of cold and warm cells

`Primitives.withWarmCells primitives cells` answers the read of a closed term whose cell holds a
value by that value (`WarmCellRead`). The first read of an empty cell runs the initializer of the
closed term, stores its result and marks it persistent (`ClosedConstantRead.initial`): for an
object, that run allocates. This module answers both reads, at a fixed table of cells.

* `Primitives.withOnceCells primitives cells inits`: the call of a name with a stored value in
  `cells` is the warm read `WarmCellRead cells`; the call of a name without a stored value and with
  an initializer `init` in `inits` takes no arguments and is the first read
  `ClosedConstantRead init none` of the empty cell; every other call is that of `primitives`.
  The table `cells` is a snapshot of the cells when the run starts: the result of a cold read is
  not stored into it, so every call of a name with an empty cell in the same run is a cold read
  again, which runs the initializer again. The model is exact for runs that read each empty cell
  at most once, as the step of one read at the head of a body does (the body after the read is
  certified with no once read of that cell).
* `Primitives.withOnceCells_call_stored`, `Primitives.withOnceCells_call_cold`,
  `Primitives.withOnceCells_call_other`: the three cases.
* `Primitives.withOnceCells_none`: without initializers the model is `withWarmCells`.
* `MarkPersistent.locals_eq`: `lean_mark_persistent` changes only the heap, so it keeps the local
  variables.
* `Primitives.withOnceCells_reads`: when the initializer of `name` keeps the local variables and
  returns values of a type `typed`, and every stored value of `name` has that type, every call of
  `name` keeps the local variables, returns a value of the type `typed`, and on a filled cell
  leaves the state unchanged and returns the stored value: the `reads` premise of the once read
  step `LocatedRecursiveWith.onceReadLet_of_call` at `typed := (GeneratedValueType · type)`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/--
The primitives `primitives` with the reads of once cells at the fixed table `cells`: the call of
a name with a stored value in `cells` is the warm read `WarmCellRead cells`; the call of a name
without a stored value and with an initializer `init` in `inits` takes no arguments and is the
first read of the empty cell (`ClosedConstantRead init none`: the run of `init`, then
`lean_mark_persistent` of its result), which returns that result; every other call is that of
`primitives`. The result of a cold read does not change `cells`: a later call of the same name in
the same run is a cold read again.
-/
def Primitives.withOnceCells (primitives : Primitives) (cells : Name → Option Value)
    (inits : Name → Option (State → State → Value → Prop)) : Primitives :=
  { primitives with
    call := fun name arguments state state' result =>
      match cells name, inits name with
      | some _, _ => WarmCellRead cells name arguments state state' result
      | none, some init =>
          arguments = [] ∧ ClosedConstantRead init none state (some result) state' result
      | none, none => primitives.call name arguments state state' result }

/-- Under `withOnceCells`, the call of a name with a stored value is the warm read. -/
theorem Primitives.withOnceCells_call_stored {primitives : Primitives}
    {cells : Name → Option Value} {inits : Name → Option (State → State → Value → Prop)}
    {name : Name} {value : Value} (stored : cells name = some value) :
    (primitives.withOnceCells cells inits).call name = WarmCellRead cells name := by
  funext arguments state state' result
  simp only [Primitives.withOnceCells, stored]

/-- Under `withOnceCells`, the call of a name without a stored value and with the initializer
`init` is the first read of its empty cell, without arguments. -/
theorem Primitives.withOnceCells_call_cold {primitives : Primitives}
    {cells : Name → Option Value} {inits : Name → Option (State → State → Value → Prop)}
    {name : Name} {init : State → State → Value → Prop} (empty : cells name = none)
    (initFound : inits name = some init) :
    (primitives.withOnceCells cells inits).call name =
      fun arguments state state' result =>
        arguments = [] ∧ ClosedConstantRead init none state (some result) state' result := by
  funext arguments state state' result
  simp only [Primitives.withOnceCells, empty, initFound]

/-- Under `withOnceCells`, the call of a name without a stored value and without an initializer is
that of `primitives`. -/
theorem Primitives.withOnceCells_call_other {primitives : Primitives}
    {cells : Name → Option Value} {inits : Name → Option (State → State → Value → Prop)}
    {name : Name} (empty : cells name = none) (noInit : inits name = none) :
    (primitives.withOnceCells cells inits).call name = primitives.call name := by
  funext arguments state state' result
  simp only [Primitives.withOnceCells, empty, noInit]

/-- Without initializers, `withOnceCells` is `withWarmCells`. -/
theorem Primitives.withOnceCells_none (primitives : Primitives) (cells : Name → Option Value) :
    primitives.withOnceCells cells (fun _ => none) = primitives.withWarmCells cells := by
  unfold Primitives.withOnceCells Primitives.withWarmCells
  congr
  funext name arguments state state' result
  cases cells name <;> rfl

/-- A run of the loop of `lean_mark_persistent` changes only the heap: it keeps the local
variables. -/
theorem MarkPersistentRun.locals_eq {worklist worklist' : List Value} {state state' : State}
    (run : MarkPersistentRun worklist state worklist' state') : state'.locals = state.locals := by
  induction run with
  | refl => rfl
  | tail step _ rest =>
      cases step with
      | tagged => exact rest
      | persistent => exact rest
      | mark => exact rest

/-- `lean_mark_persistent` keeps the local variables. -/
theorem MarkPersistent.locals_eq {value : Value} {state state' : State}
    (mark : MarkPersistent value state state') : state'.locals = state.locals :=
  MarkPersistentRun.locals_eq mark

/--
**The reads of a once cell under `withOnceCells`.** When the initializer `init` of `name` keeps the
local variables and returns values of the type `typed`, and every stored value of `name` in
`cells` has that type, every call of `name` keeps the value of every local variable, returns a
value of the type `typed`, and, on a filled cell, leaves the state unchanged and returns the
stored value.
-/
theorem Primitives.withOnceCells_reads {primitives : Primitives}
    {cells : Name → Option Value} {inits : Name → Option (State → State → Value → Prop)}
    {name : Name} {init : State → State → Value → Prop} {typed : Value → Prop}
    (initFound : inits name = some init)
    (initKeeps :
      ∀ {state initialized : State} {value : Value}, init state initialized value →
        initialized.locals = state.locals)
    (initTyped :
      ∀ {state initialized : State} {value : Value}, init state initialized value → typed value)
    (storedTyped : ∀ value, cells name = some value → typed value)
    {arguments : List Value} {state state' : State} {result : Value}
    (call : (primitives.withOnceCells cells inits).call name arguments state state' result) :
    (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ typed result ∧
      ∀ filledValue, cells name = some filledValue → state' = state ∧ result = filledValue := by
  rcases Option.eq_none_or_eq_some (cells name) with filled | ⟨value, filled⟩
  · rw [Primitives.withOnceCells_call_cold filled initFound] at call
    obtain ⟨-, read⟩ := call
    cases read with
    | initial run mark =>
        refine ⟨fun fvarId => ?_, initTyped run, fun _ filledCell => ?_⟩
        · simp only [State.read, mark.locals_eq, initKeeps run]
        · rw [filled] at filledCell
          cases filledCell
  · rw [Primitives.withOnceCells_call_stored filled] at call
    cases call with
    | read stored _ =>
        exact ⟨fun _ => rfl, storedTyped _ stored, fun _ filledCell =>
          ⟨rfl, Option.some.inj (stored.symm.trans filledCell)⟩⟩

end CertiLean.Runtime
