/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.Closure.SpineLocals
public import CertiLean.Simulation.Concrete.SelfTail.Bind

/-!
# Spine values across a call

A call binds the parameters of the callee to the values of its arguments. A loop whose fact
carries `LocalsSpines` at its entry needs, at each call of itself, argument values that are spine
values at the positions of their parameters; at a self tail call it gets them from the
`LocalsSpines` of the locals that the call passes.

* `ParametersSpines spines state parameters arguments`: every argument paired with a parameter
  that has the positions `indices` in `spines` is a spine value at `indices`.
* `EvalArgs.exists_arg_of_mem_zip`: every value paired with a parameter is the value of the
  argument paired with it. So the values of arguments that are locals of `LocalsSpines`, each with
  the positions of its parameter, are `ParametersSpines`.
* `LocalsSpines.of_bindParams`: binding parameters with distinct names to such values, in a state
  with the heap of the caller where the other locals of the list are unbound (such as the fresh
  frame `Source.Model.enter`), gives `LocalsSpines` at the entry.

All results hold for every state, list of parameters and list of arguments.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- `ParametersSpines spines state parameters arguments`: position by position, every argument
whose parameter has the positions `indices` in `spines` is a spine value at `indices` in `state`.
Extra parameters or arguments impose nothing. -/
def ParametersSpines (spines : List (FVarId × List Nat)) (state : CertiLean.Runtime.State)
    (parameters : List (Param .impure)) (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ parameter argument, (parameter, argument) ∈ parameters.zip arguments →
    ∀ indices, (parameter.fvarId, indices) ∈ spines → SpineConstructors indices state argument

/-- Every value paired with a parameter is the value of the argument paired with it. -/
theorem _root_.CertiLean.EvalArgs.exists_arg_of_mem_zip {rt : RuntimeModel} {state : rt.State}
    {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluated : EvalArgs rt state arguments values) :
    ∀ {parameters : List (Param .impure)} {parameter : Param .impure} {value : rt.Value},
      (parameter, value) ∈ parameters.zip values →
        ∃ argument, (parameter, argument) ∈ parameters.zip arguments ∧
          EvalArg rt state argument value := by
  induction evaluated with
  | nil =>
      intro parameters _ _ member
      simp at member
  | cons first _ rest =>
      intro parameters parameter value member
      cases parameters with
      | nil => simp at member
      | cons head parameters =>
          rw [List.zip_cons_cons, List.mem_cons] at member
          rcases member with same | member
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
            exact ⟨_, by rw [List.zip_cons_cons]; exact List.mem_cons_self, first⟩
          · obtain ⟨argument, zipped, found⟩ := rest member
            exact ⟨argument, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ zipped,
              found⟩

/-- **The entry of a call.** Binding parameters with distinct names to arguments with
`ParametersSpines spines` in `state`, from a state `start` with the heap of `state` where every
local of `spines` that is no parameter is unbound (`unbound`; for the fresh frame
`Source.Model.enter state` both by `rfl`), gives `LocalsSpines spines` at the entry. The list may
name locals that the body binds later. -/
theorem LocalsSpines.of_bindParams {primitives : CertiLean.Runtime.Primitives}
    {spines : List (FVarId × List Nat)} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value}
    {state start entryState : CertiLean.Runtime.State}
    (nodup : (parameters.map fun parameter => parameter.fvarId.name).Nodup)
    (unbound : ∀ x indices, (x, indices) ∈ spines →
      (∀ parameter ∈ parameters, parameter.fvarId.name ≠ x.name) → start.read x = none)
    (spined : ParametersSpines spines state parameters arguments)
    (heap_eq : start.heap = state.heap)
    (bound : bindParams (CertiLean.Runtime.model primitives) parameters arguments start =
      some entryState) :
    LocalsSpines spines entryState := by
  intro x indices member value read
  by_cases named : ∃ parameter ∈ parameters, parameter.fvarId.name = x.name
  · obtain ⟨parameter, inParameters, same⟩ := named
    obtain rfl : parameter.fvarId = x := congrArg FVarId.mk same
    obtain ⟨argument, zipped⟩ :=
      exists_mem_zip_of_length_eq (bindParams_length_eq_of_some bound) inParameters
    rw [bindParams_read_of_mem_zip nodup bound zipped] at read
    rw [← Option.some.inj read]
    exact (spined parameter argument zipped indices member).of_heap_eq
      ((CertiLean.Runtime.State.heap_next_of_bindParams bound).1.trans heap_eq)
  · have distinct : ∀ parameter ∈ parameters, parameter.fvarId.name ≠ x.name :=
      fun parameter inParameters same => named ⟨parameter, inParameters, same⟩
    rw [bindParams_read_of_forall_ne bound distinct, unbound x indices member distinct] at read
    cases read

end CertiLean.CompCert.V318.Concrete.Runtime
