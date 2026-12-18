/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ApplyShared
import CertiLeanTest.Heap.DecrementKind

/-!
# Instances of the ownership contract of a shared closure application

* `identity` and `identity_contract`: the call relation of the one function `id`, with one owned
  object parameter and an object result, which returns its argument in the same state, has
  `CallContractWith` at every heap condition: the satisfiable instance of the call contract premise
  of `ApplyContractWith.shared` and `ApplyContractWith.saturatingKind`.
* `identity_closureTyped`: a closure of `id` at arity 1 without fixed arguments is `ClosureTyped`.
* `entered_not_shared`: the closure of count 1 at the state `entered`
  (`CertiLeanTest.Runtime.ClosureCascade`) has no shared application, under every call relation:
  its application is the exclusive one (`ApplyContractWith.exclusive`).

Each instance is one relation, one payload or one state; the theorems hold for every call
relation, signature, heap condition, cost and state.
-/

namespace CertiLeanTest.Heap.ApplyShared

open Lean
open CertiLean CertiLean.Runtime
open CertiLeanTest.Runtime.ClosureCascade (entered)
open CertiLeanTest.Heap.DecrementKind

/-- The function `id` has one owned parameter and no increments. -/
def identitySignature (name : Name) : Option (List Bool × Nat) :=
  if name = `id then some ([false], 0) else none

/-- Every function has object parameters and an object result. -/
def identityObjects (_ : Name) : List Bool × Bool :=
  ([true], true)

/-- The calls of `id`: one argument, returned in the same state. -/
def identity (callee : Name) (arguments : List Value) (state state' : State)
    (result : Value) : Prop :=
  callee = `id ∧ arguments = [result] ∧ state' = state

/-- `identity` keeps the call contract at every heap condition. -/
theorem identity_contract (heap : State → Prop) :
    CallContractWith heap identitySignature identityObjects identity := by
  intro callee flags cost arguments state state' result frame headroom signed run entry scope
    fits _ boxed _
  obtain ⟨rfl, rfl, rfl⟩ := run
  simp only [identitySignature, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at signed
  obtain ⟨rfl, rfl⟩ := signed
  exact ⟨fun _ => rfl, entry, scope.1, scope.2, fits,
    fun _ scalar => boxed result (by simp [identityObjects]) scalar⟩

/-- A closure of `id` at arity 1 without fixed arguments is `ClosureTyped` at every cost. -/
theorem identity_closureTyped (cost : Nat) :
    ClosureTyped identitySignature identityObjects cost (.closure `id 1 []) :=
  ⟨0, rfl, Nat.zero_le cost, rfl⟩

/-- The closure of count 1 at `entered` has no shared application. -/
theorem entered_not_shared (call : Name → List Value → State → State → Value → Prop)
    (arguments : List Value) (state' : State) (result : Value) :
    ¬ sharedApplyClosure call (.heap 0) arguments entered state' result := by
  rintro ⟨address, object, _, _, _, _, same, lookup, shared, _⟩
  cases same
  rcases entered_heap lookup with ⟨_, rfl⟩ | ⟨one, _⟩
  · exact shared rfl
  · cases one

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms identity_contract identity_closureTyped entered_not_shared

end CertiLeanTest.Heap.ApplyShared
