/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release

/-!
# The decrement and deletion contract of a primitive set

`Runtime.model primitives` leaves the `decrement` and `delete` steps of the
source semantics to the primitive set. `DecrementRefinement primitives` states
that both are contained in the concrete runtime relations of
`CertiLean.Runtime.Release`: every decrement step is a `ReferenceDecrement`
step (persistent no-op, checked no-op on a tagged scalar, synchronous release
of a heap object, or a known-object release) and every deletion step is a
`DeleteObject` step on the same states.

It is a contract parameter of the end-to-end theorems in the way
`LiteralRefinement` and `BoxingRefinement` are: `withConcreteReferenceEffects_refines`
shows that `Primitives.withConcreteReferenceEffects`, which installs the
concrete relations, satisfies it, so the contract is inhabited by every
primitive set after that replacement.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The primitive decrement and deletion fields agree with the concrete relations. -/
structure DecrementRefinement (primitives : Primitives) : Prop where
  decrement :
    ∀ {value count check persistent knownObjects state state'},
      primitives.decrement value count check persistent knownObjects state
          state' →
        ReferenceDecrement value count check persistent knownObjects state
          state'
  delete :
    ∀ {value state state'},
      primitives.delete value state state' → DeleteObject value state state'

/-- Installing the concrete reference effects satisfies the decrement contract. -/
theorem withConcreteReferenceEffects_refines (primitives : Primitives) :
    DecrementRefinement primitives.withConcreteReferenceEffects where
  decrement := fun step => step
  delete := fun step => step

/-- A decrement step of a refining primitive set changes no local binding. -/
theorem DecrementRefinement.decrement_preserves_read
    {primitives : Primitives}
    (refinement : DecrementRefinement primitives)
    {value : Value} {count : Nat} {check persistent : Bool}
    {knownObjects : Option Nat} {state state' : State}
    (step :
      primitives.decrement value count check persistent knownObjects state
        state')
    (fvarId : Lean.FVarId) :
    state'.read fvarId = state.read fvarId :=
  (refinement.decrement step).preserves_read fvarId

/--
A persistent decrement step of a refining primitive set leaves the state
unchanged, which is why the emitter may omit it.
-/
theorem DecrementRefinement.persistent_state_eq
    {primitives : Primitives}
    (refinement : DecrementRefinement primitives)
    {value : Value} {count : Nat} {check : Bool}
    {knownObjects : Option Nat} {state state' : State}
    (step :
      primitives.decrement value count check true knownObjects state state') :
    state' = state := by
  cases refinement.decrement step
  rfl

end CertiLean.Runtime
