/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Call.Contract

/-!
# The ownership contract of a call whose cost depends on the arguments

* `CallContractBoundWith heap signature objects call`: `CallContractWith` with the increment cost
  of a call bounded by a relation of the arguments and the caller's state: `signature` gives the
  callee its borrow flags and a relation `bound`, and a call of `arguments` from `state` with room
  for `headroom + cost` below the largest count, for every `cost` with `bound arguments state
  cost`, returns with room for `headroom`. The relation is a premise of every call: a caller that
  uses the contract proves it at the call.
* `CallContractBoundWith.restrict`: the contract at a fixed cost per callee holds for every call
  relation whose calls are calls of `call` whose relation holds at that cost; so a caller that knows
  the relation at its calls (a size bound of their arguments, say) uses the constant-cost contract.
* `CallContractBoundWith.callContractWith`: at the relation `fun _ _ n => n = cost` of a constant
  cost `cost`, the contract is `CallContractWith` at that cost (`restrict` at `call` itself).

All statements hold for every heap condition, signature and call relation.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- The ownership contract of a call relation `call` of the counted model at a heap condition
`heap`, at the borrow flags and the cost relation `bound` that `signature` gives its callees: a
call of a callee with flags `flags` and relation `bound`, at every `cost` with
`bound arguments state cost`, under the premises of `CallContractWith` at the cost `cost`, has
the conclusion of `CallContractWith`: the caller's reads, `Entry` for the result and `frame`,
`ChildrenPresent`, `heap`, room for `headroom` and no unboxed scalar result of object type. -/
def CallContractBoundWith (heap : State → Prop)
    (signature : Name → Option (List Bool × (List Value → State → Nat → Prop)))
    (objects : Name → List Bool × Bool)
    (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ (callee : Name) (flags : List Bool) (bound : List Value → State → Nat → Prop) (cost : Nat)
    (arguments : List Value) (state state' : State) (result : Value) (frame : List Value)
    (headroom : Nat),
    signature callee = some (flags, bound) → call callee arguments state state' result →
    bound arguments state cost →
    Source.Ownership.Invariant.Entry (ownedArguments flags arguments ++ frame) state state →
    Source.Ownership.Invariant.ChildrenPresent state ∧ heap state →
    CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state →
    (∀ address, Value.heap address ∈ arguments → (state.heap address).isSome) →
    ObjectArgumentsBoxed (objects callee).1 arguments → 1 + (headroom + cost) < 2 ^ 31 →
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
        Source.Ownership.Invariant.Entry (result :: frame) state' state' ∧
        Source.Ownership.Invariant.ChildrenPresent state' ∧ heap state' ∧
        CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state' ∧
        ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar)

/-- **The contract at the costs where the relation holds, for every call relation.** If every call
of `call'` of a callee with flags `flags` and cost `cost` in `signature` is a call of `call` of a
callee with the flags `flags` and a relation `bound` in `bounded` with `bound arguments state cost`,
then `CallContractBoundWith` at `bounded` and `call` gives `CallContractWith` at `signature` and
`call'`. -/
theorem CallContractBoundWith.restrict {heap : State → Prop}
    {signature : Name → Option (List Bool × Nat)}
    {bounded : Name → Option (List Bool × (List Value → State → Nat → Prop))}
    {objects : Name → List Bool × Bool}
    {call call' : Name → List Value → State → State → Value → Prop}
    (within : ∀ callee flags cost arguments state state' result,
      signature callee = some (flags, cost) → call' callee arguments state state' result →
        ∃ bound, bounded callee = some (flags, bound) ∧ bound arguments state cost ∧
          call callee arguments state state' result)
    (contract : CallContractBoundWith heap bounded objects call) :
    CallContractWith heap signature objects call' := by
  intro callee flags cost arguments state state' result frame headroom signature_eq run
  obtain ⟨bound, bounded_eq, holds, run⟩ :=
    within callee flags cost arguments state state' result signature_eq run
  exact contract callee flags bound cost arguments state state' result frame headroom bounded_eq run
    holds

/-- **A contract whose relation is a constant cost is the contract at that cost, for every call
relation.** If `bounded` gives every callee of `signature`, with flags `flags` and cost `cost`,
the flags `flags` and the relation `fun _ _ n => n = cost`, then `CallContractBoundWith` at
`bounded` gives `CallContractWith` at `signature`. -/
theorem CallContractBoundWith.callContractWith {heap : State → Prop}
    {signature : Name → Option (List Bool × Nat)}
    {bounded : Name → Option (List Bool × (List Value → State → Nat → Prop))}
    {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop}
    (constant : ∀ callee flags cost, signature callee = some (flags, cost) →
      bounded callee = some (flags, fun _ _ n => n = cost))
    (contract : CallContractBoundWith heap bounded objects call) :
    CallContractWith heap signature objects call :=
  contract.restrict fun callee flags cost _ _ _ _ signature_eq run =>
    ⟨_, constant callee flags cost signature_eq, rfl, run⟩

end CertiLean.Runtime
