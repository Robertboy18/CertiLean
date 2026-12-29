/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.ClosureApplication.Over

/-! # Supplying a proper prefix to a shared closure

The old and new closures will both retain the original captures. Each
occurrence receives an increment, including repeated references to the
same object. Dropping the caller's reference to the old closure must be
nonfinal at the time of the drop.
-/

@[expose] public section
namespace CertiLean.Runtime

open Lean

/-- The C operation allocates a closure, retains each captured argument,
then drops the reference to the input closure. Initializing the suffix of
the new closure has no additional source count effect. -/
def sharedUnderApply (closure : Value) (args : List Value) (s t : State)
    (result : Value) : Prop :=
  ∃ address old f n saved allocated retained current,
    closure = .heap address ∧
    s.heap address = some old ∧
    old.header.references ≠ .singleThreaded 1 ∧
    old.payload = .closure f n saved ∧
    0 < args.length ∧ saved.length + args.length < n ∧ n ≤ 16 ∧
    PartialApplication f n (saved ++ args) s allocated result ∧
    Increments saved allocated retained ∧
    retained.heap address = some current ∧
    ¬ current.header.references.Final ∧
    ReferenceDecrement (.heap address) 1 false false none retained t

theorem Increments.read {xs : List Value} {s t : State}
    (steps : Increments xs s t) (id : FVarId) : t.read id = s.read id := by
  induction steps with
  | nil => rfl
  | cons first _ ih => exact ih.trans (Increment.preserves_read _ _ _ _ _ _ first id)

theorem sharedUnderApply.read {closure args s t result}
    (step : sharedUnderApply closure args s t result) (id : FVarId) :
    t.read id = s.read id := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, make, retain, _, _, drop⟩ := step
  refine (drop.preserves_read id).trans ((retain.read id).trans ?_)
  rw [make.state_eq]
  rfl

theorem sharedUnderApply.result {closure args s t result}
    (step : sharedUnderApply closure args s t result) : result = .heap s.next := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, make, _⟩ := step
  exact make.result_eq

end CertiLean.Runtime
