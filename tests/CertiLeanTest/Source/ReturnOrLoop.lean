/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim

/-!
# Return or loop: unique outcomes are not termination

The transition system `returnOrLoop` has the states `start` and `done`. From `start` it steps to
`start` (a loop) or to `done`, which is final with the outcome `0`. Its run relation is `y = 0`
(`returnOrLoop_run_iff`), so it has unique outcomes (`returnOrLoop_outcomeUnique`), and the
existential form and partial correctness hold for the constant function `0`
(`returnOrLoop_returnsCorrectly`, `returnOrLoop_partialCorrect`). That is everything a
run-relation form of `TotalCorrect` (partial correctness and some run from every input) would ask for. The
system is not totally correct (`returnOrLoop_not_totalCorrect`): the execution that stays at
`start` never ends, so `start` does not halt (`returnOrLoop_diverges`). Its executions are not
deterministic (`returnOrLoop_not_deterministic`), so the bridge `ReturnsCorrectly.totalCorrect`
does not apply. The system without the loop step, `returnOnly`, is totally correct by the bridge
(`returnOnly_totalCorrect`).
-/

@[expose] public section

namespace CertiLeanTest.Source.ReturnOrLoop

open CertiLean.Source.Claim

/-- The states of the two systems. -/
inductive State where
  | start
  | done

/-- From `start`, step to any state (loop or return); `done` is final with the outcome `0`. -/
def returnOrLoop : StepSystem Unit State Nat where
  Step q _ := q = .start
  start _ := .start
  Final _ q y := q = .done ∧ y = 0

/-- From `start`, step to `done`, which is final with the outcome `0`. -/
def returnOnly : StepSystem Unit State Nat where
  Step q q' := q = .start ∧ q' = .done
  start _ := .start
  Final _ q y := q = .done ∧ y = 0

/-- The one input. -/
def inputs : Inputs Unit Unit where
  Rep _ _ := True
  covers _ := ⟨(), trivial⟩

/-- An outcome represents itself. -/
def outputs : Outputs Unit Nat Nat where
  Rep _ b y := y = b
  distinguishes _ _ _ _ h h' := h.symm.trans h'

/-- The run relation of `returnOrLoop` is `y = 0`. -/
theorem returnOrLoop_run_iff (y : Nat) : returnOrLoop.Run () y ↔ y = 0 := by
  constructor
  · suffices ∀ q, returnOrLoop.Ends () q y → y = 0 from this _
    intro q h
    induction h with
    | final hf => exact hf.2
    | step _ _ _ ih => exact ih
  · rintro rfl
    exact .step (q' := .done) (fun _ hf => nomatch hf.1) rfl (.final ⟨rfl, rfl⟩)

/-- The run relation of `returnOrLoop` has unique outcomes. -/
theorem returnOrLoop_outcomeUnique : OutcomeUnique returnOrLoop.Run := fun _ _ _ h h' =>
  ((returnOrLoop_run_iff _).1 h).trans ((returnOrLoop_run_iff _).1 h').symm

/-- The existential form holds for `returnOrLoop` and the constant `0`. -/
theorem returnOrLoop_returnsCorrectly :
    ReturnsCorrectly returnOrLoop.Run inputs outputs fun _ => 0 :=
  fun _ _ _ => ⟨0, (returnOrLoop_run_iff 0).2 rfl, rfl⟩

/-- Partial correctness holds for `returnOrLoop` and the constant `0`. -/
theorem returnOrLoop_partialCorrect :
    PartialCorrect returnOrLoop.Run inputs outputs fun _ => 0 :=
  returnOrLoop_returnsCorrectly.partialCorrect returnOrLoop_outcomeUnique

/-- `start` steps to itself and is not final, so staying at `start` forever is an execution of
`returnOrLoop` through non-final states. -/
theorem returnOrLoop_diverges :
    returnOrLoop.Step .start .start ∧ ∀ y, ¬ returnOrLoop.Final () .start y :=
  ⟨rfl, fun _ hf => nomatch hf.1⟩

/-- `start` does not halt in `returnOrLoop`. -/
theorem returnOrLoop_not_halts : ¬ returnOrLoop.Halts () .start := fun h =>
  h.not_diverges (fun _ => .start) rfl (fun _ => returnOrLoop_diverges.1)
    (fun _ => returnOrLoop_diverges.2)

/-- **`returnOrLoop` is not totally correct** for the constant `0`, although its run relation has
unique outcomes and satisfies partial correctness and the existential form. -/
theorem returnOrLoop_not_totalCorrect :
    ¬ TotalCorrect returnOrLoop inputs outputs fun _ => 0 := fun h =>
  returnOrLoop_not_halts (h.terminates () () trivial)

/-- The executions of `returnOrLoop` are not deterministic: `start` steps to `start` and to
`done`. -/
theorem returnOrLoop_not_deterministic : ¬ returnOrLoop.Deterministic () := fun h =>
  nomatch (h .start (.refl _)).1 (fun _ hf => nomatch hf.1) .start .done rfl rfl

/-- The executions of `returnOnly` are deterministic. -/
theorem returnOnly_deterministic : returnOnly.Deterministic () := fun _ _ =>
  ⟨fun _ _ _ h h' => h.2.trans h'.2.symm, fun _ _ h h' => h.2.trans h'.2.symm⟩

/-- `returnOnly` is totally correct for the constant `0`, by the bridge. -/
theorem returnOnly_totalCorrect : TotalCorrect returnOnly inputs outputs fun _ => 0 :=
  ReturnsCorrectly.totalCorrect (fun _ _ _ => returnOnly_deterministic) fun _ _ _ =>
    ⟨0, .step (q' := .done) (fun _ hf => nomatch hf.1) ⟨rfl, rfl⟩ (.final ⟨rfl, rfl⟩), rfl⟩

#print axioms returnOrLoop_not_totalCorrect
#print axioms returnOnly_totalCorrect

end CertiLeanTest.Source.ReturnOrLoop
