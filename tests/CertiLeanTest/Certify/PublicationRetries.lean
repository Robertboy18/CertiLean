/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.PublicationRetries

/-!
# The reserve of the publication retries

Under a finite budget, `run` gives the functions of a module their retries in order
(`Retries.allowance?`, `Retries.add`): each reads some declarations, needs some thousands of
heartbeats and spends what it needs, or its whole allowance (at most 400 thousand here) when it needs
that much or more, and is then not published. The result lists the sizes of the published functions.
-/

namespace CertiLeanTest.PublicationRetries

open CertiLeanCertify

/-- The sizes of the published functions, and the retries, after the retries of `functions`
(declarations read, thousands of heartbeats needed) under `budget` thousand. -/
def run (budget : Nat) (functions : List (Nat × Nat)) : List Nat × Retries :=
  functions.foldl (init := ([], {})) fun (published, retries) (size, need) =>
    match retries.allowance? budget size with
    | none => (published, retries.skip)
    | some left =>
        let allowance := min 400000 left
        let fits := 1000 * need < allowance
        (if fits then published ++ [size] else published,
          retries.add size (if fits then 1000 * need else allowance) fits)

/-- Large functions that fail spend the budget; the small ones behind them are still published, and
the large ones behind them do not run. -/
example : run 1200 [(53, 700), (53, 700), (82, 700), (90, 700), (22, 100), (60, 100), (22, 100)] =
    ([22, 22], { spent := 1400000, ran := 5, skipped := 2, failed? := some 53 }) := by decide

/-- Within the budget every retry runs, whatever failed before it. -/
example : run 1200 [(53, 700), (82, 100), (90, 100)] =
    ([82, 90], { spent := 600000, ran := 3, skipped := 0, failed? := some 53 }) := by decide

/-- A small function that fails lowers the size that the reserve admits: with some of the reserve
left, the next function of its size does not run, and a smaller one does. -/
example : run 3000 [(53, 700), (53, 700), (53, 700), (53, 700), (53, 700), (53, 700), (53, 700),
      (53, 700), (22, 700), (22, 100), (21, 100)] =
    ([21], { spent := 3500000, ran := 10, skipped := 1, failed? := some 22 }) := by decide

/-- What is left is exact in heartbeats, not rounded up to a thousand. -/
example : (({ spent := 1199001 } : Retries).allowance? 1200 22) = some 999 := by decide

/-- One heartbeat of the budget is left, then none: the next retry runs from the reserve. -/
example : (({ spent := 1199999, failed? := some 22 } : Retries).allowance? 1200 22,
    ({ spent := 1200000, failed? := some 22 } : Retries).allowance? 1200 21) =
    (some 1, some 400000) := by decide

/-- The reserve ends as well. -/
example : (({ spent := 1600000, failed? := some 53 } : Retries).allowance? 1200 22) = none := by
  decide

/-- A function of the size of a failed one gets nothing from the reserve. -/
example : (({ spent := 1200000, failed? := some 22 } : Retries).allowance? 1200 22) = none := by
  decide

/-- In every retry state a finite module budget grants a positive allowance
within its reserve. A finite per-step limit bounds it as well. -/
example (r : Retries) (budget size step grant : Nat) (hb : budget ≠ 0)
    (h : r.limit? budget size step = some grant) :
    0 < grant ∧ r.spent + grant ≤ 1000 * budget + (1000 * budget) / 3 ∧
      (step ≠ 0 → grant ≤ step) := by
  simp only [Retries.limit?, beq_iff_eq, hb, ite_false] at h
  cases ha : r.allowance? budget size with
  | none => simp [ha] at h
  | some left =>
    simp [ha] at h
    unfold Retries.allowance? at ha
    dsimp only at ha
    repeat' split at ha
    all_goals simp only [Option.some.injEq, reduceCtorEq] at ha
    all_goals split at h <;> omega

/-- The last publication used just the remainder of the module budget. The initializer check
can run on its own budget, unless it too would receive at most that remainder. -/
example : ({} : Retries).canResume 1200 22 200000 1000 = true ∧
    ({ spent := 1199000 } : Retries).canResume 1200 22 200000 1000 = false ∧
    ({ spent := 1600000 } : Retries).canResume 1200 22 200000 1000 = false := by decide

/-- A full per-retry allowance, including an unlimited one, leaves no room for improvement. -/
example : ({} : Retries).canResume 1200 22 200000 400000 = false ∧
    ({} : Retries).canResume 0 22 0 0 = false := by decide

end CertiLeanTest.PublicationRetries
