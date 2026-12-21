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
heartbeats and spends what it needs, or its whole allowance (at most 400 thousand) when it needs
more, and is then not published. The result lists the sizes of the published functions.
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
        let fits := need ≤ min 400 left
        (if fits then published ++ [size] else published,
          retries.add size (1000 * if fits then need else min 400 left) fits)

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

/-- The reserve ends as well. -/
example : (({ spent := 1600000, failed? := some 53 } : Retries).allowance? 1200 22) = none := by
  decide

/-- A function of the size of a failed one gets nothing from the reserve. -/
example : (({ spent := 1200000, failed? := some 22 } : Retries).allowance? 1200 22) = none := by
  decide

end CertiLeanTest.PublicationRetries
