/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

/-!
# Which linked publication retries of a module run

The linked retries of the publications of one module share a budget of heartbeats
(`--publication-budget`). A retry tends to cost more the more declarations its function reads, and
one that fails can cost its whole allowance. Without a reserve, a few large functions that fail
early in the module can spend the budget before a small one that would be proved gets its turn.

So a third of the budget (rounded down) is added as a reserve. Once the budget is spent, a function
still gets a retry, from the reserve, when it reads fewer declarations than every function whose
retry failed, or when none failed (`Retries.allowance?`). What the earlier retries spent over the
budget comes out of the reserve. A module that stays within its budget runs the same retries, with
the same allowances, as without the reserve. The number of declarations is a heuristic for the cost;
it decides which retries run, never a verdict. This module is about a finite budget: without one
(`--publication-budget 0`), certify runs every retry and does not ask it.
-/

public meta section

namespace CertiLeanCertify

/-- The linked publication retries of a module so far. -/
structure Retries where
  /-- The heartbeats they spent. -/
  spent : Nat := 0
  /-- How many ran. -/
  ran : Nat := 0
  /-- How many were not run. -/
  skipped : Nat := 0
  /-- The fewest declarations read by a function whose retry did not publish it; `none` when every
  retry published. -/
  failed? : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- The most heartbeats that the linked retry of one publication gets when a step of the linked
retry of a rejected function gets `step`: twice as many. Its evaluation is larger, all its steps
share the limit, and the kernel's checks count toward it. For a chain of 27 cells they are five
sixths of 314,000 thousand. A check gets a sixth of what is left for its steps, so under a limit of
400,000 thousand the last check of that chain stops, although the whole chain costs less. -/
def retryLimit (step : Nat) : Nat := 2 * step

namespace Retries

/-- The heartbeats left for the retry of a function that reads `size` declarations, under a finite
budget of `budget` thousand: what is left of the budget, or, once that is spent and when `size` is
less than that of every failed retry, what is left of the budget and its reserve, a third of it.
`none` when the retry does not run. -/
def allowance? (retries : Retries) (budget size : Nat) : Option Nat :=
  let budget := 1000 * budget
  let limit := if retries.spent < budget then budget
    else if retries.failed?.all (size < ·) then budget + budget / 3
    else 0
  if retries.spent < limit then some (limit - retries.spent) else none

/-- Cap a retry by both its own step limit and the module allowance. A zero
limit means unlimited in Lean. Only an exhausted allowance skips the retry. -/
def limit? (retries : Retries) (budget size step : Nat) : Option Nat := do
  if budget == 0 then return step
  let left ← retries.allowance? budget size
  return if step == 0 then left else min left step

/-- Can the initializer proof run with more heartbeats than the interrupted publication?
A zero limit means unlimited. The two attempts draw on separate module budgets, with the same
per-retry limit. -/
def canResume (retries : Retries) (budget size step previous : Nat) : Bool :=
  previous != 0 && (retries.limit? budget size (retryLimit step)).any fun limit =>
    limit == 0 || previous < limit

/-- `retries` after one more, of a function that reads `size` declarations, which spent
`heartbeats` and published the function or not. -/
def add (retries : Retries) (size heartbeats : Nat) (published : Bool) : Retries :=
  { retries with
    spent := retries.spent + heartbeats
    ran := retries.ran + 1
    failed? := if published then retries.failed?
      else some (retries.failed?.elim size (min size)) }

/-- `retries` after one that did not run. -/
def skip (retries : Retries) : Retries := { retries with skipped := retries.skipped + 1 }

end Retries

end CertiLeanCertify
