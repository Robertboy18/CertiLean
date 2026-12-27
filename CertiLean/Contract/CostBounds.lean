/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import Lean

/-! # Checked iteration for reference-count bounds across calls -/

@[expose] public section

namespace CertiLean.CostBounds

/-- One bound per module member. An absent entry denotes zero. -/
abbrev Table := List (Lean.Name × Nat)

/-- Starting with a tentative table, propagate costs through one layer
of calls per round. Only the check on the whole module admits a table.
A cycle whose required bound keeps increasing exhausts the search. -/
def solve? (check : Table → Bool) (step : Table → Option Table)
    (table : Table) (rounds : Nat) : Option Table :=
  if check table then some table
  else match rounds with
    | 0 => none
    | n + 1 => (step table).bind fun next => solve? check step next n

/-- The search only proposes costs. Its result passes the same check
regardless of how the proposals were computed or how many rounds ran. -/
theorem solve?_checked {check : Table → Bool} {step : Table → Option Table}
    {start table : Table} {rounds : Nat} (found : solve? check step start rounds = some table) :
    check table = true := by
  induction rounds generalizing start with
  | zero | succ n ih =>
    rw [solve?] at found
    split at found
    · cases Option.some.inj found
      assumption
    · first
      | contradiction
      | obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp found
        exact ih checked

end CertiLean.CostBounds
