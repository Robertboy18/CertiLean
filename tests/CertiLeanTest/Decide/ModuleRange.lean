/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Decide

/-!
# Observing a range through the public API

The imported implementation of `Array.range` is hidden. The proof checks
the selected indices without evaluating the array itself.
-/

namespace CertiLean.Tactic.DecideTests.ModuleRange

public theorem mapped : ((Array.range 1000000).map (fun i => 3 * i + 2)).any (· == 14) = true := by
  certified_decide +fast

public theorem clipped : (Array.range 10).all (· != 10) (start := 8) (stop := 20) = true := by
  certified_decide +fast

public theorem reversed : (Array.range 10).any (fun _ => true) (start := 8) (stop := 3) = false := by
  certified_decide +fast

public theorem pastEnd : (Array.range 10).any (fun _ => true) (start := 11) = false := by
  certified_decide +fast

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms mapped clipped reversed pastEnd

-- The public equations suffice even though a module hides the body of Array.range.
public theorem evenSlice :
    ((Array.range 96).extract 12 90).filter (· % 2 == 0) = Array.range' 12 39 2 := by
  certified_decide +fast

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms evenSlice

end CertiLean.Tactic.DecideTests.ModuleRange
