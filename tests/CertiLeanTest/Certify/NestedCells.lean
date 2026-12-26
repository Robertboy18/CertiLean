/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# Once cells whose initializers read other once cells

`Std.Time.Month.instOfNatOrdinal._aux_1` reads the once cells of the closed terms
`instOfNatOrdinal._aux_1._closed_0` (the `Int` 1) and `_closed_4` (12). The initializer of
`_closed_4` adds the cells `_closed_3` and `_closed_0`, that of `_closed_3` subtracts `_closed_0`
from `_closed_2`, and that of `_closed_2` adds `_closed_0` and `_closed_1` (11): a closure of five
cells, two of them read by three initializers. certify proves the claim of the reader at a reached
memory with every cell of the closure stored (`EndToEnd.CountedNestedCellRuns`, with no premise on
the arguments): the leaves by the call route, each other initializer by its own claim on the
contract module route under `f.certified.initAt.<c>` with the source run of its body.
`NestedCells.SecondDecision` and `NestedCells.Once` have the readers whose claim comes from a second
decision, on the counted route and on the once route.
-/

namespace CertiLean.Tactic.NestedCellsTests

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Month.instOfNatOrdinal._aux_1

/-- The claim of `instOfNatOrdinal._aux_1` from a reached memory with the closure stored, with no
premise on the arguments. -/
example : ∃ runtime initRuntime projectionIds initIds primitives entries members pointers closure
    inits cellValue,
    EndToEnd.CountedNestedCellRuns Std.Time.Month.instOfNatOrdinal._aux_1.certified.program
      runtime initRuntime projectionIds initIds primitives entries members pointers
      Std.Time.Month.instOfNatOrdinal._aux_1.certified.cells closure inits cellValue
      Std.Time.Month.instOfNatOrdinal._aux_1.certified.function
      Std.Time.Month.instOfNatOrdinal._aux_1.certified.declaration
      Std.Time.Month.instOfNatOrdinal._aux_1.certified.code fun _ _ => True :=
  ⟨_, _, _, _, _, _, _, _, _, _, _,
    Std.Time.Month.instOfNatOrdinal._aux_1.certified.refines_initial_cells⟩

/-- The initializer of `_closed_4` has its own claim, at the cells it reads. -/
example : Lean.Name :=
  ``Std.Time.Month.instOfNatOrdinal._aux_1.certified.initAt.Std.Time.Month.instOfNatOrdinal._aux_1._closed_4.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Std.Time.Month.instOfNatOrdinal._aux_1.certified.refines_initial_cells

end CertiLean.Tactic.NestedCellsTests
