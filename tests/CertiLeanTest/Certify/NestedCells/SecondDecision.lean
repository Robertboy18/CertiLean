/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# Once cells with nested initializers in a second decision

`Std.Time.Month.Quarter.ofMonth` has the claim with its closure of once cells stored
(`EndToEnd.CountedNestedCellRuns`, as in `NestedCells`) from its decision without the inline-closure
header (both decisions are LP64). A claim taken from the second decision is stated of the program of
that decision, `f.certified.again.program`, and of its function, declaration and code under
`f.certified.again`; every claim of the first decision is kept, with its statement, beside it.
-/

namespace CertiLean.Tactic.NestedCellsTests

/-! `Std.Time.Month.Quarter.ofMonth` reads `_closed_1`, the negation of the cell `_closed_0` (3).
Its first decision is at the inline-closure header, where the contract module route takes no `Int`
arithmetic without counted drops, so that the initializer of `_closed_1` has no claim there; the
decision without the inline-closure header (both decisions are LP64) gives the claim from the cells
stored. -/

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Month.Quarter.ofMonth

/-- The claim of `Quarter.ofMonth` from a reached memory with its closure stored, with no premise on
the arguments, from the second decision. -/
example : ∃ runtime initRuntime projectionIds initIds primitives entries members pointers closure
    inits cellValue,
    EndToEnd.CountedNestedCellRuns Std.Time.Month.Quarter.ofMonth.certified.again.program
      runtime initRuntime projectionIds initIds primitives entries members pointers
      Std.Time.Month.Quarter.ofMonth.certified.cells closure inits cellValue
      Std.Time.Month.Quarter.ofMonth.certified.again.function
      Std.Time.Month.Quarter.ofMonth.certified.again.declaration
      Std.Time.Month.Quarter.ofMonth.certified.again.code fun _ _ => True :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, Std.Time.Month.Quarter.ofMonth.certified.refines_initial_cells⟩

/-- `Quarter.ofMonth` keeps the claim of its first decision at a warm memory, stated of the program
of that decision. -/
example : ∀ value : Lean.Name → CertiLean.CompCert.V318.Concrete.Runtime.SourceValue,
    (∀ entry ∈ Std.Time.Month.Quarter.ofMonth.certified.cells,
      CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) →
    EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines
      Std.Time.Month.Quarter.ofMonth.certified.program
      [Std.Time.Month.Quarter.ofMonth.certified.input]
      Std.Time.Month.Quarter.ofMonth.certified.module_statics
      Std.Time.Month.Quarter.ofMonth.certified.cells value
      ([Std.Time.Month.Quarter.ofMonth.certified.input].map EndToEnd.Closing.Input.declaration)
      Std.Time.Month.Quarter.ofMonth.certified.function
      Std.Time.Month.Quarter.ofMonth.certified.declaration
      Std.Time.Month.Quarter.ofMonth.certified.code :=
  Std.Time.Month.Quarter.ofMonth.certified.refines

/-- `Quarter.ofMonth` keeps the claim of its first decision at a reached memory, at the identifiers
of the inline-closure header. -/
example : ∀ value : Lean.Name → CertiLean.CompCert.V318.Concrete.Runtime.SourceValue,
    (∀ entry ∈ Std.Time.Month.Quarter.ofMonth.certified.cells,
      CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) →
    ∃ runtime primitives entries warm,
      EndToEnd.CountedStaticReachedRuns Std.Time.Month.Quarter.ofMonth.certified.program runtime
        CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
        primitives entries warm
        Std.Time.Month.Quarter.ofMonth.certified.function
        Std.Time.Month.Quarter.ofMonth.certified.declaration
        Std.Time.Month.Quarter.ofMonth.certified.code fun _ _ => True :=
  fun value typed =>
    ⟨_, _, _, _, Std.Time.Month.Quarter.ofMonth.certified.refines_reached value typed⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Std.Time.Month.Quarter.ofMonth.certified.refines_initial_cells

end CertiLean.Tactic.NestedCellsTests
