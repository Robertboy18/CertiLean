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
`Std.Time.Month.Quarter.ofMonth` has that claim from its decision without the inline-closure header
(both decisions are LP64), and `Std.Time.Month.instInhabitedOrdinal` the claim of the once route
with its closure stored, from the same second decision. A claim taken from the second decision is
stated of the program of that decision, `f.certified.again.program`, and of its function,
declaration and code under `f.certified.again`; every claim of the first decision is kept, with its
statement, beside it.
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

/-! `Std.Time.Month.instInhabitedOrdinal` is on the once route. It reads `_closed_4`, whose closure
has eight cells: `_closed_0` subtracts the cell of the `Int` 1 from itself, `_closed_1` and
`_closed_3` take `Int.emod` by the cell of 12 and are certified on the counted route, the others
add cells. The claim of the once route from the initial memory with the closure stored
(`EndToEnd.OnceNestedCellRuns`) takes each initializer at the runtime of its own claim. Its
initializers are certified within the decision of the reader, under at most three quarters of the
heartbeats left to it (`ContractCells.bounded`). At the default limit that is too few for a reader of
that closure, and the decision keeps its claims without the cells stored, as for
`Std.Time.Month.Ordinal.january`. -/

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Month.Ordinal.january

/-- At the default limit `january` keeps its claim at a warm memory, stated of the program of its
first decision. -/
example : ∀ value : Lean.Name → CertiLean.Runtime.Value,
    (∀ entry ∈ Std.Time.Month.Ordinal.january.certified.cells,
      CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) →
    EndToEnd.OnceCallRefines Std.Time.Month.Ordinal.january.certified.program
      { cells := Std.Time.Month.Ordinal.january.certified.cells.map
          fun entry => (entry.1, entry.2.2),
        value }
      Std.Time.Month.Ordinal.january.certified.function
      Std.Time.Month.Ordinal.january.certified.declaration
      Std.Time.Month.Ordinal.january.certified.code :=
  Std.Time.Month.Ordinal.january.certified.refines

/-- At the default limit `january` keeps its cold claim: from the cold memory of the cell
`instInhabitedOrdinal._closed_4` that it reads, at every initializer run that refines the
initializer of that cell. -/
example : ∀ value : Lean.Name → CertiLean.Runtime.Value,
    CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType
        (value `Std.Time.Month.instInhabitedOrdinal._closed_4) (Lean.Expr.const `tobj []) →
      (value `Std.Time.Month.instInhabitedOrdinal._closed_4).IsObject →
      ∀ initFunction : CertiLean.CompCert.V318.Clight.Function,
        List.lookup
            (EmitC.LP64ClightContext.sourceIdentifier
              "_init_l_Std_Time_Month_instInhabitedOrdinal___closed__4")
            Std.Time.Month.Ordinal.january.certified.input.evaluation.lowered.definitions =
          some (.function (.internal initFunction)) →
        ∀ initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value →
            Prop,
          EndToEnd.ObjectInitRefines Std.Time.Month.Ordinal.january.certified.program initFunction
              initRun (Lean.Expr.const `tobj []) →
            EndToEnd.OnceCellsCallRefines Std.Time.Month.Ordinal.january.certified.program
              { cells := [(`Std.Time.Month.instInhabitedOrdinal._closed_4,
                  EmitC.LP64ClightContext.sourceIdentifier
                    "l_Std_Time_Month_instInhabitedOrdinal___closed__4",
                  EmitC.LP64ClightContext.sourceIdentifier
                    "l_Std_Time_Month_instInhabitedOrdinal___closed__4_once")],
                value }
              (EndToEnd.onceInitsAt `Std.Time.Month.instInhabitedOrdinal._closed_4 initRun)
              Std.Time.Month.Ordinal.january.certified.function
              Std.Time.Month.Ordinal.january.certified.declaration
              Std.Time.Month.Ordinal.january.certified.code :=
  Std.Time.Month.Ordinal.january.certified.refines_cold

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
-- The eight initializers of the closure take about 175000 heartbeats, more than three quarters of
-- the default limit, so the claim with the closure stored needs a higher one.
set_option maxHeartbeats 400000 in
certilean Std.Time.Month.instInhabitedOrdinal

/-- The claim of `instInhabitedOrdinal` from the initial memory with its closure stored, from the
second decision. -/
example : ∃ declarations initRuntime initIds closure inits cellValue,
    EndToEnd.OnceNestedCellRuns Std.Time.Month.instInhabitedOrdinal.certified.again.program
      declarations initRuntime initIds Std.Time.Month.instInhabitedOrdinal.certified.cells closure
      inits cellValue Std.Time.Month.instInhabitedOrdinal.certified.again.function
      Std.Time.Month.instInhabitedOrdinal.certified.again.declaration
      Std.Time.Month.instInhabitedOrdinal.certified.again.code :=
  ⟨_, _, _, _, _, _, Std.Time.Month.instInhabitedOrdinal.certified.refines_initial_cells⟩

/-- `instInhabitedOrdinal` keeps the claim of its first decision at a warm memory, stated of the
program of that decision. -/
example : ∀ value : Lean.Name → CertiLean.Runtime.Value,
    (∀ entry ∈ Std.Time.Month.instInhabitedOrdinal.certified.cells,
      CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) →
    EndToEnd.OnceCallRefines Std.Time.Month.instInhabitedOrdinal.certified.program
      { cells := Std.Time.Month.instInhabitedOrdinal.certified.cells.map
          fun entry => (entry.1, entry.2.2),
        value }
      Std.Time.Month.instInhabitedOrdinal.certified.function
      Std.Time.Month.instInhabitedOrdinal.certified.declaration
      Std.Time.Month.instInhabitedOrdinal.certified.code :=
  Std.Time.Month.instInhabitedOrdinal.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Std.Time.Month.instInhabitedOrdinal.certified.refines_initial_cells

end CertiLean.Tactic.NestedCellsTests
