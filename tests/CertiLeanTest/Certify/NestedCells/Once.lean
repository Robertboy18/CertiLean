/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# Once cells with nested initializers on the once route

`Std.Time.Month.instInhabitedOrdinal` has the claim of the once route with its closure of once cells
stored, from its decision without the inline-closure header, as `Quarter.ofMonth` in
`NestedCells.SecondDecision`; `Std.Time.Month.Ordinal.january`, whose initializers do not fit in the
default limit, keeps the claims of its first decision.
-/

namespace CertiLean.Tactic.NestedCellsTests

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
