/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.CellStaticReached
import CertiLeanTest.Certify.WarmCellInitial

/-!
# The warm tables at a reached memory, at a certified module

An instance of `Closing.Input.cellStaticReached` at the module of `labelNest`
(`CertiLeanTest.Certify.WarmCellInitial`), which reads one ground static, the string `"label"`,
and one once cell, at the stored value `lean_box(2)`: the kernel passes the same checks as at
`labelNest_cellInitialRuns`, and there is a memory reached from the initial world with statics
by the stores of the cell, at every code map, where the tables of the module's members are warm
(`Closing.TablesWarm`), the caller premise of the module's counted warm claims at reached memories.
So that premise holds at a nonempty table of once cells. This is one example; the theorem is the
library theorem for every module whose tables pass the checks.
-/

namespace CertiLeanTest.Certify.CellStaticReached

open Lean
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLeanTest.Certify.WarmCellInitial

/-- A memory reached from the initial world with statics of `labelNest`'s program by the stores
of its once cell, with the tagged scalar `2` stored, where the tables of the module are warm. -/
theorem labelNest_cellStaticReached :
    ∃ address allocation objects memory,
      (∀ entry ∈ labelNest.certified.tables_cells,
        Closing.groundCellValue labelNest.certified.tables_statics address (fun _ => .tagged 2)
          entry.1 = .tagged 2) ∧
        (∀ code, ClosureStaticReached labelNest.certified.input.program code
          (Closing.groundCellReserved labelNest.certified.input.program.input
            labelNest.certified.tables_statics address labelNest.certified.tables_cells) allocation
          (GroundStatics.initialSourceOf allocation.sourceNext objects) memory) ∧
        Closing.TablesWarm
          [labelNest.certified.input,
            labelNest.certified.callee.CertiLeanTest.Certify.WarmCellInitial.nestWide.input]
          labelNest.certified.input.program.input labelNest.certified.tables_statics
          labelNest.certified.tables_cells
          (Closing.groundCellValue labelNest.certified.tables_statics address fun _ => .tagged 2)
          (Closing.groundCellReserved labelNest.certified.input.program.input
            labelNest.certified.tables_statics address labelNest.certified.tables_cells) allocation
          memory :=
  Closing.Input.cellStaticReached (input := labelNest.certified.input)
    (names := [(`CertiLeanTest.Certify.WarmCellInitial.labelNest._closed_0,
      "lp_certiLean_CertiLeanTest_Certify_WarmCellInitial_labelNest___closed__0")])
    (strings := [(`CertiLeanTest.Certify.WarmCellInitial.labelNest._closed_0, "label")])
    (cellValue := fun _ => .tagged 2) (chunk := fun _ => .int64) rfl
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (fun _ _ => by
      rw [OnceStatics.slotChunk_of_isObject (value := .tagged 2) trivial]
      exact Nat.le_refl _)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (Closing.cellTargets_of_words (cellValue := fun _ => .tagged 2) fun _ _ =>
      .inr ⟨2, rfl, by decide⟩)

/-- The table of once cells of `labelNest`'s module is not empty. -/
example : labelNest.certified.tables_cells ≠ [] := by
  rw [← List.length_pos_iff]
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms labelNest_cellStaticReached

end CertiLeanTest.Certify.CellStaticReached
