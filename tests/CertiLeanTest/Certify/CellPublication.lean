/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.CellPublication
import CertiLean.Tactic.Axioms

/-! # Audit both sides of cold publication and the foreign answer premise -/

open CertiLean.EndToEnd.CellPublication

#assert_axioms not_markCell not_markCell_of_make no_foreign_step no_memory_mark
