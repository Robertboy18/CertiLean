/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean

/-!
# The simp set of the header-function tactic

`header_simp` is the simp set of `header_exec` and `header_computes` (`Simulation.Rows.Basic`):
the header checker `execStmt?`, the scalar operations of the concrete model, the Clight
transcriptions of the `lean.h` functions (`Runtime.Header.Inline.UInt`) and the lemmas that
relate the words of the concrete model to the Lean operations at each width
(`Simulation.Rows.Word`). It is declared here, apart from its members, because a simp attribute
can only be used in the modules that import the one that registers it.
-/

@[expose] public section

/-- The definitions and lemmas that `header_exec` and `header_computes` unfold and rewrite
with. -/
register_simp_attr header_simp
