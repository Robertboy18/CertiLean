/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import CertiLeanTest.Tactic.AxiomCycles

/-! A public proof whose value reaches an axiom through a private import. -/

namespace CertiLeanTest.Tactic.AxiomImport

private noncomputable def hidden := AxiomCycles.extra

/-- The client sees the type, but neither the body nor its dependency. -/
public noncomputable def value : Nat := hidden

/-- The proof uses reflexivity. Its statement still depends on the imported axiom. -/
public theorem eq : value = value := rfl

end CertiLeanTest.Tactic.AxiomImport
