/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Ground statics with an empty flexible array member

Lean 4.35's `emitGroundDecl` prints the flexible array member of a closure with no fixed
argument as `.m_objs = {}` and that of an empty array as `.m_data = {}`. `check.sh` compiles the
C that `lean -c` prints for this module with CompCert 3.18.
-/

/-- Addition of two natural numbers. -/
def addBoth (a b : Nat) : Nat := a + b

/-- An array holding one closure with no fixed argument (`.m_objs = {}`). -/
def bareFunctions : Array (Nat → Nat → Nat) := #[addBoth]

/-- An empty array (`.m_data = {}`). -/
def noStrings : Array String := #[]
