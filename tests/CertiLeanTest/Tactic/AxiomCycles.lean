/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public section

/-!
# Inductive types with an axiom in the type of a constructor

An inductive type and its constructors name each other. Every constant of this module depends on the axiom
`extra`. `CertiLeanTest.Tactic.Axioms` imports the module and checks that `#assert_axioms` finds it for each. The
table of axioms that Lean 4.37.0 writes for the module misses it for some, such as `Tree.nil`: which ones depends
on the order in which Lean meets the names.
-/

namespace CertiLeanTest.Tactic.AxiomCycles

/-- The axiom that the types use. -/
axiom extra : Nat

/-- Only the first constructor names the axiom. The others reach it through the type. -/
inductive Tree where
  | leaf (n : Fin extra)
  | next (t : Tree)
  | nil

mutual

/-- The first constructor names the axiom. -/
inductive Left where
  | mk (n : Fin extra) (r : Right)
  | nil

/-- Both constructors reach the axiom only through `Left`. -/
inductive Right where
  | mk (l : Left)
  | nil

end

/-- A nested type. -/
inductive Rose where
  | node (n : Fin extra) (ts : List Rose)
  | nil

/-- A structure, whose values can be taken apart without its constructor. -/
structure Pair where
  fst : Nat
  snd : Fin extra

theorem tree : Nonempty Tree := ⟨.next .nil⟩
theorem left : Nonempty Left := ⟨.nil⟩
theorem right : Nonempty Right := ⟨.nil⟩
theorem rose : Nonempty Rose := ⟨.nil⟩
theorem pair : Nonempty (Pair → Nat) := ⟨fun p => p.1⟩

end CertiLeanTest.Tactic.AxiomCycles
