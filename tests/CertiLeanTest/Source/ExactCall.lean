/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim.ExactCall

/-!
# Examples of the steps of the exact quotients

The step of each operation of `ExactOp.table` is inhabited: `Nat.divExact 6 3 p` and
`Int.divExact (-6) 3 p` step, for every value `p` of the erased proof, at every state. With
`2 ∤ 7` there is no step. The names of the table are outside the primitives and the other two
tables (`ExactOp.name_outside`).
-/

open Lean CertiLean.Runtime CertiLean.Source.Model

/-- `Nat.divExact 6 3 p` steps to the tagged `2`. -/
example (s : State) (p : Value) : ExactOp.Step .nat [.tagged 6, .tagged 3, p] s s (.tagged 2) :=
  ⟨6, 3, _, _, p, rfl, .inl ⟨by decide, rfl⟩, .inl ⟨by decide, rfl⟩, by decide,
    .natImmediate (by decide)⟩

/-- `Int.divExact (-6) 3 p` steps to the tagged payload of `-2`, the word `2 ^ 32 - 2`. -/
example (s : State) (p : Value) :
    ExactOp.Step .int [.tagged 4294967290, .tagged 3, p] s s (.tagged 4294967294) :=
  ⟨-6, 3, _, _, p, rfl, .inl ⟨by decide, rfl⟩, .inl ⟨by decide, rfl⟩, by decide,
    .inl ⟨by decide, rfl, rfl⟩⟩

/-- `Nat.divExact 7 2 p` has no step: `2` does not divide `7`. -/
example (s s' : State) (p r : Value) : ¬ExactOp.Step .nat [.tagged 7, .tagged 2, p] s s' r := by
  rintro ⟨a, b, va, vb, q, same, ha, hb, dvd, -⟩
  obtain ⟨rfl, rfl, rfl⟩ : va = .tagged 7 ∧ vb = .tagged 2 ∧ q = p := by simpa using same.symm
  obtain rfl := ha.unique (show NatRep s 7 (.tagged 7) from .inl ⟨by decide, rfl⟩)
  obtain rfl := hb.unique (show NatRep s 2 (.tagged 2) from .inl ⟨by decide, rfl⟩)
  exact absurd dvd (by decide)

/-- The table's step is `ExactOp.Step`. Its C call drops the erased proof, and its names are those
of the core. -/
example : ExactOp.table.Step = ExactOp.Step ∧ ExactOp.table.dropped = ExactOp.dropped ∧
    ExactOp.dropped .int = [false, false, true] ∧ ExactOp.name .nat = ``Nat.divExact ∧
    ExactOp.symbol .int = "lean_int_div_exact" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `Int.divExact` is not a primitive and not an operation of the `Array` or the `Nat` table. -/
example : ``Int.divExact ∉ CertiLean.Source.primNames ∧
    ``Int.divExact ∉ ArrayOp.all.map ArrayOp.name ∧
      ``Int.divExact ∉ NatCallOp.all.map NatCallOp.name :=
  ExactOp.name_outside .int
