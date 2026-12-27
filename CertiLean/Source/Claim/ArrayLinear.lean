/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ArrayMarkCall

/-! # Counted operations on array marks

Propagation retains the original `ArrayMarkOp` rule. An explicit mark
requires one owner. The Lean function returns its argument. The target
must perform the actual write and preserve the carrier invariant. In
particular the counted mark rule does not allow the copy or panic path.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The counted table extends the previously registered propagation rule.
The original table and the direct inline claims are unchanged. -/
inductive ArrayHeaderOp where
  | propagate
  | linear
  deriving DecidableEq

namespace ArrayHeaderOp

def all : List ArrayHeaderOp := [.propagate, .linear]

theorem mem_all (op : ArrayHeaderOp) : op ∈ all := by cases op <;> simp [all]

def name : ArrayHeaderOp → Name
  | .propagate => ArrayMarkOp.propagate.name
  | .linear => ``Array.markLinear

def symbol : ArrayHeaderOp → String
  | .propagate => ArrayMarkOp.propagate.symbol
  | .linear => "lean_array_mark_linear"

def dropped : ArrayHeaderOp → List Bool
  | .propagate => ArrayMarkOp.propagate.dropped
  | .linear => [true, false]

/-- Lean 4.37.0, `lean.h` lines 1153–1162. Only the branch where the
runtime returns the same array is admitted. The caller tie records the
physical update, which is unobservable in the Lean definition. -/
def Mark (args : List Value) (s t : State) (r : Value) : Prop :=
  ∃ α a o n c xs, args = [α, .heap a] ∧ s.heap a = some o ∧ o.payload = .array n c xs ∧
    o.header.references = .singleThreaded 1 ∧ t = s ∧ r = .heap a

def Step : ArrayHeaderOp → List Value → State → State → Value → Prop
  | .propagate => ArrayMarkOp.propagate.Step
  | .linear => Mark

theorem Step.result {op : ArrayHeaderOp} {vs s t r} (step : op.Step vs s t r) :
    t = s ∧ r ∈ vs := by
  cases op with
  | propagate =>
    obtain ⟨_, _, _, _, rfl, -, -, rfl, rfl⟩ := step
    exact ⟨rfl, by simp⟩
  | linear =>
    obtain ⟨_, _, _, _, _, _, rfl, -, -, -, rfl, rfl⟩ := step
    exact ⟨rfl, by simp⟩

theorem Step.heap {op : ArrayHeaderOp} {vs s t r} (step : op.Step vs s t r) :
    ∃ a, r = .heap a := by
  cases op with
  | propagate =>
    obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := step
    exact ⟨_, rfl⟩
  | linear =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ := step
    exact ⟨_, rfl⟩

theorem Step.unique {op : ArrayHeaderOp} {vs s t u r q} (left : op.Step vs s t r)
    (right : op.Step vs s u q) : t = u ∧ r = q := by
  cases op with
  | propagate => exact ArrayMarkOp.Step.unique (op := .propagate) left right
  | linear =>
    obtain ⟨_, _, _, _, _, _, rfl, -, -, -, rfl, rfl⟩ := left
    obtain ⟨_, _, _, _, _, _, same, -, -, -, rfl, rfl⟩ := right
    cases same
    exact ⟨rfl, rfl⟩

theorem name_inj {a b : ArrayHeaderOp} (same : a.name = b.name) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (Name.str.inj same).2 (by decide)
  · exact absurd (Name.str.inj same).2 (by decide)
  · rfl

def table : CallTable ArrayHeaderOp := ⟨name, symbol, dropped, Step, name_inj⟩

/-- Every original registration has exactly the same Lean name, C symbol,
erasure mask and source relation. -/
theorem preserves (old : ArrayMarkOp) :
    table.name .propagate = ArrayMarkOp.table.name old ∧
    table.symbol .propagate = ArrayMarkOp.table.symbol old ∧
    table.dropped .propagate = ArrayMarkOp.table.dropped old ∧
    table.Step .propagate = ArrayMarkOp.table.Step old := by
  cases old
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The only new calls are exclusive marks. No earlier call changes. -/
theorem call_iff {f vs s t r} :
    table.Call f vs s t r ↔ ArrayMarkOp.table.Call f vs s t r ∨
      f = ``Array.markLinear ∧ Mark vs s t r := by
  constructor
  · rintro ⟨op, same, step⟩
    cases op with
    | propagate => exact .inl ⟨.propagate, same, step⟩
    | linear => exact .inr ⟨same.symm, step⟩
  · rintro (⟨op, same, step⟩ | ⟨rfl, step⟩)
    · cases op
      exact ⟨.propagate, same, step⟩
    · exact ⟨.linear, rfl, step⟩

end ArrayHeaderOp
end CertiLean.Source.Model
