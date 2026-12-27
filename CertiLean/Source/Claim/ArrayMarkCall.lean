/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ArrayCall

/-!
# The identity action of array mark propagation

At the array table's clear memory layout, `Array.propagateMark` borrows the first
array and returns the second. The abstract source header need not encode the
concrete mark. The counted refinement obtains that byte from the read tie.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The operation whose clear branch can be used with ordinary array operations. -/
inductive ArrayMarkOp where
  | propagate
  deriving DecidableEq

namespace ArrayMarkOp

def all : List ArrayMarkOp := [.propagate]

/-- The table search covers the operation. -/
theorem mem_all (op : ArrayMarkOp) : op ∈ all := by
  cases op; exact .head _

def name (_ : ArrayMarkOp) : Name := ``Array.propagateMark
def symbol (_ : ArrayMarkOp) : String := "lean_array_propagate_mark"

/-- Only the two type arguments of `Array.propagateMark` are erased. -/
def dropped (_ : ArrayMarkOp) : List Bool := [true, true, false, false]

/-- The address holds an array. Neither its count nor its abstract mark is restricted. -/
def ArrayAt (s : State) (a : Address) : Prop :=
  ∃ o n c xs, s.heap a = some o ∧ o.payload = .array n c xs

/-- The source call is the identity on the destination, including when the arrays alias. -/
def Step (_ : ArrayMarkOp) (vs : List Value) (s t : State) (r : Value) : Prop :=
  ∃ α β a b, vs = [α, β, .heap a, .heap b] ∧ ArrayAt s a ∧ ArrayAt s b ∧ t = s ∧ r = .heap b

/-- The fourth argument determines the result, and the heap is unchanged. -/
theorem Step.unique {op : ArrayMarkOp} {vs s t u r q} (left : op.Step vs s t r)
    (right : op.Step vs s u q) : t = u ∧ r = q := by
  obtain ⟨_, _, _, _, rfl, -, -, rfl, rfl⟩ := left
  obtain ⟨_, _, _, _, eq, -, -, rfl, rfl⟩ := right
  cases eq
  exact ⟨rfl, rfl⟩

/-- The single operation is unambiguous. -/
theorem name_inj {a b : ArrayMarkOp} (_ : a.name = b.name) : a = b := by
  cases a; cases b; rfl

def table : CallTable ArrayMarkOp := ⟨name, symbol, dropped, Step, name_inj⟩

end ArrayMarkOp
end CertiLean.Source.Model
