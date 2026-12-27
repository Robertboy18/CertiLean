/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.CallTable

/-!
# Reading ownership in the counted source model

`isExclusiveUnsafe` reads the count of the actual object. It cannot be described as
a function of a Lean value. A tagged object has no heap owners to compete with.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- Whether an object with this count has one owner. -/
def _root_.CertiLean.Runtime.RefCount.exclusive : CertiLean.Runtime.RefCount → Bool
  | .singleThreaded 1 => true
  | _ => false

/-- Heap ownership tests, returning an unboxed Boolean. -/
inductive OwnerOp where
  | exclusive
  deriving DecidableEq

namespace OwnerOp

def all : List OwnerOp := [.exclusive]

/-- The table lookup visits every ownership test. -/
theorem mem_all (op : OwnerOp) : op ∈ all := by
  cases op
  exact .head _

def name (_ : OwnerOp) : Name := ``isExclusiveUnsafe
def symbol (_ : OwnerOp) : String := "lean_is_exclusive_obj"

/-- Drop the type argument, retain the borrowed object. -/
def dropped (_ : OwnerOp) : List Bool := [true, false]

/-- Test the actual count. Shared, persistent and multithreaded objects return false. -/
def Step (_ : OwnerOp) (arguments : List Value) (state finalState : State) (result : Value) : Prop :=
  ∃ t v, arguments = [t, v] ∧ finalState = state ∧
    ((∃ n, v = .tagged n ∧ result = .scalar (.uint8 1)) ∨
      ∃ a o, v = .heap a ∧ state.heap a = some o ∧
        result = .scalar (.uint8 o.header.references.exclusive.toUInt8))

/-- Every step returns a byte and preserves the whole state. -/
theorem Step.result {op : OwnerOp} {vs s t r} (step : op.Step vs s t r) :
    t = s ∧ ∃ x, r = .scalar (.uint8 x) := by
  obtain ⟨_, _, -, same, call⟩ := step
  rcases call with ⟨_, -, rfl⟩ | ⟨_, _, -, -, rfl⟩ <;> exact ⟨same, _, rfl⟩

/-- The argument specifies an immediate or exactly one heap lookup. -/
theorem Step.unique {op : OwnerOp} {vs s t u x y} (left : op.Step vs s t x)
    (right : op.Step vs s u y) : t = u ∧ x = y := by
  obtain ⟨_, _, rfl, rfl, a⟩ := left
  obtain ⟨_, _, same, rfl, b⟩ := right
  cases same
  rcases a with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, found, rfl⟩ <;>
    rcases b with ⟨_, eq, rfl⟩ | ⟨_, _, eq, lookup, rfl⟩ <;> cases eq
  · exact ⟨rfl, rfl⟩
  · cases Option.some.inj (found.symm.trans lookup)
    exact ⟨rfl, rfl⟩

def table : CallTable OwnerOp :=
  ⟨name, symbol, dropped, Step, by intro a b _; cases a; cases b; rfl⟩

end OwnerOp
end CertiLean.Source.Model
