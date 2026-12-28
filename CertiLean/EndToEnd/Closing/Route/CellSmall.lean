/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellReplay

import all CertiLean.Source.Readback

/-! # Small scalar operations during initialization

Traversal helpers often repeat a comparison and update a tagged index.
Check these steps before looking through every primitive table. Overflow,
heap values and unrecognized operations still use the supplied handler.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source.Model Stored

/-- Evaluate a pair of tagged naturals. The small bounds guard both
operands and any result that could require an allocation. -/
private def smallNat (f : Name) (x y : Nat) : Option Value := do
  if x < bound ∧ y < bound then
    if f = ``Nat.add ∧ x + y < bound then return .tagged (x + y)
    if f = ``Nat.sub then return .tagged (x - y)
    if f = ``Nat.decLt then return .scalar (.uint8 (decide (x < y)).toUInt8)
    if f = ``Nat.decLe then return .scalar (.uint8 (decide (x ≤ y)).toUInt8)
    if f = ``Nat.decEq then return .scalar (.uint8 (decide (x = y)).toUInt8)
  none

/-- Each small result is the value of the corresponding source primitive,
and the state is unchanged. -/
private theorem smallNat_eq (s : State) {f : Name} {x y : Nat} {v : Value}
    (ok : smallNat f x y = some v) :
    prim? f [.tagged x, .tagged y] s = some (s, v) := by
  unfold smallNat at ok
  split at ok <;> try contradiction
  rename_i bounds
  obtain ⟨left, right⟩ := bounds
  split at ok
  · rename_i h
    obtain ⟨rfl, sum⟩ := h
    cases ok
    change (natOf? s (.tagged x)).bind (fun a =>
      (natOf? s (.tagged y)).map fun b => natResult? s (a + b)) = _
    simp [natOf?, left, right, natResult?, sum]
    rfl
  split at ok
  · subst f
    cases ok
    have sub := Nat.lt_of_le_of_lt (Nat.sub_le x y) left
    change (natOf? s (.tagged x)).bind (fun a =>
      (natOf? s (.tagged y)).map fun b => natResult? s (a - b)) = _
    simp [natOf?, left, right, natResult?, sub]
    rfl
  split at ok
  · subst f
    cases ok
    change (natOf? s (.tagged x)).bind (fun a =>
      (natOf? s (.tagged y)).map fun b => (s, boolVal (decide (a < b)))) = _
    simp [natOf?, left, right]
    rfl
  split at ok
  · subst f
    cases ok
    change (natOf? s (.tagged x)).bind (fun a =>
      (natOf? s (.tagged y)).map fun b => (s, boolVal (decide (a ≤ b)))) = _
    simp [natOf?, left, right]
    rfl
  split at ok <;> try contradiction
  subst f
  cases ok
  change (natOf? s (.tagged x)).bind (fun a =>
    (natOf? s (.tagged y)).map fun b => (s, boolVal (decide (a = b)))) = _
  simp [natOf?, left, right]
  rfl

/-- Tagged loop indices, byte comparisons and code-point equality. -/
private def smallResult (f : Name) : List Value → Option Value
  | [.tagged a, .tagged b] => smallNat f a b
  | [.tagged a] =>
    if f = ``USize.ofNat ∧ a < bound then some (.scalar (.usize (UInt64.ofNat a))) else none
  | [.scalar (.uint8 a), .scalar (.uint8 b)] =>
    if f = ``UInt8.decLe then some (.scalar (.uint8 (decide (a ≤ b)).toUInt8)) else none
  | [.scalar (.uint32 a), .scalar (.uint32 b)] =>
    if f = ``UInt32.decEq then some (.scalar (.uint8 (decide (a = b)).toUInt8)) else none
  | _ => none

/-- The shortcut calls exactly the same primitive with the same arguments. -/
private theorem smallResult_eq (s : State) {f : Name} {vs : List Value} {v : Value}
    (ok : smallResult f vs = some v) : prim? f vs s = some (s, v) := by
  unfold smallResult at ok
  split at ok
  · exact smallNat_eq s ok
  · rename_i a
    split at ok <;> try contradiction
    rename_i h
    obtain ⟨rfl, small⟩ := h
    cases ok
    change (if a < bound then some (s, Value.scalar (.usize (UInt64.ofNat a))) else none) = _
    rw [ite_eq_left small]
  · split at ok <;> try contradiction
    subst f
    cases ok
    rfl
  · split at ok <;> try contradiction
    subst f
    cases ok
    rfl
  · contradiction

variable {σ : Type} [Stored σ]

/-- Read the cached cells first, including cells that shadow a primitive name. -/
@[no_expose] def smallSteps (leaf : Bool → (Name → Option Value) → Handler σ)
    (enabled : Bool) (stored : Name → Option Value) : Handler σ := fun f vs s =>
  match stored f, smallResult f vs with
  | none, some v => some (adopt s (addresses vs) (view s), v)
  | _, _ => leaf enabled stored f vs s

/-- The optimized primitive handler equals the ordinary handler at every call. -/
theorem smallSteps_eq : smallSteps (σ := σ) primitiveAt = primitiveAt := by
  funext enabled stored f vs s
  unfold smallSteps
  split
  · rename_i _ missing ok
    simp only [primitiveAt, primitive, missing, smallResult_eq _ ok]
  · rfl

/-- Checks of small scalar operations are valid both at the ordinary
source calls and at an extension with a different primitive handler. -/
theorem Basis.small (b : Basis) {u : CertiLean.CompCert.V318.Concrete.Runtime.CellUnit}
    {g : GlobalInfo} {stored : Name → Option Value}
    {leaf : Bool → (Name → Option Value) → Handler σ}
    (sound : b.Sound u g stored (leaf u.externs.on stored)) :
    b.Sound u g stored (smallSteps leaf u.externs.on stored) := by
  intro f vs s t v h
  unfold smallSteps at h
  split at h
  · rename_i w missing ok
    apply b.wider u g stored
    apply primitiveAt_sound
    simp only [primitiveAt, primitive, missing, smallResult_eq _ ok]
    exact h
  · exact sound h

end CertiLean.EndToEnd.CellReplay
