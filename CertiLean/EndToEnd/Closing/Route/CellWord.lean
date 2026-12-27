/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.BuilderRuns
public import CertiLean.EndToEnd.Closing.Route.RunStatic
public import CertiLean.Simulation.Rows.SizeShift

/-! # Executable size words for initializer replay

Heap array indices use 64-bit words on LP64. The ordinary source rows
check the target width against Lean's opaque platform primitive. Compute
the same operations on words and prove their agreement for that target.
-/

public section

namespace CertiLean.EndToEnd.CellReplay.SizeWord

open Lean CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open CertiLean.Tactic

/-- An arithmetic or bitwise operation on a pair of machine indices. -/
private structure Binary where
  name : Name
  apply : UInt64 → UInt64 → UInt64
  sound : System.Platform.numBits = 64 → ∀ x y : UInt64,
    rowCall? name [.scalar (.usize x), .scalar (.usize y)] =
      some (.scalar (.usize (apply x y)))

/-- Reuse the header simulation on the two arguments. The lookup fact
fixes the extern's name, argument types and result type. -/
private def binary (name : Name) (op : USize → USize → USize)
    (raw : UInt64 → UInt64 → UInt64)
    (proof : System.Platform.numBits = 64 → ∀ a b : USize,
      (op a b).toUInt64 = raw a.toUInt64 b.toUInt64)
    (lookup : ∀ x y : UInt64, rowCall? name [.scalar (.usize x), .scalar (.usize y)] =
      (if System.Platform.numBits = 64 then some (op x.toUSize y.toUSize).toUInt64 else none).map
        (fun z => Value.scalar (.usize z))) : Binary where
  name := name
  apply := raw
  sound bits x y := by
    rw [lookup, ite_eq_left bits, proof bits, Header.UInt64.toUSize_toUInt64 bits,
      Header.UInt64.toUSize_toUInt64 bits]
    rfl

/-- The arithmetic, bitwise and shift rows of the size word. -/
private def operations : List Binary := [
  binary ``USize.add USize.add UInt64.add
    Header.USize.toUInt64_add (fun _ _ => rfl),
  binary ``USize.sub USize.sub UInt64.sub
    Header.USize.toUInt64_sub (fun _ _ => rfl),
  binary ``USize.mul USize.mul UInt64.mul
    Header.USize.toUInt64_mul (fun _ _ => rfl),
  binary ``USize.div USize.div UInt64.div
    (fun _ => Header.USize.toUInt64_div) (fun _ _ => rfl),
  binary ``USize.mod USize.mod UInt64.mod
    (fun _ => Header.USize.toUInt64_mod) (fun _ _ => rfl),
  binary ``USize.land USize.land UInt64.land
    (fun _ => Header.USize.toUInt64_land) (fun _ _ => rfl),
  binary ``USize.lor USize.lor UInt64.lor
    (fun _ => Header.USize.toUInt64_lor) (fun _ _ => rfl),
  binary ``USize.xor USize.xor UInt64.xor
    (fun _ => Header.USize.toUInt64_xor) (fun _ _ => rfl),
  binary ``USize.shiftLeft USize.shiftLeft UInt64.shiftLeft
    Header.USize.toUInt64_shiftLeft_of_numBits (fun _ _ => rfl),
  binary ``USize.shiftRight USize.shiftRight UInt64.shiftRight
    Header.USize.toUInt64_shiftRight_of_numBits (fun _ _ => rfl)]

/-- Detect a possible platform-dependent operation before trying the extra check. -/
def supports (f : Name) : Bool :=
  f == ``UInt64.toUSize || f == ``USize.decLt || f == ``USize.decLe || f == ``USize.decEq ||
    operations.any (·.name == f)

/-- A word used as an index has the same bits on this target. -/
private theorem toUSize (bits : System.Platform.numBits = 64) (x : UInt64) :
    rowCall? ``UInt64.toUSize [.scalar (.uint64 x)] = some (.scalar (.usize x)) := by
  change ((if System.Platform.numBits = 64 then some x.toUSize.toUInt64 else none).map
    (fun z => Value.scalar (.usize z))) = _
  rw [ite_eq_left bits, Header.UInt64.toUSize_toUInt64 bits]
  rfl

/-- Evaluate just the recognized word operations, on their exact argument types. -/
def call (f : Name) : List Value → Option Value
  | [.scalar (.uint64 x)] => if f = ``UInt64.toUSize then some (.scalar (.usize x)) else none
  | [.scalar (.usize x), .scalar (.usize y)] => do
    if f = ``USize.decLt then return .scalar (.uint8 (decide (x < y)).toUInt8)
    if f = ``USize.decLe then return .scalar (.uint8 (decide (x ≤ y)).toUInt8)
    if f = ``USize.decEq then return .scalar (.uint8 (decide (x = y)).toUInt8)
    let op ← operations.find? (·.name == f)
    return .scalar (.usize (op.apply x y))
  | _ => none

/-- On LP64 a size comparison is a comparison of the same two 64-bit words. -/
private theorem comparison (bits : System.Platform.numBits = 64)
    {f : Name} {x y : UInt64} {p q : Prop} [Decidable p] [Decidable q]
    (same : p ↔ q)
    (row : rowCall? f [.scalar (.usize x), .scalar (.usize y)] =
      (if System.Platform.numBits = 64 then some (decide p).toUInt8 else none).map
        (fun z => Value.scalar (.uint8 z))) :
    rowCall? f [.scalar (.usize x), .scalar (.usize y)] =
      some (.scalar (.uint8 (decide q).toUInt8)) := by
  rw [row, ite_eq_left bits]
  simp [same]

/-- Every recognized result is the result of the actual source row on LP64. -/
theorem call_sound (bits : System.Platform.numBits = 64) {f : Name} {vs : List Value}
    {v : Value} (h : call f vs = some v) : rowCall? f vs = some v := by
  unfold call at h
  split at h
  · split at h <;> try contradiction
    subst f
    exact (toUSize bits _).trans h
  · rename_i x y
    split at h
    · subst f
      rw [← h]
      exact comparison bits (p := x.toUSize < y.toUSize)
        (by rw [← USize.toUInt64_lt, Header.UInt64.toUSize_toUInt64 bits,
          Header.UInt64.toUSize_toUInt64 bits]) rfl
    split at h
    · subst f
      rw [← h]
      exact comparison bits (p := x.toUSize ≤ y.toUSize)
        (by rw [← USize.toUInt64_le, Header.UInt64.toUSize_toUInt64 bits,
          Header.UInt64.toUSize_toUInt64 bits]) rfl
    split at h
    · subst f
      rw [← h]
      exact comparison bits (p := x.toUSize = y.toUSize)
        (by rw [← USize.toUInt64_inj, Header.UInt64.toUSize_toUInt64 bits,
          Header.UInt64.toUSize_toUInt64 bits]) rfl
    obtain ⟨op, found, result⟩ := Option.bind_eq_some_iff.mp h
    have read := List.find?_some found
    have same : op.name = f := beq_iff_eq.mp read
    subst f
    exact (op.sound bits _ _).trans result
  · contradiction

open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)
open CertiLean.EmitC Stored
variable {σ : Type} [Stored σ]

/-- Check the existing cached-value table before taking a specialized
arithmetic step. An unrecognized call uses the ordinary primitive. -/
def step (externs : Bool) (stored : Name → Option Value) : Handler σ := fun f vs s =>
  match stored f, call f vs with
  | none, some v => some (adopt s (addresses vs) (view s), v)
  | _, _ => primitiveAt externs stored f vs s

/-- The specialization computes exactly the primitive it replaces. -/
theorem step_eq (bits : System.Platform.numBits = 64) (externs : Bool)
    (stored : Name → Option Value) :
    step (σ := σ) externs stored = primitiveAt externs stored := by
  funext f vs s
  unfold step
  split
  · rename_i v empty checked
    simp only [primitiveAt, primitive, empty, prim?, call_sound bits checked]
  · rfl

/-- Execute a whole sequence with LP64 size words, starting at the exact
addresses and objects of the static plan. -/
noncomputable def replay (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit) : Bool :=
  (runWith (fun u stored state =>
      body u stored (invokeUsing u (GlobalInfo.ofDecls u.calls) stored
        (step u.externs.on stored) (max fuel u.calls.length)) state u.code)
    fuel (names.map Prod.fst) (plan.value items names) (Cached.ofState plan.replayState) units).isSome

/-- A successful check is an execution of the original source programs,
including every actual initializer call and publication. -/
theorem replay_sound (bits : System.Platform.numBits = 64) {plan : StaticPlan}
    {items : List Surface.ExternalItem} {names : List (Name × String)}
    {fuel : Nat} {units : List CellUnit}
    (ok : replay plan items names fuel units = true) :
    fromPlan plan items names fuel units = true := by
  simp only [replay, step_eq bits] at ok
  exact ok

/-- Replay initializers with the program's code map and the closure
publication checks, including the checks after each explicit deletion. -/
noncomputable def builders (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit)
    (arities : CellUnit → GlobalInfo) : Bool :=
  (runWith (CellBuilder.cachedUsing (smallSteps step) plan.positions.length fuel arities) fuel
    (names.map Prod.fst) (plan.replayValue items names)
    (Cached.ofState plan.replayState) units).isSome

/-- The target-specific primitive preserves the entire checked builder execution. -/
theorem builders_sound (bits : System.Platform.numBits = 64) {plan : StaticPlan}
    {items : List Surface.ExternalItem} {names : List (Name × String)}
    {fuel : Nat} {units : List CellUnit} {arities : CellUnit → GlobalInfo}
    (ok : builders plan items names fuel units arities = true) :
    CellBuilder.check plan items names fuel units arities = true := by
  have same : step (σ := Cached) = primitiveAt := funext fun e => funext (step_eq bits e)
  rw [builders, same] at ok
  exact ok

end CertiLean.EndToEnd.CellReplay.SizeWord
