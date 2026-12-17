/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeafLet

/-!
# Tests for the source side of an extern call `let` with big-number leaves

* `binaryPrims`: the source model's primitives whose calls are the `Source.Model.Prim` steps on two
  arguments; `binaryPrims_prim`: its calls meet the premise `prim` of `LeafCovered.primLet`.
* `natAdd_primLet`: `LeafCovered.primLet` at the `let y := Nat.add a b` of two locals holding
  `2 ^ 62`, whose sum is a fresh big number (one example).
-/
namespace CertiLeanTest.Heap.CoveredLeafLet

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime CertiLean.Source.Model

/-- The source model's primitives whose calls are the `Prim` steps on two arguments. -/
def binaryPrims : Primitives :=
  { prims with
    call := (fun name values state finalState result =>
      Prim name values state finalState result ∧ values.length = 2) }

/-- The calls of `binaryPrims` are `Prim` steps that never return their one argument. -/
theorem binaryPrims_prim (name : Name) :
    ∀ (values : List Value) (state finalState : State) (result : Value),
      binaryPrims.call name values state finalState result →
        Prim name values state finalState result ∧ ¬ (finalState = state ∧ values = [result]) :=
  fun _ _ _ _ ⟨step, two⟩ => ⟨step, fun ⟨_, single⟩ => by subst single; simp at two⟩

/-- The state with the locals `a` and `b` holding `2 ^ 62`. -/
def operands : State :=
  (State.empty.write ⟨`a⟩ (.tagged (2 ^ 62))).write ⟨`b⟩ (.tagged (2 ^ 62))

/-- `let y := Nat.add a b`. -/
def natAddLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := mkConst ``Nat,
    value := .fap ``Nat.add #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }

/-- `LeafCovered.primLet` at `natAddLet` from `operands`, with no owned local and no frame: the
`let` allocates a big number and ends in a state where `y` is `LeafCovered`. -/
theorem natAdd_primLet :
    ∃ finalState result,
      EvalLet (model binaryPrims) operands natAddLet.type natAddLet.value finalState result ∧
        LeafCovered (([⟨`y⟩] : List FVarId).filterMap (finalState.write ⟨`y⟩ result).read ++ [])
          (finalState.write ⟨`y⟩ result) := by
  have step : Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] operands
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
    .natAdd (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.natMPZ (by decide))
  have evaluation : EvalLet (model binaryPrims) operands natAddLet.type natAddLet.value
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
    have aRead : (model binaryPrims).read operands ⟨`a⟩ = some (Value.tagged (2 ^ 62)) := by
      simp [model, operands, State.read_write]
    have bRead : (model binaryPrims).read operands ⟨`b⟩ = some (Value.tagged (2 ^ 62)) := by
      simp [model, operands, State.read_write]
    .fullApply (.cons (.fvar aRead) (.cons (.fvar bRead) .nil)) ⟨step, rfl⟩
  have empty : LeafCovered [] State.empty :=
    ⟨⟨Source.Ownership.Invariant.Rel.refl _, fun _ _ h => by simp [State.empty, Heap.empty] at h,
        fun _ _ _ h => by simp [State.empty, Heap.empty] at h, fun _ h => by simp at h⟩,
      fun _ _ h => by simp [State.empty, Heap.empty] at h,
      fun _ _ h => by simp [State.empty, Heap.empty] at h⟩
  have base : LeafCovered [] operands :=
    ⟨(empty.1.write _ _).write _ _, (empty.2.1.write _ _).write _ _, empty.2.2⟩
  refine ⟨_, _, evaluation, LeafCovered.primLet (owned := []) (frame := []) (headroom := 1)
    rfl (binaryPrims_prim ``Nat.add) Nat.one_pos (fun _ h => by simp at h) base ?_ evaluation⟩
  intro _ _ lookup
  simp [operands, State.write_heap, State.empty, Heap.empty] at lookup

end CertiLeanTest.Heap.CoveredLeafLet
