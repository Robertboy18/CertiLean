/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.ExactCall
import CertiLean.Runtime.RefCount.Leaf

/-!
# Source steps for unary number externs

The input representation distinguishes the sign-extended `Int64` word, the tagged
or heap `Nat` and the boxed or tagged `Int`. The `ofNatLT` call carries an erased bound proof.
-/

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- Operations on one number, possibly followed by an erased proof. -/
inductive NumberOp
  | trailingZeros
  | toInt
  | negSucc
  | ofNatLT
  deriving DecidableEq

namespace NumberOp

/-- The operations in declaration order. -/
def all : List NumberOp := [.trailingZeros, .toInt, .negSucc, .ofNatLT]

/-- Every operation has one of the listed cases. -/
theorem mem_all (op : NumberOp) : op ∈ all := by
  cases op <;> simp [all]

/-- The Lean extern, including the proof-taking conversion. -/
def name : NumberOp → Name
  | .trailingZeros => ``Int.trailingZeros
  | .toInt => ``Int64.toInt
  | .negSucc => ``Int.negSucc
  | .ofNatLT => ``UInt64.ofNatLT

/-- The symbols emitted by Lean 4.37. -/
def symbol : NumberOp → String
  | .trailingZeros => "lean_int_trailing_zeros"
  | .toInt => "lean_int64_to_int_sint"
  | .negSucc => "lean_int_neg_succ_of_nat"
  | .ofNatLT => "lean_uint64_of_nat"

/-- Only `UInt64.ofNatLT` omits a proof at its C call. -/
def dropped : NumberOp → List Bool
  | .ofNatLT => [false, true]
  | _ => [false]

/-- The distinct Lean declarations determine a unique operation. -/
theorem name_inj {op op' : NumberOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide +kernel)

/-- The integer arguments of `trailingZeros` may be MPZ objects. Its C result passes
through `size_t`. The `ofNatLT` branch erases its proof but keeps its bound. The two `Int`-valued
operations use Lean's small representation or allocate a fresh MPZ. -/
def Step : NumberOp → List Value → State → State → Value → Prop
  | .trailingZeros, vs, s, s', r =>
    ∃ i v, vs = [v] ∧ IntRep s i v ∧ i.trailingZeros < 2 ^ 64 ∧
      LiteralEvaluation RuntimeLimits.lean64 (.nat i.trailingZeros) s s' r
  | .toInt, vs, s, s', r =>
    ∃ w : UInt64, vs = [.scalar (.uint64 w)] ∧ IntResult s w.toInt64.toInt s' r
  | .negSucc, vs, s, s', r =>
    ∃ n v kept, vs = [v] ∧ NatRep s n v ∧ ReferenceDecrement v 1 true false none s kept ∧
      IntResult kept (Int.negSucc n) s' r
  | .ofNatLT, vs, s, s', r =>
    ∃ n v proof, vs = [v, proof] ∧ NatRep s n v ∧
      ∃ h : n < UInt64.size, s' = s ∧ r = .scalar (.uint64 (UInt64.ofNatLT n h))

/-- Reading a local variable is unaffected by the allocation of a number. -/
theorem Step.reads {op : NumberOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x := by
  have built {i : Int} {kept : State} (result : IntResult kept i s' r) : ∀ x, s'.read x = kept.read x := by
    rcases result with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact fun _ => rfl
  cases op with
  | trailingZeros =>
    obtain ⟨_, _, -, -, -, result⟩ := step
    cases result <;> exact fun _ => rfl
  | toInt => obtain ⟨_, -, result⟩ := step; exact built result
  | negSucc =>
    obtain ⟨_, _, _, -, -, drop, result⟩ := step
    exact fun id => (built result id).trans (drop.preserves_read id)
  | ofNatLT =>
    obtain ⟨_, _, _, -, -, _, rfl, -⟩ := step
    exact fun _ => rfl

/-- The arguments and heap determine both the returned number and the final state. -/
theorem Step.unique {op : NumberOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (left : op.Step vs s s₁ r₁) (right : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op with
  | trailingZeros =>
    obtain ⟨i, v, rfl, a, -, ha⟩ := left
    obtain ⟨j, w, same, b, -, hb⟩ := right
    cases same
    obtain rfl := a.unique b
    exact ha.deterministic hb
  | toInt =>
    obtain ⟨w, rfl, a⟩ := left
    obtain ⟨v, same, b⟩ := right
    cases same
    exact a.unique b
  | negSucc =>
    obtain ⟨n, v, s, rfl, rep, drop, a⟩ := left
    obtain ⟨m, w, t, same, rep', drop', b⟩ := right
    cases same
    obtain rfl := rep.unique rep'
    rcases rep with ⟨-, rfl⟩ | ⟨-, addr, obj, rfl, lookup, payload⟩
    · cases drop; cases drop'; exact a.unique b
    · have leaf : obj.payload.synchronousChildren? = some [] := by rw [payload]; rfl
      obtain rfl := (drop.leaf_state lookup leaf).trans (drop'.leaf_state lookup leaf).symm
      exact a.unique b
  | ofNatLT =>
    obtain ⟨n, v, p, rfl, a, _, rfl, rfl⟩ := left
    obtain ⟨m, w, q, same, b, _, rfl, rfl⟩ := right
    cases same
    obtain rfl := a.unique b
    exact ⟨rfl, rfl⟩

/-- The number steps as a standard extern table. -/
def table : CallTable NumberOp := ⟨name, symbol, dropped, Step, name_inj⟩

end NumberOp
end CertiLean.Source.Model
