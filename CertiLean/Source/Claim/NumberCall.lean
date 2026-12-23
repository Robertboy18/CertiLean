/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Program.Ground.NameHash
import CertiLean.Source.Claim.ExactCall
import CertiLean.Runtime.RefCount.Leaf

/-!
# Source steps for externs on one number or two hashes

The input representation distinguishes the sign-extended `Int64` word, the tagged
or heap `Nat` and the boxed or tagged `Int`. The `ofNatLT` call carries an erased bound proof.

`mixHash` and `mixHash32` are `opaque` in Lean, so no theorem says what they return. Their steps
return `ToClight.mixHash64` and `ToClight.mixHash32`, the functions that the C bodies in `lean.h`
compute (`Runtime.Contract.MixHash`). That the compiled `mixHash` is this C function is an
assumption of the claims that use this table. The calls of `Source.Model.prims` have no such step.
-/

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The word sizes of the hashes that the runtime mixes. -/
inductive HashWord
  /-- The 64-bit hashes of `mixHash`. -/
  | w64
  /-- The 32-bit hashes of `mixHash32`. -/
  | w32
  deriving DecidableEq

namespace HashWord

/-- The two word sizes. -/
def all : List HashWord := [.w64, .w32]

/-- Every word size is listed. -/
theorem mem_all (w : HashWord) : w ∈ all := by
  cases w <;> simp [all]

/-- The Lean extern that mixes two hashes of this size. -/
def name : HashWord → Name
  | .w64 => ``mixHash
  | .w32 => ``mixHash32

/-- Its function in `lean.h`. -/
def symbol : HashWord → String
  | .w64 => "lean_uint64_mix_hash"
  | .w32 => "lean_uint32_mix_hash"

/-- The unboxed scalars that hold a hash of this size. -/
abbrev kind : HashWord → Source.ScalarKind
  | .w64 => .uint64
  | .w32 => .uint32

/-- The function that the C body computes. -/
def mix : (w : HashWord) → w.kind.Word → w.kind.Word → w.kind.Word
  | .w64 => EmitC.ToClight.mixHash64
  | .w32 => EmitC.ToClight.mixHash32

/-- A hash as an argument or a result of an impure call. -/
def scalar (w : HashWord) (a : w.kind.Word) : Value :=
  .scalar (w.kind.scalar a)

end HashWord

/-- Operations on one number, possibly followed by an erased proof, or on two hashes. -/
inductive NumberOp
  | trailingZeros
  | toInt
  | negSucc
  | ofNatLT
  | mixHash (w : HashWord)
  deriving DecidableEq

namespace NumberOp

/-- The operations in declaration order. -/
def all : List NumberOp :=
  [.trailingZeros, .toInt, .negSucc, .ofNatLT, .mixHash .w64, .mixHash .w32]

/-- Every operation has one of the listed cases. -/
theorem mem_all (op : NumberOp) : op ∈ all := by
  rcases op with _ | _ | _ | _ | (_ | _) <;> simp [all]

/-- The Lean extern, including the proof-taking conversion. -/
def name : NumberOp → Name
  | .trailingZeros => ``Int.trailingZeros
  | .toInt => ``Int64.toInt
  | .negSucc => ``Int.negSucc
  | .ofNatLT => ``UInt64.ofNatLT
  | .mixHash w => w.name

/-- The symbols emitted by Lean 4.37. -/
def symbol : NumberOp → String
  | .trailingZeros => "lean_int_trailing_zeros"
  | .toInt => "lean_int64_to_int_sint"
  | .negSucc => "lean_int_neg_succ_of_nat"
  | .ofNatLT => "lean_uint64_of_nat"
  | .mixHash w => w.symbol

/-- Only `UInt64.ofNatLT` omits a proof at its C call. -/
def dropped : NumberOp → List Bool
  | .ofNatLT => [false, true]
  | .mixHash _ => [false, false]
  | _ => [false]

/-- The distinct Lean declarations determine a unique operation. -/
theorem name_inj {op op' : NumberOp} (same : op.name = op'.name) : op = op' := by
  rcases op with _ | _ | _ | _ | (_ | _) <;> rcases op' with _ | _ | _ | _ | (_ | _) <;>
    first | rfl | exact absurd same (by decide +kernel)

/-- The integer arguments of `trailingZeros` may be MPZ objects. Its C result passes
through `size_t`. The `ofNatLT` branch erases its proof but keeps its bound. The two `Int`-valued
operations use Lean's small representation or allocate a fresh MPZ. Mixing two hashes returns
`HashWord.mix` of them and keeps the state. -/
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
  | .mixHash w, vs, s, s', r =>
    ∃ a b, vs = [w.scalar a, w.scalar b] ∧ s' = s ∧ r = w.scalar (w.mix a b)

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
  | mixHash w =>
    obtain ⟨_, _, -, rfl, -⟩ := step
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
  | mixHash w =>
    obtain ⟨a, b, rfl, rfl, rfl⟩ := left
    obtain ⟨c, d, same, rfl, rfl⟩ := right
    cases w <;> cases same <;> exact ⟨rfl, rfl⟩

/-- The number steps as a standard extern table. -/
def table : CallTable NumberOp := ⟨name, symbol, dropped, Step, name_inj⟩

end NumberOp
end CertiLean.Source.Model
