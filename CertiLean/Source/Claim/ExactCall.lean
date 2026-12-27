/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.NatCall

import all CertiLean.Source.Extern

/-!
# The exact quotients as a table of calls

`Nat.divExact a b h` and `Int.divExact a b h` take two numbers and a proof `h : b ∣ a`. The proof
is erased, so the impure arguments are `[va, vb, p]` with `p` any value. Their C functions
`lean_nat_div_exact` and `lean_int_div_exact` take the two numbers only: the C call drops the third
parameter.

* `ExactOp`: the two operations, with their Lean constants (`ExactOp.name`, injective by
  `ExactOp.name_inj`), C functions (`ExactOp.symbol`) and drop masks (`ExactOp.dropped`).
* `ExactOp.name_outside`: no name of the table is in `Source.primNames`, in the `Array` table or in
  the `Nat` table, so its calls are disjoint from those of `Source.Model.Prim`, `ArrayOp.table`
  and `NatCallOp.table`.
* `ExactOp.Step`: the source step. `va` and `vb` represent `a` and `b` with `b ∣ a`, and the
  result is `a / b`: the literal evaluation of `Nat.div` for `nat`, and for `int` the `IntResult`
  of `Int.ediv`, which is the C truncated quotient when `b ∣ a`. There is no step when `b ∤ a`.
* `ExactOp.Step.frame`, `ExactOp.Step.reads`, `ExactOp.Step.unique`: every step keeps the
  invariant, the locals and every object of the state, and it is deterministic.
* `ExactOp.name_ne_arrayOp`, `ExactOp.name_ne_natCallOp`: no name of the table is the name of
  an operation of the `Array` table or of the `Nat` table (`ExactOp.name_outside`).
  `ExactOp.call_of_withNatCalls`: so over every primitives `p`, a call of the name of an operation
  with the `Array` calls and the `Nat` calls is a call of `p`.
* `ExactOp.table`: the `CallTable` of the two operations.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The exact quotients. -/
inductive ExactOp
  /-- `Nat.divExact`, C `lean_nat_div_exact`. -/
  | nat
  /-- `Int.divExact`, C `lean_int_div_exact`. -/
  | int
  deriving DecidableEq

namespace ExactOp

/-- The Lean constant of the operation. -/
def name : ExactOp → Name
  | .nat => ``Nat.divExact
  | .int => ``Int.divExact

/-- The C function of the operation. -/
def symbol : ExactOp → String
  | .nat => "lean_nat_div_exact"
  | .int => "lean_int_div_exact"

/-- The parameters that the C call drops: the third one, the erased proof of `b ∣ a`. -/
def dropped (_ : ExactOp) : List Bool :=
  [false, false, true]

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The name of an operation determines the operation. -/
theorem name_inj {op op' : ExactOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide +kernel)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- No name of the table is a name of `Source.primNames`, of the `Array` table or of the `Nat`
table. -/
theorem name_outside (op : ExactOp) : op.name ∉ primNames ∧ op.name ∉ ArrayOp.all.map ArrayOp.name ∧
    op.name ∉ NatCallOp.all.map NatCallOp.name := by
  cases op <;> decide +kernel

/-- The source step of the operation from `s` to `s'` with the result `r`, on the impure
arguments `[va, vb, p]`. `va` and `vb` represent `a` and `b` at `s` with `b ∣ a`, and `p` is any
value (the erased proof). For `nat` the step is the literal evaluation of `a / b` (`Nat.div`). For
`int` it is the `IntResult` of `a / b` (`Int.ediv`). -/
def Step : ExactOp → List Value → State → State → Value → Prop
  | .nat, vs, s, s', r => ∃ (a b : Nat) (va vb p : Value), vs = [va, vb, p] ∧ NatRep s a va ∧
      NatRep s b vb ∧ b ∣ a ∧ LiteralEvaluation RuntimeLimits.lean64 (.nat (a / b)) s s' r
  | .int, vs, s, s', r => ∃ (a b : Int) (va vb p : Value), vs = [va, vb, p] ∧ IntRep s a va ∧
      IntRep s b vb ∧ b ∣ a ∧ IntResult s (a / b) s' r

/-- **The frame of a step.** From a state with the invariant every step keeps the invariant and
the locals, does not lower `next`, and keeps every object of the state (its result is a tagged
number or one fresh object). -/
theorem Step.frame {op : ExactOp} {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (step : op.Step vs s s' r) :
    Inv s' ∧ (∀ x, s'.read x = s.read x) ∧ s.next ≤ s'.next ∧
      ∀ a o, s.heap a = some o → s'.heap a = some o := by
  cases op
  · obtain ⟨_, _, _, _, _, -, -, -, -, evaluation⟩ := step
    obtain ⟨-, grow, inv, reads⟩ := natLiteral_frame hs evaluation
    exact ⟨inv, reads, grow.1, grow.2⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, result⟩ := step
    obtain ⟨-, grow, inv, reads⟩ := result.frame hs
    exact ⟨inv, reads, grow.1, grow.2⟩

/-- **A step keeps the locals**, from every state. -/
theorem Step.reads {op : ExactOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x := by
  cases op
  · obtain ⟨_, _, _, _, _, -, -, -, -, evaluation⟩ := step
    cases evaluation <;> exact fun _ => rfl
  · obtain ⟨_, _, _, _, _, -, -, -, -, result⟩ := step
    rcases result with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact fun _ => rfl

/-- **A step is deterministic.** -/
theorem Step.unique {op : ExactOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (step₁ : op.Step vs s s₁ r₁) (step₂ : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op
  · obtain ⟨a, b, va, vb, p, rfl, ha, hb, -, evaluation⟩ := step₁
    obtain ⟨a', b', va', vb', p', same, ha', hb', -, evaluation'⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : va = va' ∧ vb = vb' ∧ p = p' := by simpa using same
    obtain rfl := ha.unique ha'
    obtain rfl := hb.unique hb'
    exact evaluation.deterministic evaluation'
  · obtain ⟨a, b, va, vb, p, rfl, ha, hb, -, result⟩ := step₁
    obtain ⟨a', b', va', vb', p', same, ha', hb', -, result'⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : va = va' ∧ vb = vb' ∧ p = p' := by simpa using same
    obtain rfl := ha.unique ha'
    obtain rfl := hb.unique hb'
    exact result.unique result'

/-- No name of the table is the name of an operation of the `Array` table. -/
theorem name_ne_arrayOp (op : ExactOp) (op' : ArrayOp) : op.name ≠ op'.name := fun same =>
  (name_outside op).2.1 (same ▸ List.mem_map_of_mem (ArrayOp.mem_all op'))

/-- No name of the table is the name of an operation of the `Nat` table. -/
theorem name_ne_natCallOp (op : ExactOp) (op' : NatCallOp) : op.name ≠ op'.name := fun same =>
  (name_outside op).2.2 (same ▸ List.mem_map_of_mem (NatCallOp.mem_all op'))

/-- **No name of the table has an `Array` call or a `Nat` call**: over every primitives `p`, a
call of the name `f` of an operation (`named`) with the `Array` calls and the `Nat` calls is a
call of `p` (`ExactOp.name_ne_arrayOp`, `ExactOp.name_ne_natCallOp`). -/
theorem call_of_withNatCalls {p : Primitives} {op : ExactOp} {f : Name} (named : f = op.name)
    {vs : List Value} {s s' : State} {r : Value}
    (call : p.withArrayCalls.withNatCalls.call f vs s s' r) : p.call f vs s s' r :=
  CallTable.call_of_withTable (T := ArrayOp.table)
    (fun op' same => op.name_ne_arrayOp op' (same.trans named).symm)
    (CallTable.call_of_withTable (T := NatCallOp.table)
      (fun op' same => op.name_ne_natCallOp op' (same.trans named).symm) call)

end ExactOp

/-- The table of the exact quotients. -/
def ExactOp.table : CallTable ExactOp :=
  ⟨ExactOp.name, ExactOp.symbol, ExactOp.dropped, ExactOp.Step, ExactOp.name_inj⟩

end CertiLean.Source.Model
