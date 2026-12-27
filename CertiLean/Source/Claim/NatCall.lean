/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Source.Forall2

import all CertiLean.Source.Extern

/-!
# The source steps of the exported `Nat` runtime functions

The primitives of the source model (`Source.Model.Prim`) are the functions whose C body is a
`static inline` function of `lean.h` or a header row. `Nat.shiftLeft`, `Nat.pow`, `Nat.gcd`,
`Nat.log2`, `Nat.powMod` and `Nat.pred` are neither. The C file calls `lean_nat_pow`, `lean_nat_gcd`,
`lean_nat_log2` and `lean_nat_powmod`, exported runtime functions (lean.h:1879-1883);
`lean_nat_shiftl`, a `static inline` wrapper of `lean.h` (lean.h:1891-1908) that returns the
shifted tagged number when the first argument is the tagged `0`, or when both arguments are tagged
and the result is a tagged number, and otherwise calls the exported runtime function
`lean_nat_big_shiftl` (lean.h:1877); and `lean_nat_pred`, a `static inline` function of `lean.h`
(lean.h:3792-3794) that returns `lean_nat_sub` of its argument and the tagged `1`. None of the six
is a header row: the checked program
declares each as an external, called on every tuple of arguments. This module gives their
source steps in a table outside `Source.primNames`, in the namespace of the model, as
`ArrayCall.lean` does for the `Array` externs:

* `NatCallOp`: the table, with the Lean constant (`name`), the C function (`symbol`), the number of
  arguments (`arity`), the function on numbers (`apply`) and the guard of each operation
  (`Guard`). `NatCallOp.Step`: on values that represent the numbers `ns` (`NatRep`, pointwise)
  with `op.Guard ns`, the literal evaluation of `op.apply ns` (a tagged number below `2 ^ 63`, one
  fresh MPZ object from `2 ^ 63` on).
  The guards: `a = 0` or `b < 2 ^ 32` for `lean_nat_shiftl`, a base at most one or an exponent
  below `2 ^ 32` for `lean_nat_pow`, every argument for `lean_nat_gcd`, `lean_nat_log2` and
  `lean_nat_pred`, and a nonzero modulus
  with an exponent below `2 ^ 32` for `lean_nat_powmod` (`Nat.powMod b e 0` is `b ^ e`, so the
  modulus `0` is left out). A guard is a sufficient domain of the model, not an exact description
  of the arguments on which the runtime function returns: the contract of the runtime function
  (`Contract.NatCall.family`, trusted, docs/TRUST.md) states its result on the guard and nothing
  outside it, and outside the guard there is no source step, so a claim over source runs says
  nothing about a call there. `guard_ones`: every guard holds at ones, at the arity of its
  operation.
* `NatCallOp.names_facts`: the names of the table are distinct and in neither `Source.primNames`
  nor the `Array` table (`ArrayOp.all`).
* `NatCallOp.table`, `Primitives.withNatCalls p`: the table as a `CallTable` (its C calls drop no
  parameter) and the primitives `p` with its calls added (`Primitives.withTable`). At
  `Source.Model.prims` with the `Array` calls or without them a call of the name of an operation is
  exactly its step (`call_withNatCalls_prims`, `call_withArrayCalls_withNatCalls`, from
  `CallTable.call_withTable_of_stuck`); a name outside the tables has no call
  (`not_call_withNatCalls_prims`).
* `NatCallOp.Step.frame`, `NatCallOp.Step.reads`, `NatCallOp.Step.unique`: every step keeps the
  invariant, does not lower `next`, keeps every object of the state and the locals (the locals
  from every state), and is deterministic. Each is one proof for every operation.
* `NatCallOp.call_of_withArrayCalls`: over every `p`, a call of the name of an operation with
  the `Array` calls is a call of `p`.
* `NatCallOp.not_closedCall_withArrayCalls`: over `p.withArrayCalls` the name of an operation that
  has no call in `p` has no closed call. Over `p.withNatCalls` it is a step of the operation
  (`CallTable.step_of_closedCall`, as for every table).
* `NatCallOp.name_ne_arrayOp`: no name of the table is the name of an operation of the `Array`
  table, so at such a name a call or a closed call outside `P` over `p.withNatCalls` is one over
  `p` (`CallTable.call_of_withTable`, `CallTable.closedCall_of_withTable`).

Proof scope: none by itself. These are the source half of the external call of `op.symbol` under
the contract `Contract.NatCall.family.entry op`, for every operation `op` of the table.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The `Nat` functions whose C function is an exported runtime function, or a function of `lean.h`
that calls one, with no header row. -/
inductive NatCallOp
  | shiftLeft
  | pow
  | gcd
  | log2
  | powMod
  | pred
  deriving DecidableEq, Repr

namespace NatCallOp

/-- Every operation of the table. -/
def all : List NatCallOp := [.shiftLeft, .pow, .gcd, .log2, .powMod, .pred]

/-- Every operation is in `all`. -/
theorem mem_all (op : NatCallOp) : op ∈ all := by
  cases op <;> simp [all]

/-- The Lean constant of each operation. -/
def name : NatCallOp → Name
  | .shiftLeft => ``Nat.shiftLeft
  | .pow => ``Nat.pow
  | .gcd => ``Nat.gcd
  | .log2 => ``Nat.log2
  | .powMod => ``Nat.powMod
  | .pred => ``Nat.pred

/-- The C function of each operation (its `@[extern]` name). -/
def symbol : NatCallOp → String
  | .shiftLeft => "lean_nat_shiftl"
  | .pow => "lean_nat_pow"
  | .gcd => "lean_nat_gcd"
  | .log2 => "lean_nat_log2"
  | .powMod => "lean_nat_powmod"
  | .pred => "lean_nat_pred"

/-- The number of arguments of each operation. -/
def arity : NatCallOp → Nat
  | .log2 | .pred => 1
  | .powMod => 3
  | _ => 2

/-- The number that each operation returns on the numbers of its arguments. -/
def apply : NatCallOp → List Nat → Nat
  | .shiftLeft, [a, b] => a <<< b
  | .pow, [a, b] => a ^ b
  | .gcd, [a, b] => a.gcd b
  | .log2, [a] => a.log2
  | .powMod, [b, e, m] => b.powMod e m
  | .pred, [a] => a.pred
  | _, _ => 0

/-- The guard of each operation, the numbers of the arguments on which the model gives its step:
`a = 0` or `b < 2 ^ 32` for `lean_nat_shiftl`, `a ≤ 1` or `b < 2 ^ 32` for `lean_nat_pow`,
every argument for `lean_nat_gcd`, `lean_nat_log2` and `lean_nat_pred`, and a nonzero modulus with
an exponent below `2 ^ 32` for `lean_nat_powmod`; never at another number of arguments. A sufficient
domain, on which the trusted contract of the runtime function states its result, not an exact
description of the arguments on which the runtime function returns. -/
def Guard : NatCallOp → List Nat → Prop
  | .shiftLeft, [a, b] => a = 0 ∨ b < 2 ^ 32
  | .pow, [a, b] => a ≤ 1 ∨ b < 2 ^ 32
  | .gcd, [_, _] => True
  | .log2, [_] => True
  | .powMod, [_, e, m] => 0 < m ∧ e < 2 ^ 32
  | .pred, [_] => True
  | _, _ => False

/-- Every guard holds at ones. -/
theorem guard_ones (op : NatCallOp) : op.Guard (List.replicate op.arity 1) := by
  cases op <;> simp [Guard, arity]

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The names of the table (`all.map name`) are distinct, and none is a name of `Source.primNames`
or of the `Array` table, so the calls of the table are disjoint from the calls of
`Source.Model.Prim` and of `ArrayCall`. -/
theorem names_facts : (all.map name).Nodup ∧
    ∀ f ∈ all.map name, f ∉ primNames ∧ f ∉ ArrayOp.all.map ArrayOp.name := by
  decide +kernel

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The name of an operation determines the operation. -/
theorem name_inj {op op' : NatCallOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide +kernel)

/-- No name of the table is a name of `Source.primNames`. -/
theorem name_not_mem (op : NatCallOp) : op.name ∉ primNames :=
  (names_facts.2 _ (List.mem_map_of_mem (mem_all op))).1

/-- No name of the table is a name of the `Array` table. -/
theorem name_not_mem_array (op : NatCallOp) : op.name ∉ ArrayOp.all.map ArrayOp.name :=
  (names_facts.2 _ (List.mem_map_of_mem (mem_all op))).2

/-- The source step of the operation `op` from `s` to `s'` with the result `r`, on the impure
arguments `vs`: values that represent the numbers `ns` at `s` (`NatRep`, pointwise) within the
guard (`op.Guard ns`), and the literal evaluation of `op.apply ns` from `s` to `s'` with the result
`r`. -/
def Step (op : NatCallOp) (vs : List Value) (s s' : State) (r : Value) : Prop :=
  ∃ ns, List.Forall₂ (fun v n => NatRep s n v) vs ns ∧ op.Guard ns ∧
    LiteralEvaluation RuntimeLimits.lean64 (.nat (op.apply ns)) s s' r

end NatCallOp

/-- The table of the exported `Nat` runtime functions: the operations `NatCallOp`, whose C calls
drop no parameter. -/
def NatCallOp.table : CallTable NatCallOp :=
  ⟨NatCallOp.name, NatCallOp.symbol, fun op => List.replicate op.arity false, NatCallOp.Step,
    NatCallOp.name_inj⟩

/-- The primitives `p` with the calls of the `Nat` table added to its calls. -/
def _root_.CertiLean.Runtime.Primitives.withNatCalls (p : Primitives) : Primitives :=
  p.withTable NatCallOp.table

/-- **At the source model a call of an exported `Nat` function of the table is its step**: no
name of the table has a `Prim` step (`NatCallOp.name_not_mem`). -/
theorem call_withNatCalls_prims (op : NatCallOp) {vs : List Value} {s s' : State} {r : Value} :
    prims.withNatCalls.call op.name vs s s' r ↔ op.Step vs s s' r :=
  CallTable.call_withTable_of_stuck NatCallOp.table op fun _ _ _ _ =>
    Prim.not_of_not_mem op.name_not_mem

/-- **The same with the `Array` calls**: at `Source.Model.prims` with the `Array` calls and then
the `Nat` calls, a call of `op.name` is exactly a step of `op`, since no name of the table is a
name of the `Array` table (`NatCallOp.name_not_mem_array`). -/
theorem call_withArrayCalls_withNatCalls (op : NatCallOp) {vs : List Value} {s s' : State}
    {r : Value} : prims.withArrayCalls.withNatCalls.call op.name vs s s' r ↔ op.Step vs s s' r :=
  CallTable.call_withTable_of_stuck NatCallOp.table op fun _ _ _ _ =>
    not_call_withArrayCalls_prims op.name_not_mem op.name_not_mem_array

/-- **A name outside the tables has no call.** At `Source.Model.prims` with the `Nat` calls, a
name that is neither in `Source.primNames` nor a name of the `Nat` table has no call. -/
theorem not_call_withNatCalls_prims {f : Name} (prim : f ∉ primNames)
    (nat : f ∉ NatCallOp.all.map NatCallOp.name) {vs : List Value} {s s' : State} {r : Value} :
    ¬ prims.withNatCalls.call f vs s s' r := by
  rintro (call | ⟨op, rfl, -⟩)
  · exact Prim.not_of_not_mem prim call
  · exact nat (List.mem_map_of_mem (NatCallOp.mem_all op))

namespace NatCallOp

/-- **The frame of a step.** From a state with the invariant every step keeps the invariant and
the locals, does not lower `next`, and keeps every object of the state (its result is a tagged
number or one fresh object). -/
theorem Step.frame {op : NatCallOp} {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (step : op.Step vs s s' r) :
    Inv s' ∧ (∀ x, s'.read x = s.read x) ∧ s.next ≤ s'.next ∧
      ∀ a o, s.heap a = some o → s'.heap a = some o := by
  obtain ⟨_, -, -, evaluation⟩ := step
  obtain ⟨-, grow, inv, reads⟩ := natLiteral_frame hs evaluation
  exact ⟨inv, reads, grow.1, grow.2⟩

/-- **A step keeps the locals**, from every state. -/
theorem Step.reads {op : NatCallOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x := by
  obtain ⟨_, -, -, evaluation⟩ := step
  cases evaluation <;> exact fun _ => rfl

/-- **A step is deterministic.** -/
theorem Step.unique {op : NatCallOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (step₁ : op.Step vs s s₁ r₁) (step₂ : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  obtain ⟨ns, reps, -, evaluation⟩ := step₁
  obtain ⟨ns', reps', -, evaluation'⟩ := step₂
  obtain rfl := List.Forall₂.unique (fun rep rep' => rep.unique rep') reps reps'
  exact evaluation.deterministic evaluation'

/-- No name of the table is the name of an operation of the `Array` table
(`NatCallOp.name_not_mem_array`). -/
theorem name_ne_arrayOp (op : NatCallOp) (op' : ArrayOp) : op.name ≠ op'.name := fun same =>
  op.name_not_mem_array (same ▸ List.mem_map_of_mem (ArrayOp.mem_all op'))

/-- **No name of the table has an `Array` call**: over every primitives `p`, a call of the name
of an operation with the `Array` calls is a call of `p` (`NatCallOp.name_ne_arrayOp`). -/
theorem call_of_withArrayCalls {p : Primitives} (op : NatCallOp) {vs : List Value} {s s' : State}
    {r : Value} (call : p.withArrayCalls.call op.name vs s s' r) : p.call op.name vs s s' r :=
  CallTable.call_of_withTable (T := ArrayOp.table)
    (fun op' same => op.name_ne_arrayOp op' same.symm) call

end NatCallOp

/-- **No closed call of an operation of the table with the `Array` calls.** Over the primitives
`p` with the `Array` calls, the name `f` of the operation `op` (`named`) that no declaration of `P`
has (`outside`) and that has no call in `p` (`stuck`) has no closed call: it would be a call of
`p` (`NatCallOp.call_of_withArrayCalls`). -/
theorem NatCallOp.not_closedCall_withArrayCalls {p : Primitives}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {enter : (model p).State → (model p).State}
    {leave : (model p).State → (model p).State → (model p).State} {op : NatCallOp} {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (named : f = op.name)
    (outside : ∀ d ∈ P, d.name ≠ f) (stuck : ∀ vs s s' r, ¬ p.call f vs s s' r) :
    ¬ Source.closedCall (rt := model p) P p.withArrayCalls.call enter leave f vs s s' r := by
  subst named
  exact fun call =>
    stuck _ _ _ _ (op.call_of_withArrayCalls (Source.prim_of_closedCall_outside outside call))

end CertiLean.Source.Model
