/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim.NatCall

section

/-!
# Tests for the source steps of the exported `Nat` runtime functions

`Nat.shiftLeft`, `Nat.pow`, `Nat.gcd`, `Nat.log2`, `Nat.powMod` and `Nat.pred` are outside
`Source.primNames`: their source
steps are the steps of the table of the exported `Nat` runtime functions (`NatCallOp`), one
definition for every operation. `Nat.shiftLeft 3 2` steps to the tagged `12` at every state, as a
call of the source model with the `Nat` calls and with the `Array` and the `Nat` calls (so the
guard of the step is satisfiable); `Nat.pow 2 10`, `Nat.gcd 12 18`, `Nat.log2 1024` and
`Nat.powMod 2 10 1000` step to the tagged `1024`, `6`, `10` and `24`; `Nat.pred` steps from `0` to `0`
and from the big number `2 ^ 63` to a tagged number; the guards of
`lean_nat_shiftl` and `lean_nat_powmod` hold and fail at concrete numbers; and a name outside the
tables (`Nat.lcm`) has no call.
-/

open Lean CertiLean CertiLean.Source CertiLean.Source.Model

namespace CertiLeanTest.Source.NatCall

/-- `Nat.shiftLeft 3 2` steps to the tagged `12`: the shift `2` is below `2 ^ 32`. -/
example (s : Runtime.State) :
    NatCallOp.Step .shiftLeft [.tagged 3, .tagged 2] s s (.tagged 12) :=
  ⟨[3, 2], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩) .nil),
    Or.inr (by decide), .natImmediate (by decide)⟩

/-- At the source model with the `Nat` calls, the call of `Nat.shiftLeft 3 2` is that step. -/
example (s : Runtime.State) :
    prims.withNatCalls.call ``Nat.shiftLeft [.tagged 3, .tagged 2] s s (.tagged 12) :=
  (call_withNatCalls_prims .shiftLeft).2
    ⟨[3, 2], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩) .nil),
      Or.inr (by decide), .natImmediate (by decide)⟩

/-- The same with the `Array` calls added first. -/
example (s : Runtime.State) :
    prims.withArrayCalls.withNatCalls.call ``Nat.shiftLeft [.tagged 3, .tagged 2] s s
      (.tagged 12) :=
  (call_withArrayCalls_withNatCalls .shiftLeft).2
    ⟨[3, 2], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩) .nil),
      Or.inr (by decide), .natImmediate (by decide)⟩

/-- `Nat.pow 2 10` steps to the tagged `1024`: the exponent `10` is below `2 ^ 32`. -/
example (s : Runtime.State) :
    prims.withNatCalls.call ``Nat.pow [.tagged 2, .tagged 10] s s (.tagged 1024) :=
  (call_withNatCalls_prims .pow).2
    ⟨[2, 10], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩) .nil),
      Or.inr (by decide : 10 < 2 ^ 32), .natImmediate (by decide)⟩

/-- `Nat.gcd 12 18` steps to the tagged `6`, on every pair. -/
example (s : Runtime.State) :
    prims.withNatCalls.call ``Nat.gcd [.tagged 12, .tagged 18] s s (.tagged 6) :=
  (call_withNatCalls_prims .gcd).2
    ⟨[12, 18], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩) .nil), trivial,
      .natImmediate (by decide)⟩

/-- `Nat.log2 1024` steps to the tagged `10`: one argument. -/
example (s : Runtime.State) :
    prims.withNatCalls.call ``Nat.log2 [.tagged 1024] s s (.tagged 10) :=
  (call_withNatCalls_prims .log2).2
    ⟨[1024], .cons (Or.inl ⟨by decide, rfl⟩) .nil, trivial, .natImmediate (by decide)⟩

/-- `Nat.powMod 2 10 1000` steps to the tagged `24`: the modulus `1000` is nonzero and the exponent
`10` is below `2 ^ 32`. -/
example (s : Runtime.State) :
    prims.withNatCalls.call ``Nat.powMod [.tagged 2, .tagged 10, .tagged 1000] s s (.tagged 24) :=
  (call_withNatCalls_prims .powMod).2
    ⟨[2, 10, 1000], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩)
      (.cons (Or.inl ⟨by decide, rfl⟩) .nil)), ⟨by decide, by decide⟩, .natImmediate (by decide)⟩

/-- `Nat.pred 0` steps to the tagged `0`. -/
example (s : Runtime.State) :
    prims.withNatCalls.call ``Nat.pred [.tagged 0] s s (.tagged 0) :=
  (call_withNatCalls_prims .pred).2
    ⟨[0], .cons (Or.inl ⟨by decide, rfl⟩) .nil, trivial, .natImmediate (by decide)⟩

/-- `Nat.pred` of the big number `2 ^ 63` steps to the tagged `2 ^ 63 - 1`. -/
example (s : Runtime.State) (a : Runtime.Address) (big : NatRep s (2 ^ 63) (.heap a)) :
    prims.withNatCalls.call ``Nat.pred [.heap a] s s (.tagged (2 ^ 63 - 1)) :=
  (call_withNatCalls_prims .pred).2
    ⟨[2 ^ 63], .cons big .nil, trivial, .natImmediate (by decide)⟩

/-- The guard of `lean_nat_powmod` fails at the modulus `0`: `Nat.powMod 2 10 0` has no step. -/
example : ¬ NatCallOp.powMod.Guard [2, 10, 0] := by simp [NatCallOp.Guard]

/-- The guard of `lean_nat_shiftl` (a shift below `2 ^ 32`, or of `0`) holds at a shift of `0` by
`2 ^ 40` and fails at a shift of `1` by `2 ^ 32`. -/
example : NatCallOp.shiftLeft.Guard [0, 2 ^ 40] := .inl rfl
example : ¬ NatCallOp.shiftLeft.Guard [1, 2 ^ 32] := by simp [NatCallOp.Guard]

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- `Nat.lcm` is in neither table, so it has no call at the source model with the `Nat`
calls. -/
example (s s' : Runtime.State) (r : Runtime.Value) :
    ¬ prims.withNatCalls.call ``Nat.lcm [.tagged 4, .tagged 6] s s' r :=
  not_call_withNatCalls_prims (by decide +kernel) (by decide +kernel)

end CertiLeanTest.Source.NatCall

end

section

/-!
# The two tables of the model as instances of `CallTable`

Scope: the laws of `Source.Model.CallTable` hold for every table; these examples are their
instances at the two tables of the model, `ArrayOp.table` and `NatCallOp.table`. The first four
are the statements of laws that the two table modules stated and proved once per table before
`CallTable` existed, each proved here from the generic law; the last pins fields of both tables.
-/

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- A closed call of an `Array` operation is its step (`CallTable.step_of_closedCall`). -/
example {p : Primitives} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {enter : (model p).State → (model p).State}
    {leave : (model p).State → (model p).State → (model p).State} {op : ArrayOp} {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (named : f = op.name)
    (outside : ∀ d ∈ P, d.name ≠ f) (stuck : ∀ vs s s' r, ¬ p.call f vs s s' r)
    (call : Source.closedCall (rt := model p) P p.withArrayCalls.call enter leave f vs s s' r) :
    op.Step vs s s' r :=
  CallTable.step_of_closedCall (T := ArrayOp.table) named outside stuck call

/-- A closed call of a `Nat` operation is its step (`CallTable.step_of_closedCall`). -/
example {q p : Primitives} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {enter : (model q).State → (model q).State}
    {leave : (model q).State → (model q).State → (model q).State} {op : NatCallOp} {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (named : f = op.name)
    (outside : ∀ d ∈ P, d.name ≠ f) (stuck : ∀ vs s s' r, ¬ p.call f vs s s' r)
    (call : Source.closedCall (rt := model q) P p.withNatCalls.call enter leave f vs s s' r) :
    op.Step vs s s' r :=
  CallTable.step_of_closedCall (T := NatCallOp.table) named outside stuck call

/-- At a name of no `Nat` operation there are only the calls of `p`
(`CallTable.call_of_withTable`). -/
example {p : Primitives} {f : Name} (nat : ∀ op : NatCallOp, op.name ≠ f) {vs : List Value}
    {s s' : State} {r : Value} (call : p.withNatCalls.call f vs s s' r) : p.call f vs s s' r :=
  CallTable.call_of_withTable (T := NatCallOp.table) nat call

/-- A closed call of a name of no `Nat` operation outside the module is a closed call over `p`
(`CallTable.closedCall_of_withTable`). -/
example {q p : Primitives} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {enter : (model q).State → (model q).State}
    {leave : (model q).State → (model q).State → (model q).State} {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (outside : ∀ d ∈ P, d.name ≠ f)
    (nat : ∀ op : NatCallOp, op.name ≠ f)
    (call : Source.closedCall (rt := model q) P p.withNatCalls.call enter leave f vs s s' r) :
    Source.closedCall (rt := model q) P p.call enter leave f vs s s' r :=
  CallTable.closedCall_of_withTable (T := NatCallOp.table) outside nat call

/-- The C function of `Array.push` and the drop mask of `Nat.gcd` in their tables. -/
example : ArrayOp.table.symbol .push = "lean_array_push" ∧
    NatCallOp.table.dropped .gcd = [false, false] :=
  ⟨rfl, rfl⟩

end CertiLean.Source.Model

end
