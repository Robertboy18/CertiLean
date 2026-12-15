/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Claim.NatCall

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
