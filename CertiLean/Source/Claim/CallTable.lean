/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Model

/-!
# Tables of standard externs outside the primitives

Some standard externs have no `Source.Model.Prim` step: their names are outside
`Source.primNames`, and their source steps come in tables, `ArrayOp.table` for the `Array` and
`String` externs (`ArrayCall.lean`) and `NatCallOp.table` for the exported `Nat` runtime functions
(`NatCall.lean`). This module states a table and the laws of its calls once, for every table:

* `CallTable Op`: a table over the operations `Op`, with the Lean constant of each operation
  (`name`, injective), its C function (`symbol`), the parameters that its C call drops (`dropped`)
  and its source step (`Step`).
* `CallTable.Call`, `Primitives.withTable p T`: the calls of `T` and the primitives `p` with them
  added.
* `CallTable.call_withTable_of_stuck`: over every `p` without a call of the name of an operation, a
  call of that name is exactly its step. `CallTable.call_of_withTable`: at a name of no operation
  there are only the calls of `p`.
* `Source.prim_of_closedCall_outside`, `Source.closedCall_of_le`: a closed call of a name that no
  declaration of the module has is a call of the primitives, and a closed call over a call
  relation is one over every larger relation.
* `CallTable.step_of_closedCall`: a closed call of the name of an operation that no declaration
  has and that has no call in `p` is its step. `CallTable.closedCall_of_withTable`: a closed call
  of a name of no operation that no declaration has is a closed call over `p`.

Proof scope: none by itself.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- A table of standard externs over the operations `Op`: the Lean constant of each operation
(`name`, injective by `name_inj`), its C function (`symbol`), the parameters of its C function
that the C call drops, in order (`dropped`), and its source step (`Step op vs s s' r`: from `s` to
`s'` with the result `r` on the impure arguments `vs`). -/
structure CallTable (Op : Type) where
  /-- The Lean constant of each operation. -/
  name : Op → Name
  /-- The C function of each operation. -/
  symbol : Op → String
  /-- The parameters that the C call of each operation drops, in order. -/
  dropped : Op → List Bool
  /-- The source step of each operation. -/
  Step : Op → List Value → State → State → Value → Prop
  /-- The name of an operation determines the operation. -/
  name_inj : ∀ {op op' : Op}, name op = name op' → op = op'

/-- The calls of the table `T`: a call of the name of an operation is its step. -/
def CallTable.Call {Op : Type} (T : CallTable Op) (f : Name) (vs : List Value) (s s' : State)
    (r : Value) : Prop :=
  ∃ op, T.name op = f ∧ T.Step op vs s s' r

/-- The primitives `p` with the calls of the table `T` added to its calls. -/
def _root_.CertiLean.Runtime.Primitives.withTable {Op : Type} (p : Primitives)
    (T : CallTable Op) : Primitives :=
  { p with call := fun f vs s s' r => p.call f vs s s' r ∨ T.Call f vs s s' r }

/-- **A closed call of a name outside the module is a call of the primitives.** When no
declaration of `P` has the name `f`, every closed call of `f` over the primitive calls `prim` is a
call of `prim`. -/
theorem _root_.CertiLean.Source.prim_of_closedCall_outside {rt : RuntimeModel}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {prim : Source.CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State} {f : Name}
    {vs : List rt.Value} {s s' : rt.State} {r : rt.Value} (outside : ∀ d ∈ P, d.name ≠ f)
    (call : Source.closedCall P prim enter leave f vs s s' r) : prim f vs s s' r :=
  (Source.closedCall_cases call).resolve_right fun ⟨d, member, same, _⟩ => outside d member same

/-- **A closed call over a larger relation.** A closed call over the call relation `prim` is a
closed call over every relation `prim'` that has every call of `prim` (`le`). -/
theorem _root_.CertiLean.Source.closedCall_of_le {rt : RuntimeModel}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {prim prim' : Source.CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State} {f : Name}
    {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (le : ∀ f vs s s' r, prim f vs s s' r → prim' f vs s s' r)
    (call : Source.closedCall P prim enter leave f vs s s' r) :
    Source.closedCall P prim' enter leave f vs s s' r :=
  fun R step body => call R (fun f vs s s' r called => step f vs s s' r (le _ _ _ _ _ called)) body

namespace CallTable

variable {Op : Type}

/-- **A call of an operation of the table is its step**, over every primitives `p` that have no
call of its name. -/
theorem call_withTable_of_stuck {p : Primitives} (T : CallTable Op) (op : Op)
    (stuck : ∀ vs s s' r, ¬ p.call (T.name op) vs s s' r) {vs : List Value} {s s' : State}
    {r : Value} : (p.withTable T).call (T.name op) vs s s' r ↔ T.Step op vs s s' r := by
  constructor
  · rintro (call | ⟨op', named, step⟩)
    · exact absurd call (stuck _ _ _ _)
    · exact T.name_inj named ▸ step
  · exact fun step => .inr ⟨op, rfl, step⟩

/-- **At a name of no operation of the table there are only the calls of `p`.** -/
theorem call_of_withTable {p : Primitives} {T : CallTable Op} {f : Name}
    (other : ∀ op, T.name op ≠ f) {vs : List Value} {s s' : State} {r : Value}
    (call : (p.withTable T).call f vs s s' r) : p.call f vs s s' r :=
  call.resolve_right fun ⟨op, named, _⟩ => other op named

/-- **A closed call of an operation of the table is its step.** Over the primitives `p` with the
calls of `T`, a closed call of the name `f` of the operation `op` (`named`) that no declaration of
`P` has (`outside`) and that has no call in `p` (`stuck`) is a step of `op`, at the runtime model
of every primitives `q` (`model q`, whose calls the closed call does not use). -/
theorem step_of_closedCall {q p : Primitives} {T : CallTable Op}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {enter : (model q).State → (model q).State}
    {leave : (model q).State → (model q).State → (model q).State} {op : Op} {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (named : f = T.name op)
    (outside : ∀ d ∈ P, d.name ≠ f) (stuck : ∀ vs s s' r, ¬ p.call f vs s s' r)
    (call : Source.closedCall (rt := model q) P (p.withTable T).call enter leave f vs s s' r) :
    T.Step op vs s s' r := by
  subst named
  exact (call_withTable_of_stuck T op stuck).1 (Source.prim_of_closedCall_outside outside call)

/-- **A closed call of a name of no operation of the table.** At the runtime model of every
primitives `q`, a closed call over `p` with the calls of `T` of a name `f` that no declaration of
`P` has (`outside`) and that is the name of no operation (`other`) is a closed call over `p`. -/
theorem closedCall_of_withTable {q p : Primitives} {T : CallTable Op}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {enter : (model q).State → (model q).State}
    {leave : (model q).State → (model q).State → (model q).State} {f : Name}
    {vs : List Value} {s s' : State} {r : Value} (outside : ∀ d ∈ P, d.name ≠ f)
    (other : ∀ op, T.name op ≠ f)
    (call : Source.closedCall (rt := model q) P (p.withTable T).call enter leave f vs s s' r) :
    Source.closedCall (rt := model q) P p.call enter leave f vs s s' r :=
  Source.closedCall_prim (call_of_withTable other (Source.prim_of_closedCall_outside outside call))

end CallTable

end CertiLean.Source.Model
