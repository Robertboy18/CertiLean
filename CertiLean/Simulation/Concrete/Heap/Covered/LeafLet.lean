/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Prim

/-!
# The source side of an extern call `let` on the covered fact with big-number leaves

`LeafCovered.primLet`: for every program and every state, the `let y := f xs` of a call whose
steps in `primitives` are steps of the source model's externs (`Source.Model.Prim`) that do not
return their one argument itself, or steps of the table of the exported `Nat` runtime functions
(`Source.Model.NatCallOp.table`: `lean_nat_gcd`, `lean_nat_pow`, ...), from a state where the
owned locals and the frame are `LeafCovered` and the counts have room for one more reference
(`CountsFit` at a positive headroom), ends, with the result written to `y`, in a state where `y`
and the owned locals are `LeafCovered` with the same frame. It is
`Source.Model.Prim.leafCovered_write` at a `Prim` step, with its room premise from `CountsFit`,
and `Source.Model.NatCallOp.Step.leafCovered_write` at a step of the table. This is the
`transport` premise of `LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering` at the fact
`LeafCovered`; a step that returns its one argument itself (`Int.ofNat` on a big number) moves
the argument's token to `y` instead (`LeafCovered.move`).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- **An extern call `let` keeps `LeafCovered`.** The `let y := f xs` of a call whose every step
in `primitives` is a `Source.Model.Prim` step of `f` that does not keep the state while returning
its one argument, or a step of the table of the exported `Nat` runtime functions
(`Source.Model.NatCallOp.table`, `prim`), where no owned local has the name of `y`, takes a state
where the values of the owned locals `owned` and the frame `frame` are `LeafCovered`, and whose
counts have room for increments by a positive `headroom` (`CountsFit`), to a state where
`y :: owned` and `frame` are `LeafCovered`, with the result written to `y`. -/
theorem LeafCovered.primLet {primitives : Primitives} {frame : List Value} {owned : List FVarId}
    {declaration : LetDecl .impure} {name : Name} {arguments : Array (Arg .impure)}
    {headroom : Nat} {state finalState : State} {result : Value}
    (valueShape : declaration.value = .fap name arguments)
    (prim : ∀ (values : List Value) (state finalState : State) (result : Value),
      primitives.call name values state finalState result →
        (Source.Model.Prim name values state finalState result ∧
            ¬ (finalState = state ∧ values = [result])) ∨
          Source.Model.NatCallOp.table.Call name values state finalState result)
    (positive : 0 < headroom)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (holds : LeafCovered (owned.filterMap state.read ++ frame) state)
    (fits : CompCert.V318.Concrete.Runtime.CountsFit headroom state)
    (evaluation : EvalLet (model primitives) state declaration.type declaration.value finalState
      result) :
    LeafCovered
      ((declaration.fvarId :: owned).filterMap (finalState.write declaration.fvarId result).read ++
        frame)
      (finalState.write declaration.fvarId result) := by
  rw [valueShape] at evaluation
  obtain ⟨values, -, called⟩ := Source.evalLet_fap_inv evaluation
  rcases prim _ _ _ _ called with ⟨step, notArgument⟩ | ⟨_, -, step⟩
  · refine (step.leafCovered_write holds (fun address object references _ lookup single => ?_)
      fresh).resolve_right notArgument
    have room := fits address object lookup
    rw [single] at room
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left positive references) room
  · exact Source.Model.NatCallOp.Step.leafCovered_write holds step fresh

end CertiLean.Runtime
