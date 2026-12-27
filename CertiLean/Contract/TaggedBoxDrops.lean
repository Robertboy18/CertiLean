/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Box
public import CertiLean.Simulation.Contract.Drops

/-!
# Dropping a tagged scalar box

The concrete UInt8, UInt16 and UInt32 boxing transitions return tagged values, so a box of one
of these types satisfies the heap-result implication in `BigLet` for every drop list.
`BoxingRefinement` is explicit: the syntax of a box alone says nothing about arbitrary primitives.
The allocating scalar boxes are excluded, and the generic `bigLetValue` checker is unchanged.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime (taggedBoxType?)

/-- A concrete box of UInt8, UInt16 or UInt32 cannot be a heap address. -/
theorem BoxEvaluation.not_heap_of_taggedBoxType
    {byteOrder : ByteOrder} {type : Expr} {input result : Value} {state later : State}
    (tagged : taggedBoxType? type = true)
    (evaluation : BoxEvaluation byteOrder type input state later result)
    (address : Address) : result ≠ .heap address := by
  intro heap
  cases evaluation <;> first | exact absurd tagged (by decide) | cases heap

/-- Dropping a tagged scalar box satisfies `BigLet` under the actual boxing refinement. The
selected type is the type carried by `.box`, independently of the declaration's result type. -/
theorem BigLet.of_taggedBox {primitives : Primitives}
    (boxing : BoxingRefinement primitives)
    {drops : List FVarId} {declaration : LetDecl .impure}
    {sourceType : Expr} {valueId : FVarId}
    (shape : declaration.value = .box sourceType valueId)
    (tagged : taggedBoxType? sourceType = true) :
    BigLet primitives drops declaration := by
  intro objectId member same state evaluatedState value holds evaluation bounded address heap
  rw [shape] at evaluation
  obtain ⟨input, read, boxed⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).1 evaluation
  exact False.elim
    (BoxEvaluation.not_heap_of_taggedBoxType tagged (boxing.box _ _ _ _ _ boxed) address heap)

end CertiLean.Runtime
