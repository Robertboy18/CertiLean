/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Entry.Exec

/-!
# Tag reads for case dispatch

Two lemmas used by the concrete `cases` simulations
(`CertiLean/Simulation/Concrete/Cases/If.lean` and `ObjTag.lean`):
`natBEq_eq_decide` rewrites Boolean equality of naturals to `decide`, and
`lowerObjectTagCall` gives the checked lowering of the `lean_obj_tag` call that
`Direct.emitTag` emits for an object discriminant.
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/-- Boolean equality of natural numbers is `decide` of their equality. -/
theorem natBEq_eq_decide (left right : Nat) :
    (left == right) = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun h => decide_eq_true (beq_iff_eq.mp h)
  · exact fun h => beq_iff_eq.mpr (of_decide_eq_true h)

/--
Checked lowering of the object-discriminant tag expression emitted by
`Direct.emitTag`.
-/
theorem lowerObjectTagCall
    (context : ToClight.Context)
    (initialState functionState argumentState finalState :
      ToClight.State)
    (surfaceValue : Surface.Expr)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (clightResult : Clight.CType)
    (result : Clight.Ident)
    (hfunction :
      (ToClight.lowerExpr context
        (Direct.runtimeFunction "lean_obj_tag" (.int .unsigned)
          [surfaceValue])).run initialState =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (harguments :
      (ToClight.lowerExprList context [surfaceValue]).run
          functionState =
        .ok (([], clightArguments), argumentState))
    (hresult :
      ToClight.ofType context (.int .unsigned) =
        .ok clightResult)
    (hfresh :
      (ToClight.freshTemporary context clightResult).run
          argumentState =
        .ok (result, finalState)) :
  (ToClight.lowerExpr context
      (Direct.runtimeCall "lean_obj_tag" (.int .unsigned)
        [surfaceValue])).run initialState =
      .ok
        ({ setup :=
            [.call (some result) clightFunction clightArguments]
           value := .tempVariable result clightResult },
          finalState) := by
  simpa only [Direct.runtimeCall] using
    ToClight.lower_call_no_setup context initialState functionState
      argumentState finalState
      (Direct.runtimeFunction "lean_obj_tag" (.int .unsigned)
        [surfaceValue])
      [surfaceValue] (.int .unsigned) clightFunction clightArguments
      clightResult
      result (by intro h; cases h) hfunction harguments hresult hfresh

end CertiLean.EmitC.RuntimeRefinement
