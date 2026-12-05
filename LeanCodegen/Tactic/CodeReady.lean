/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Impure.Ready

/-!
# Compiler readiness of small bodies

Three tactics for the readiness goals of the examples' bodies:

- `cases_ready [extra,*]`, for the goal `CasesReady globals c` of a `cases` whose alternatives are
  constructor arms (`EndToEnd.FlipLoop`, `EndToEnd.ShiftLoop`, `EndToEnd.JoinLit`): `simp` with the
  definitions of `CasesReady` and of its tag lists and the lemmas `extra` (the example's global
  and constructor definitions).
- `cases_code_ready [extra,*]`, for the goal `CodeReady globals limits scope code` of a body that
  is one `cases` whose alternatives are constructor arms, each `return x` or
  `let x := v; let y := w; return y` (`EndToEnd.FlipLoop`, `EndToEnd.ShiftLoop`): `cases_ready`
  with `extra` proves the `CasesReady` premise, and every remaining side condition (the
  discriminant, the constructors, the scope freshness of the `let`s, the `let` values, the
  returned variable) is closed by `simp` with the readiness and scope definitions and the lemmas
  `extra` (the example's constructor, parameter, argument and global definitions), then `rfl`.
- `two_lets_code_ready [extra,*]`, for a body `let x := v; let y := w; return y`
  (`EndToEnd.CallChain` and `EndToEnd.WrapOf`, a `box` then the constructor `Option.some`;
  `EndToEnd.FieldOf`, a projection then an `unbox`): the
  side conditions are unfolded by `simp only` with the readiness and scope definitions and closed
  by `decide`, by `simp` with `RuntimeLimits.lean64` and `extra`, or by `simp` on the first
  conjunct and `decide` on the second.

The tactics are not hygienic (`set_option hygiene false`): the names the `cases` binds and the
`rfl` patterns of `rcases` must reach the goals.
-/

namespace LeanCodegen.Tactic

open Lean.Parser.Tactic

/-- Prove `CasesReady globals c` for a `cases` whose alternatives are constructor arms with
distinct legal tags, by `simp` on the definitions of `CasesReady` and of its tag lists and on
`extra` (the example's `globals` and constructors). -/
macro "cases_ready" " [" extra:simpLemma,* "]" : tactic =>
  `(tactic|
    simp [LeanCodegen.CasesReady, Lean.Compiler.LCNF.Cases.alts, LeanCodegen.TagsUnique,
      LeanCodegen.TagsLegal, LeanCodegen.Tags, LeanCodegen.caseTags,
      LeanCodegen.explicitConstructors, LeanCodegen.AltConstructor, LeanCodegen.explicitTags,
      LeanCodegen.defaultCount, LeanCodegen.AltTag, LeanCodegen.Every, $extra,*])

set_option hygiene false in
/-- Prove `CodeReady globals limits scope (.cases c)` for a `cases` whose alternatives are
constructor arms `return x` or `let x := v; let y := w; return y`: the `CasesReady` premise by
`cases_ready [extra,*]`, the rest by `simp` on the readiness and scope definitions and `extra`,
then `rfl`. -/
macro "cases_code_ready" " [" extra:simpLemma,* "]" : tactic =>
  `(tactic| (
    refine .cases ?_ (by cases_ready [$extra,*]) fun alternative member => ?_
    all_goals
      first
      | (simp only [Lean.Compiler.LCNF.Cases.alts, List.mem_cons, List.not_mem_nil,
            or_false] at member
         rcases member with rfl | rfl
         all_goals
           refine .constructor
             (by simp [LeanCodegen.CtorReady, LeanCodegen.RuntimeLimits.lean64, $extra,*]) ?_
           first
           | refine .return ?_
           | refine .letDecl ?_ ?_ (.letDecl ?_ ?_ (.return ?_)))
      | skip
    all_goals
      simp [LeanCodegen.Scope.Fresh, LeanCodegen.Scope.addParams, LeanCodegen.Scope.addParam,
        LeanCodegen.Scope.addVariable, LeanCodegen.Scope.empty, LeanCodegen.LetReady,
        LeanCodegen.LiteralTypeReady, LeanCodegen.ArgsReady, LeanCodegen.Every,
        LeanCodegen.ArgReady, Lean.Compiler.LCNF.Cases.discr, $extra,*]
    all_goals rfl))

/-- Prove `CodeReady globals limits scope (.let x (.let y (.return y)))`: unfold the readiness of
the two `let`s and the scope freshness by `simp only`, then close each side condition by
`decide`, by `simp` with `RuntimeLimits.lean64` and `extra`, or by `simp` and `decide` on the two
conjuncts. -/
macro "two_lets_code_ready" " [" extra:simpLemma,* "]" : tactic =>
  `(tactic| (
    refine .letDecl ?_ ?_ (.letDecl ?_ ?_ (.return ?_))
    all_goals
      simp only [LeanCodegen.LetReady, LeanCodegen.BoxingScalarType, LeanCodegen.CtorReady,
        LeanCodegen.ArgsReady, LeanCodegen.ArgReady, LeanCodegen.Every, LeanCodegen.Scope.Fresh,
        LeanCodegen.Scope.addParams, LeanCodegen.Scope.addParam, LeanCodegen.Scope.addVariable,
        LeanCodegen.Scope.empty]
    all_goals
      first
      | decide
      | (simp [LeanCodegen.RuntimeLimits.lean64, $extra,*]; done)
      | (refine ⟨by simp, ?_⟩
         decide)))

end LeanCodegen.Tactic
