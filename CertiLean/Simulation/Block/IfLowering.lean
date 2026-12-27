/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Expr

/-!
# Inversion of a lowered Surface conditional

`IfLowering context initialState finalState condition thenBranch elseBranch statement` is the
proof-relevant data of a successful checked lowering of a Surface conditional: the lowered
condition with its setup, the lowered branches with their states, and the shape of the Clight
statement. `IfLowering.ofLowering` inverts every successful lowering of
`.ifThenElse layout condition thenBranch elseBranch`, for every layout and every pair of branches
whose then branch is not `skip`, and `IfLowering.statement_ne_skip` says that the lowered statement is never `skip`.
`lowerStatement_skip_eq` says that `skip` lowers to `skip` and keeps the state.
-/

@[expose] public section

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

/-- Proof-relevant checked lowering of the Surface conditional with branches `thenBranch` and
`elseBranch`: the condition lowers from `initialState`, then the two branches in order, ending at
`finalState`, and `statement` is the condition's setup followed by the Clight conditional. -/
structure IfLowering
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (condition : Surface.Expr)
    (thenBranch elseBranch : Surface.Statement)
    (statement : Clight.Statement) : Type where
  conditionResult : ToClight.LoweredExpr
  conditionState : ToClight.State
  thenStatement : Clight.Statement
  thenState : ToClight.State
  elseStatement : Clight.Statement
  conditionLowering :
    (ToClight.lowerExpr context condition).run initialState =
      .ok (conditionResult, conditionState)
  thenLowering :
    (ToClight.lowerStatement context thenBranch).run conditionState =
      .ok (thenStatement, thenState)
  elseLowering :
    (ToClight.lowerStatement context elseBranch).run thenState =
      .ok (elseStatement, finalState)
  statement_eq :
    statement =
      .sequence
        (Clight.Statement.makeSeq conditionResult.setup)
        (.ifThenElse conditionResult.value thenStatement elseStatement)

/-- Invert a successful lowering of the Surface conditional
`.ifThenElse layout condition thenBranch elseBranch` into its `IfLowering` data, for every layout,
condition and pair of branches whose then branch is not `skip` (the lowerer drops the conditional
of two `skip` branches). -/
def IfLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {layout : Surface.IfStyle}
    {condition : Surface.Expr}
    {thenBranch elseBranch : Surface.Statement}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.ifThenElse layout condition thenBranch elseBranch)).run initialState =
        .ok (statement, finalState))
    (thenNotSkip : thenBranch ≠ .skip) :
    IfLowering context initialState finalState condition thenBranch elseBranch
      statement := by
  rw [ToClight.lowerStatement, StateT.run_bind] at lowering
  cases conditionLowering :
      (ToClight.lowerExpr context condition).run initialState with
  | error error =>
      rw [conditionLowering] at lowering
      cases lowering
  | ok conditionResult =>
      obtain ⟨conditionResult, conditionState⟩ := conditionResult
      rw [conditionLowering] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      unfold StateT.bind at lowering
      simp only [StateT.run, Bind.bind, Pure.pure,
        Except.bind] at lowering
      unfold StateT.pure at lowering
      simp only [Pure.pure, Except.pure] at lowering
      cases thenLowering :
          ToClight.lowerStatement context thenBranch conditionState with
      | error error =>
          simp only [thenLowering] at lowering
          cases lowering
      | ok thenResult =>
          rcases thenResult with ⟨thenStatement, thenState⟩
          simp only [thenLowering] at lowering
          cases elseLowering :
              ToClight.lowerStatement context elseBranch thenState with
          | error error =>
              simp only [elseLowering] at lowering
              cases lowering
          | ok elseResult =>
              rcases elseResult with ⟨elseStatement, elseState⟩
              simp only [elseLowering] at lowering
              split at lowering
              · exact absurd rfl thenNotSkip
              cases lowering
              exact ⟨conditionResult, conditionState,
                thenStatement, thenState, elseStatement,
                conditionLowering, thenLowering, elseLowering, rfl⟩

/-- The checked lowering of `skip` is `skip` and keeps the lowering state, from every state. -/
theorem lowerStatement_skip_eq
    {context : ToClight.Context}
    {state finalState : ToClight.State}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context .skip).run state = .ok (statement, finalState)) :
    statement = .skip ∧ finalState = state := by
  rw [ToClight.lowerStatement] at lowering
  simp only [StateT.run_pure] at lowering
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj lowering)
  exact ⟨rfl, rfl⟩

/-- The lowered statement of every conditional is a sequence, never `skip`. -/
theorem IfLowering.statement_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition : Surface.Expr}
    {thenBranch elseBranch : Surface.Statement}
    {statement : Clight.Statement}
    (lowering :
      IfLowering context initialState finalState condition thenBranch elseBranch
        statement) :
    statement ≠ .skip := by
  rw [lowering.statement_eq]
  intro same
  cases same

end CertiLean.EmitC
