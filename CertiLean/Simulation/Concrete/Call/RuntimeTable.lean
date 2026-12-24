/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Call.TableCalls
import CertiLean.Source.Claim.CallFamily

/-!
# Selecting a runtime operation in a closed call

The body may contain certificates for different tables. The closed-call relation
enables one table. Shared operations keep the same symbol, dropped parameters and source step.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Source.Model (RuntimeTable RuntimeOp)

/-- A runtime call in the selected table refines by its call proof. A call in
a name outside that table is impossible by the primitive exclusion. -/
theorem TableCallsRefineAt.familyOp (kind : RuntimeTable)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (calls : TableCallsRefineAt kind.table good program runtime projectionIds P primitives
      directContext caller R)
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
          kind.table).call Source.Model.enter Source.Model.leave name arguments state finalState result)
    (row : Source.Model.FamilyOp) {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program directContext caller declaration)
    (named : call.name = row.kind.table.name row.op)
    (symbol : call.cName = row.kind.table.symbol row.op)
    (outside : ∀ d ∈ P, d.name ≠ call.name)
    (stuck : ∀ args state final result, ¬ primitives.call call.name args state final result)
    (dropped : call.parameters.map DroppedParameter = row.kind.table.dropped row.op) :
    (∀ args state final result, typedCalls P R call.name args state final result →
      (∀ id, final.read id = state.read id) ∧
        FundefCallRunAt good program runtime projectionIds call.fundef call.parameterTypes
          (ModuleResultTyped P call.name)
          (presentEntries DroppedParameter call.parameters args) state final result) ∧
    ∀ args state final result, R call.name args state final result →
      row.kind.table.Step row.op args state final result := by
  by_cases active : ∃ op : kind.Op, row.kind.table.name row.op = kind.table.name op
  · obtain ⟨op, eq⟩ := active
    obtain ⟨cs, mask, step⟩ := Source.Model.CallFamily.same_step_of_name (a := row.kind) (b := .fixed kind) eq
    have target := named.trans eq
    refine ⟨calls call op target (symbol.trans cs) outside stuck (dropped.trans mask), ?_⟩
    intro args state final result called
    rw [step]
    exact Source.Model.CallTable.step_of_closedCall (T := kind.table)
      (p := primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table)
      target outside (fun _ _ _ _ step => stuck _ _ _ _ (kind.call_of_withExacts target step))
      (closed _ _ _ _ _ called)
  · have impossible : ∀ args state final result, ¬ R call.name args state final result := by
      intro args state final result called
      have prim := Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called)
      refine stuck args state final result (row.kind.call_of_withExacts named ?_)
      exact Source.Model.CallTable.call_of_withTable (T := kind.table)
        (fun op eq => active ⟨op, (eq.trans named).symm⟩) prim
    exact ⟨fun _ _ _ _ t => (impossible _ _ _ _ t.2).elim,
      fun _ _ _ _ c => (impossible _ _ _ _ c).elim⟩

/-- A runtime call in the selected table refines by its call proof. A call in
a name outside that table is impossible by the primitive exclusion. -/
theorem TableCallsRefineAt.runtimeOp (kind : RuntimeTable)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (calls : TableCallsRefineAt kind.table good program runtime projectionIds P primitives
      directContext caller R)
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
          kind.table).call Source.Model.enter Source.Model.leave name arguments state finalState result)
    (row : RuntimeOp) {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program directContext caller declaration)
    (named : call.name = row.kind.table.name row.op)
    (symbol : call.cName = row.kind.table.symbol row.op)
    (outside : ∀ d ∈ P, d.name ≠ call.name)
    (stuck : ∀ args state final result, ¬ primitives.call call.name args state final result)
    (dropped : call.parameters.map DroppedParameter = row.kind.table.dropped row.op) :
    (∀ args state final result, typedCalls P R call.name args state final result →
      (∀ id, final.read id = state.read id) ∧
        FundefCallRunAt good program runtime projectionIds call.fundef call.parameterTypes
          (ModuleResultTyped P call.name)
          (presentEntries DroppedParameter call.parameters args) state final result) ∧
    ∀ args state final result, R call.name args state final result →
      row.kind.table.Step row.op args state final result :=
  TableCallsRefineAt.familyOp kind calls closed ⟨.fixed row.kind, row.op⟩ call named symbol outside stuck dropped

end CertiLean.CompCert.V318.Concrete.Runtime
