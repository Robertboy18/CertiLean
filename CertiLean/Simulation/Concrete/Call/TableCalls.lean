/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.ErasedExtern
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Source.Claim.CallTable

/-!
# The calls of a table of standard externs refine

The C file calls an operation of a call table `T : Source.Model.CallTable Op` as a standard
extern, a `let` of an `ErasedExternCallLet`, whose definition in the program is the C function of
the operation.

* `TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
  accepts definitions`: for every such `let` of `caller` that calls an operation `op` of `T`
  (`call.name = T.name op`, `call.cName = T.symbol op`), at a name that no declaration of `P` has
  and that has no call in `primitives`, whose parameters `accepts op` admits and whose C function is
  one of `definitions`, every typed call of the name under `R` keeps the local reads and runs the
  Clight definition that the call names under `good` on the values at the present parameters
  (`FundefCallRunAt`). By default `accepts op` admits the parameters that the callee drops exactly
  as `T.dropped op` marks, and `definitions` are those of the program. The definitions of one C file
  are enough for the calls of its functions in every program that contains the file.
* `TableCallsRefineAt.of_closedCall`: it holds with no call, at every `accepts`, at the call
  relations within the closed calls over every call relation `calls` whose calls of the names of
  `T` are calls of `primitives`: the name of such a `let` has no call in `calls`.
* `TableCallsRefineAt.of_runs`: it holds at every invariant `good` at which every source step of
  each operation has a `FundefCallRunAt good` of its callee, at the call relations within the
  closed calls over the primitives `q` with the calls of `T`, where `q` has no call of a name of
  `T` that `primitives` has none of.
* `TableCallsRefineAt.own`: when the C function of every call of the table in `caller` is one of
  `definitions`, the calls whose C function is there are all calls.
* `CallResultType.closedCall_of_checkExtern_table`: a closed call with the calls of `T` of a name
  that `CallResultType.checkExtern` accepts is a closed call without them, for every `T` none of
  whose names has an entry in `CallResultType.externType?`.

Proof scope: none by itself. Each statement holds for every table, every program and every
caller.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/--
`TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
accepts`: the calls of the operations of the table `T` refine under `good`. For every `let` of
`caller` that calls an operation `op` of `T` as a standard extern (`ErasedExternCallLet` whose
name is `T.name op` and whose C name is `T.symbol op`), at a name that no declaration of `P` has
and that has no call in `primitives`, whose parameters `accepts op` admits and whose C function is
one of `definitions`, every typed call of the name under `R` (`typedCalls`) keeps the local reads
and runs the Clight definition that the call names under `good` on the values at the present
parameters (`FundefCallRunAt`). The default `accepts op` admits the parameters that the callee drops
exactly as `T.dropped op` marks; the `Nat` table also has the form at the callees that drop no
parameter (`NatCallsRefineAt`). The default `definitions` are those of `program`, which every call
meets.
-/
def TableCallsRefineAt {Op : Type} (T : Source.Model.CallTable Op)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (directContext : Direct.Context)
    (caller : Clight.Function)
    (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (accepts : Op → List (Param .impure) → Prop :=
      fun op parameters => parameters.map DroppedParameter = T.dropped op)
    (definitions : List (Clight.Ident × Clight.GlobDef) := program.input.definitions) : Prop :=
  ∀ ⦃declaration : LetDecl .impure⦄
    (call : ErasedExternCallLet program directContext caller declaration) (op : Op),
    call.name = T.name op → call.cName = T.symbol op → (∀ d ∈ P, d.name ≠ call.name) →
    (∀ arguments state finalState result,
      ¬ primitives.call call.name arguments state finalState result) →
    accepts op call.parameters →
    (call.identifier, .function call.fundef) ∈ definitions →
    ∀ values state finalState result,
      typedCalls P R call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          FundefCallRunAt good program runtime projectionIds call.fundef call.parameterTypes
            (ModuleResultTyped P call.name)
            (presentEntries DroppedParameter call.parameters values) state finalState result

/-- **The calls whose C function is one of `definitions` are all calls** of a function each of whose
calls of the table has its C function there (`own`). -/
theorem TableCallsRefineAt.own {Op : Type} {T : Source.Model.CallTable Op}
    {accepts : Op → List (Param .impure) → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (calls : TableCallsRefineAt T good program runtime projectionIds P primitives directContext
      caller R accepts definitions)
    (own : ∀ ⦃declaration : LetDecl .impure⦄
      (call : ErasedExternCallLet program directContext caller declaration) (op : Op),
        call.cName = T.symbol op → (call.identifier, .function call.fundef) ∈ definitions) :
    TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
      accepts :=
  fun _ call op named symbol outside stuck accepted _ =>
    calls call op named symbol outside stuck accepted (own call op symbol)

/-- **No call of the table at a closed call relation.** At a call relation `R` within the closed
calls over a call relation `calls` whose calls of the name of every operation of `T` are calls of
`primitives` (`within`), `TableCallsRefineAt` holds with no call at every `accepts`: the name of
such a `let` has no declaration of `P`, so its closed call is a call of `calls`
(`Source.prim_of_closedCall_outside`), hence of `primitives`, where it has none. At
`primitives.call` `within` is `fun _ _ _ _ _ => id`; at the `Nat` table and
`primitives.withArrayCalls.call` it is `Source.Model.NatCallOp.call_of_withArrayCalls`. -/
theorem TableCallsRefineAt.of_closedCall {Op : Type} {T : Source.Model.CallTable Op}
    {accepts : Op → List (Param .impure) → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (within :
      ∀ (op : Op) arguments state finalState result,
        calls (T.name op) arguments state finalState result →
          primitives.call (T.name op) arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P calls
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
      accepts definitions := by
  intro _ _ op named _ outside stuck _ _ _ _ _ _ typed
  have called := Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ typed.2)
  rw [named] at called stuck
  exact absurd (within op _ _ _ _ called) (stuck _ _ _ _)

/-- **The calls of a table refine at every invariant at which their callees run.** When the
definitions of `definitions` at the identifier of the C name of an operation `op` of `T` are
`callee op` (`defines`), a function of the parameter types `parameters op` (`typed`), the calls of
`T` whose C function is one of `definitions` refine under `good` (`TableCallsRefineAt`) in every
program, at every call relation within the closed calls of `P` over the primitives `q` with the
calls of `T`, where `q` has no call of a name of `T` that `primitives` has none of (`lift`), at every
invariant `good` at which every source step of each operation that `definitions` define has a
`FundefCallRunAt good` of its callee on the values after the dropped arguments (`runs`), when every
step keeps the local reads (`reads`): a call of `op` at
a name that no declaration of `P` has and that has no call in `q` is a step of `op`
(`CallTable.step_of_closedCall`); the callee of the `let` is `callee op` (`defines` at the
definition of the call), and it runs on the values after the erased arguments
(`presentEntries_eq_presentBy`). At `q := primitives` `lift` is `fun _ _ _ _ _ => id`. -/
theorem TableCallsRefineAt.of_runs {Op : Type} {T : Source.Model.CallTable Op}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives q : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (callee : Op → Clight.Fundef) (parameters : Op → List Clight.CType)
    (typed :
      ∀ op, ∃ result convention,
        ClightSemantics.fundefType (callee op) = .function (parameters op) result convention)
    (reads :
      ∀ op values state finalState result, T.Step op values state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (lift :
      ∀ op values state finalState result,
        ¬ primitives.call (T.name op) values state finalState result →
          ¬ q.call (T.name op) values state finalState result)
    (defines :
      ∀ (op : Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier (T.symbol op) = some identifier →
          (identifier, .function fundef) ∈ definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P (q.withTable T).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (runs :
      ∀ (op : Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier (T.symbol op) = some identifier →
          (identifier, .function fundef) ∈ definitions →
          ∀ {resultTyped : CertiLean.Runtime.Value → Prop}
            {values : List CertiLean.Runtime.Value}
            {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
            T.Step op values state finalState result → resultTyped result →
              FundefCallRunAt good program runtime projectionIds (callee op) (parameters op)
                resultTyped (presentBy (T.dropped op) values) state finalState result) :
    TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller
      R (definitions := definitions) := by
  intro _ call op named symbol outside stuck dropped member values state finalState result typedCall
  have resolution := symbol ▸ call.identifierResolution
  have fundef_eq := defines op call.identifier call.fundef resolution member
  have types_eq : call.parameterTypes = parameters op := by
    obtain ⟨_, _, fundefType⟩ := typed op
    have fundefTyped := call.fundefTyped
    rw [fundef_eq, fundefType] at fundefTyped
    exact (Clight.CType.function.inj fundefTyped).1.symm
  have stuckAt :
      ∀ values state finalState result, ¬ q.call call.name values state finalState result := by
    rw [named] at stuck ⊢
    exact fun _ _ _ _ => lift op _ _ _ _ (stuck _ _ _ _)
  obtain ⟨-, called⟩ := typedCall
  have step : T.Step op _ _ _ _ :=
    Source.Model.CallTable.step_of_closedCall named outside stuckAt (closed _ _ _ _ _ called)
  rw [presentEntries_eq_presentBy, dropped, fundef_eq, types_eq]
  exact ⟨reads op _ _ _ _ step, runs op call.identifier call.fundef resolution member
    (resultTyped := ModuleResultTyped P call.name) step
    (fun ⟨d, member, same⟩ => absurd same (outside d member))⟩

/-- **The closed calls of an extern whose result type is checked.** At the runtime model of every
primitives `q`, for every table `T` none of whose names has an entry in
`CallResultType.externType?`, a closed call over `p` with the calls of `T` of a name that
`CallResultType.checkExtern P name type` accepts is a closed call over `p`: no declaration of `P`
has the name, and it is no name of `T`. -/
theorem CallResultType.closedCall_of_checkExtern_table {Op : Type} {T : Source.Model.CallTable Op}
    {q p : CertiLean.Runtime.Primitives} {P : List (Decl .impure)} {name : Name} {type : Expr}
    {enter : (CertiLean.Runtime.model q).State → (CertiLean.Runtime.model q).State}
    {leave :
      (CertiLean.Runtime.model q).State → (CertiLean.Runtime.model q).State →
        (CertiLean.Runtime.model q).State}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (absent : ∀ op, CallResultType.externType? (T.name op) = none)
    (checked : CallResultType.checkExtern P name type = true)
    (call :
      Source.closedCall (rt := CertiLean.Runtime.model q) P (p.withTable T).call enter leave
        name arguments state finalState result) :
    Source.closedCall (rt := CertiLean.Runtime.model q) P p.call enter leave name arguments
      state finalState result := by
  refine Source.Model.CallTable.closedCall_of_withTable (T := T)
    (fun d member named => ?_) (fun op named => ?_) call
  · rw [CallResultType.checkExtern, Bool.and_eq_true] at checked
    have undeclared := List.all_eq_true.mp checked.1 d member
    simp [named] at undeclared
  · subst named
    simp [CallResultType.checkExtern, absent] at checked

end CertiLean.CompCert.V318.Concrete.Runtime
