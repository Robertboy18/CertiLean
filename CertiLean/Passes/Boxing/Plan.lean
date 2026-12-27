/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Basic

/-!
# Boxing plans

The static plan the explicit-boxing pass follows for one declaration: argument
casts, control flow, let bindings, results and the wrapper declarations it
generates.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/--
One argument handled by `castArgsIfNeededAux`.

The source type is retained because impure arguments carry only a
local identifier. The pass obtains that type from its compiler environment.
-/
inductive ExplicitArgCast where
  | erased (expectedType : Expr)
  | fvar
      (sourceId castId : FVarId)
      (sourceType expectedType : Expr)
      (plan :
        ExplicitCastPlan sourceId castId sourceType expectedType)

/-- The argument passed before the cast: `.erased` for an erased argument, else `.fvar sourceId`. -/
def ExplicitArgCast.sourceArg : ExplicitArgCast → Arg .impure
  | .erased _ => .erased
  | .fvar sourceId _ _ _ _ => .fvar sourceId

/-- The parameter type the argument is cast to. -/
def ExplicitArgCast.expectedType : ExplicitArgCast → Expr
  | .erased expectedType => expectedType
  | .fvar _ _ _ expectedType _ => expectedType

/-- The argument passed after the cast: `.erased` for an erased argument, else the cast plan's `outputId`. -/
def ExplicitArgCast.outputArg : ExplicitArgCast → Arg .impure
  | .erased _ => .erased
  | .fvar _ _ _ _ plan => .fvar plan.outputId

/-- The local holding the cast argument: none for an erased argument, else the cast plan's `outputId`. -/
def ExplicitArgCast.outputId? : ExplicitArgCast → Option FVarId
  | .erased _ => none
  | .fvar _ _ _ _ plan => some plan.outputId

/-- The local written by the argument cast: none for an erased argument, else the cast plan's `writeId?`. -/
def ExplicitArgCast.writeId? : ExplicitArgCast → Option FVarId
  | .erased _ => none
  | .fvar _ _ _ _ plan => plan.writeId?

/-- Prefix `next` with the argument's cast code: nothing for an erased argument, else the cast plan's `wrap`. -/
def ExplicitArgCast.wrap
    (cast : ExplicitArgCast) (next : Code .impure) :
    Code .impure :=
  match cast with
  | .erased _ => next
  | .fvar _ _ _ _ plan => plan.wrap next

/-- The casts of an argument list, one `ExplicitArgCast` per argument in order. -/
abbrev ExplicitArgsPlan := List ExplicitArgCast

/-- The arguments passed before the casts, one `sourceArg` per cast. -/
def ExplicitArgsPlan.sourceArgs
    (plan : ExplicitArgsPlan) : List (Arg .impure) :=
  plan.map ExplicitArgCast.sourceArg

/-- The parameter types the arguments are cast to, one `expectedType` per cast. -/
def ExplicitArgsPlan.expectedTypes
    (plan : ExplicitArgsPlan) : List Expr :=
  plan.map ExplicitArgCast.expectedType

/-- The arguments passed after the casts, one `outputArg` per cast. -/
def ExplicitArgsPlan.outputArgs
    (plan : ExplicitArgsPlan) : List (Arg .impure) :=
  plan.map ExplicitArgCast.outputArg

/-- The locals written by the casts of the plan, in order. -/
def ExplicitArgsPlan.writeIds : ExplicitArgsPlan → List FVarId
  | [] => []
  | cast :: casts =>
      cast.writeId?.toList ++ ExplicitArgsPlan.writeIds casts

/--
Every selected output local is distinct by name from destinations written by
later casts.

`mkLetDecl` establishes this property by generating fresh locals.
-/
def ExplicitArgsPlan.FreshOutputs : ExplicitArgsPlan → Prop
  | [] => True
  | cast :: casts =>
      ExplicitArgsPlan.FreshOutputs casts ∧
        ∀ outputId,
          cast.outputId? = some outputId →
            ∀ writeId : FVarId,
              writeId ∈ ExplicitArgsPlan.writeIds casts →
              outputId.name ≠ writeId.name

/-- Prefix `next` with the code of every cast of the plan, the first cast outermost. -/
def ExplicitArgsPlan.wrap :
    ExplicitArgsPlan → Code .impure → Code .impure
  | [], next => next
  | cast :: casts, next =>
      cast.wrap (ExplicitArgsPlan.wrap casts next)

/-- Concrete state transition of one argument cast: no state change for an erased argument, else an
`ExplicitCastPlan.Evaluation` of its cast plan with some output. -/
def ExplicitArgCast.Evaluation
    (byteOrder : ByteOrder) (cast : ExplicitArgCast)
    (state finalState : State) : Prop :=
  match cast with
  | .erased _ => finalState = state
  | .fvar _ _ _ _ plan =>
      ∃ output,
        ExplicitCastPlan.Evaluation byteOrder plan
          state finalState output

/-- If the argument cast evaluates from `state` to `finalState` and `next` executes from `finalState` to `result`, then
`cast.wrap next` executes from `state` to `result` in the concrete-boxing model. -/
theorem ExplicitArgCast.Evaluation.toExec
    {primitives : Primitives}
    {cast : ExplicitArgCast}
    {state finalState : State}
    {joins : JoinEnv}
    {next : Code .impure}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitArgCast.Evaluation primitives.byteOrder
        cast state finalState)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        finalState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (cast.wrap next) result := by
  cases cast with
  | erased =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      subst finalState
      exact hnext
  | fvar sourceId castId sourceType expectedType plan =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      obtain ⟨output, hevaluation⟩ := hevaluation
      exact hevaluation.toExec hnext

/-- The evaluation of an argument cast leaves the read of `candidateId` unchanged when its name differs from the name of
the local in `cast.writeId?`, if any. -/
theorem ExplicitArgCast.Evaluation.preserves_read
    {cast : ExplicitArgCast}
    (hevaluation :
      ExplicitArgCast.Evaluation byteOrder cast state finalState)
    (havoid :
      ∀ writeId : FVarId,
        cast.writeId? = some writeId →
          candidateId.name ≠ writeId.name) :
    finalState.read candidateId = state.read candidateId := by
  cases cast with
  | erased =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      subst finalState
      rfl
  | fvar sourceId castId sourceType expectedType plan =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      obtain ⟨output, hevaluation⟩ := hevaluation
      exact hevaluation.preserves_read fun writeId hwrite =>
        havoid writeId hwrite

/--
Left-to-right execution of every generated argument cast.

The order matches `castArgsIfNeededAux` followed by `attachCodeDecls`: the
first input argument produces the outermost generated let.
-/
inductive ExplicitArgsPlan.Evaluation (byteOrder : ByteOrder) :
    ExplicitArgsPlan → State → State → Prop where
  | nil :
      Evaluation byteOrder [] state state
  | cons
      (cast : ExplicitArgCast)
      (hhead :
        ExplicitArgCast.Evaluation byteOrder cast
          state middleState)
      (htail :
        Evaluation byteOrder casts middleState finalState) :
      Evaluation byteOrder (cast :: casts) state finalState

/-- If the argument casts evaluate from `state` to `finalState` and `next` executes from `finalState` to `result`, then
`plan.wrap next` executes from `state` to `result` in the concrete-boxing model. -/
theorem ExplicitArgsPlan.Evaluation.toExec
    {primitives : Primitives}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        plan state finalState)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        finalState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap next) result := by
  induction hevaluation with
  | nil =>
      exact hnext
  | cons _ hhead _ ih =>
      exact hhead.toExec (ih hnext)

/-- The evaluation of the argument casts leaves the read of `candidateId` unchanged when its name differs from the names
of all locals in `ExplicitArgsPlan.writeIds plan`. -/
theorem ExplicitArgsPlan.Evaluation.preserves_read
    (hevaluation :
      ExplicitArgsPlan.Evaluation byteOrder plan state finalState)
    (havoid :
      ∀ writeId : FVarId,
        writeId ∈ ExplicitArgsPlan.writeIds plan →
        candidateId.name ≠ writeId.name) :
    finalState.read candidateId = state.read candidateId := by
  induction hevaluation with
  | nil =>
      rfl
  | cons cast hhead htail ih =>
      have hheadAvoid :
          ∀ writeId,
            cast.writeId? = some writeId →
              candidateId.name ≠ writeId.name := by
        intro writeId hwrite
        apply havoid writeId
        simp [ExplicitArgsPlan.writeIds, hwrite]
      have htailRead := ih (by
        intro writeId hmem
        apply havoid writeId
        simp only [ExplicitArgsPlan.writeIds, List.mem_append]
        exact Or.inr hmem)
      exact htailRead.trans
        (hhead.preserves_read hheadAvoid)

/-- If the argument casts of a plan with `FreshOutputs` evaluate from `state` to `finalState`, then the output arguments
of the plan evaluate to some values in `finalState`, in the concrete-boxing model. -/
theorem ExplicitArgsPlan.Evaluation.outputArgs
    {primitives : Primitives}
    (hevaluation :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        plan state finalState)
    (hfresh : ExplicitArgsPlan.FreshOutputs plan) :
    ∃ values,
      EvalArgs (model primitives.withConcreteBoxing) finalState
        plan.outputArgs values := by
  induction hevaluation with
  | nil =>
      exact ⟨[], .nil⟩
  | cons cast hhead htail ih =>
      change ExplicitArgsPlan.FreshOutputs _ ∧ _ at hfresh
      obtain ⟨htailFresh, hheadFresh⟩ := hfresh
      obtain ⟨values, hargs⟩ := ih htailFresh
      cases cast with
      | erased =>
          exact ⟨Value.erased :: values, .cons .erased hargs⟩
      | fvar sourceId castId sourceType expectedType plan =>
          simp only [ExplicitArgCast.Evaluation] at hhead
          obtain ⟨output, hplan⟩ := hhead
          have hread :=
            (htail.preserves_read
              (hheadFresh plan.outputId rfl)).trans
              hplan.output_read
          exact
            ⟨output :: values,
              .cons (.fvar hread) hargs⟩

/-- If the argument casts evaluate to `argumentState`, the output arguments evaluate there to `values`, the call of
`functionName` on `values` yields `callResult` in `callState`, and `next` executes after writing `callResult` to
`resultId`, then the plan wrapped around the full application let executes from `state` to `result`. -/
theorem ExplicitArgsPlan.Evaluation.toFullApplyExec
    {primitives : Primitives}
    {plan : ExplicitArgsPlan}
    {state argumentState callState : State}
    {values : List Value}
    {callResult : Value}
    {functionName : Name}
    {resultId : FVarId}
    {binderName : Name}
    {resultType : Expr}
    {joins : JoinEnv}
    {next : Code .impure}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        plan state argumentState)
    (hargs :
      EvalArgs (model primitives.withConcreteBoxing) argumentState
        plan.outputArgs values)
    (hcall :
      (model primitives.withConcreteBoxing).call functionName values
        argumentState callState callResult)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        (callState.write resultId callResult) next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap <|
        .let {
          fvarId := resultId
          binderName := binderName
          type := resultType
          value := .fap functionName plan.outputArgs.toArray
        } next)
      result := by
  apply hevaluation.toExec
  apply Exec.letStep
  · apply EvalLet.fullApply
    · simpa using hargs
    · exact hcall
  · exact hnext

/-- If the argument casts evaluate to `argumentState`, the output arguments evaluate there to `values`, binding the
parameters of the join `joinId` to `values` gives `bodyState`, and the join body executes from `bodyState` to `result`,
then the plan wrapped around the jump to `joinId` with the output arguments executes from `state` to `result`. -/
theorem ExplicitArgsPlan.Evaluation.toJumpExec
    {primitives : Primitives}
    {plan : ExplicitArgsPlan}
    {state argumentState bodyState : State}
    {values : List Value}
    {joinId : FVarId}
    {decl : FunDecl .impure}
    {joins : JoinEnv}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        plan state argumentState)
    (hjoin : joins joinId = some decl)
    (hargs :
      EvalArgs (model primitives.withConcreteBoxing) argumentState
        plan.outputArgs values)
    (hbind :
      bindParams (model primitives.withConcreteBoxing)
        decl.params.toList values argumentState = some bodyState)
    (hbody :
      Exec (model primitives.withConcreteBoxing) joins
        bodyState decl.value result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap <|
        .jmp joinId plan.outputArgs.toArray)
      result := by
  apply hevaluation.toExec
  apply Exec.jump hjoin
  · simpa using hargs
  · exact hbind
  · exact hbody

end Runtime

end CertiLean

namespace CertiLean

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType

namespace Runtime

/--
The exact cast selected by `mkCast` for a result auxiliary local.

Unlike `castVarIfNeeded`, `mkCast` is called after the caller has already
decided a cast is required. It therefore branches only on whether the target
type is scalar.
-/
inductive ExplicitResultCastPlan
    (sourceId targetId : FVarId)
    (sourceType targetType : Expr) where
  | box
      (htarget :
        isScalarForExplicitBoxing targetType = false)
  | unbox
      (htarget :
        isScalarForExplicitBoxing targetType = true)

/-- Prefix `next` with a let binding `targetId` named `binderName` at type `targetType` to a `box` (of type
`sourceType`) or an `unbox` of `sourceId`, as selected by the plan. -/
def ExplicitResultCastPlan.wrap
    (binderName : Name) (next : Code .impure) :
    ExplicitResultCastPlan sourceId targetId sourceType targetType →
      Code .impure
  | .box _ =>
      .let {
        fvarId := targetId
        binderName := binderName
        type := targetType
        value := .box sourceType sourceId
      } next
  | .unbox _ =>
      .let {
        fvarId := targetId
        binderName := binderName
        type := targetType
        value := .unbox sourceId
      } next

/-- Concrete state transition of a result cast: the read of `sourceId`, the box or unbox evaluation, and the write of
the result to `targetId`. -/
inductive ExplicitResultCastPlan.Evaluation
    (primitives : Primitives)
    {sourceId targetId : FVarId}
    {sourceType targetType : Expr} :
    ExplicitResultCastPlan sourceId targetId sourceType targetType →
      State → State → Value → Prop where
  | box
      (hread : state.read sourceId = some input)
      (hbox :
        BoxEvaluation primitives.byteOrder sourceType
          input state valueState value) :
      Evaluation primitives (.box htarget)
        state (valueState.write targetId value) value
  | unbox
      (hread : state.read sourceId = some input)
      (hunbox :
        UnboxEvaluation primitives.byteOrder targetType
          input state state value) :
      Evaluation primitives (.unbox htarget)
        state (state.write targetId value) value

/-- If the result cast evaluates from `state` to `finalState` and `next` executes from `finalState` to `result`, then
`plan.wrap binderName next` executes from `state` to `result` in the concrete-boxing model. -/
theorem ExplicitResultCastPlan.Evaluation.toExec
    {primitives : Primitives}
    {sourceId targetId : FVarId}
    {sourceType targetType : Expr}
    {plan :
      ExplicitResultCastPlan sourceId targetId sourceType targetType}
    {state finalState : State}
    {value : Value}
    {joins : JoinEnv}
    {binderName : Name}
    {next : Code .impure}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitResultCastPlan.Evaluation primitives plan
        state finalState value)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        finalState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap binderName next) result := by
  cases hevaluation with
  | box hread hbox =>
      exact .letStep (.box hread hbox) hnext
  | unbox hread hunbox =>
      exact .letStep (.unbox hread hunbox) hnext

/--
The two result shapes produced by `unboxResultIfNeeded` and
`castResultIfNeeded`.

The direct branch retains the declaration. The cast branch first evaluates
the original value into a fresh auxiliary local, then uses the ordinary
cast fragment to write the original declaration local.
-/
inductive ExplicitResultPlan (decl : LetDecl .impure) where
  | direct
  | cast
      (sourceId : FVarId)
      (sourceType : Expr)
      (plan :
        ExplicitResultCastPlan sourceId decl.fvarId sourceType decl.type)

/-- The code of a result rewrite before `next`: the let of `decl` for a direct result, else a let binding the original
value to the auxiliary local `sourceId` at `sourceType` followed by the result cast to `decl`'s local. -/
def ExplicitResultPlan.wrap
    (decl : LetDecl .impure) (next : Code .impure) :
    ExplicitResultPlan decl → Code .impure
  | .direct =>
      .let decl next
  | .cast sourceId sourceType plan =>
      .let {
        fvarId := sourceId
        binderName := .anonymous
        type := sourceType
        value := decl.value
      } (plan.wrap decl.binderName next)

/--
Concrete evaluation of a result rewrite.

The cast branch includes the write of the auxiliary result local before the
box or unbox fragment executes.
-/
inductive ExplicitResultPlan.Evaluation
    (primitives : Primitives) (decl : LetDecl .impure) :
    ExplicitResultPlan decl → State → State → Value → Prop where
  | direct
      (hvalue :
        EvalLet (model primitives.withConcreteBoxing)
          state decl.type decl.value valueState value) :
      Evaluation primitives decl .direct
        state (valueState.write decl.fvarId value) value
  | cast
      {sourceId : FVarId}
      {sourceType : Expr}
      {plan :
        ExplicitResultCastPlan sourceId decl.fvarId sourceType decl.type}
      (hvalue :
        EvalLet (model primitives.withConcreteBoxing)
          state sourceType decl.value valueState sourceValue)
      (hcast :
        ExplicitResultCastPlan.Evaluation primitives plan
          (valueState.write sourceId sourceValue)
          finalState result) :
      Evaluation primitives decl
        (.cast sourceId sourceType plan)
        state finalState result

/-- If the result rewrite evaluates from `state` to `finalState` and `next` executes from `finalState` to `result`, then
`plan.wrap decl next` executes from `state` to `result` in the concrete-boxing model. -/
theorem ExplicitResultPlan.Evaluation.toExec
    {primitives : Primitives}
    {decl : LetDecl .impure}
    {plan : ExplicitResultPlan decl}
    {state finalState : State}
    {value : Value}
    {joins : JoinEnv}
    {next : Code .impure}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitResultPlan.Evaluation primitives decl plan
        state finalState value)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        finalState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap decl next) result := by
  cases hevaluation with
  | direct hvalue =>
      exact .letStep hvalue hnext
  | cast hvalue hcast =>
      exact .letStep hvalue
        (hcast.toExec hnext)

/--
The scalar branch of `unboxResultIfNeeded`.

The source value is evaluated at `tobject`, then the original declaration
local is written by a concrete type-directed unbox.
-/
def ExplicitResultPlan.scalarUnbox
    (decl : LetDecl .impure) (sourceId : FVarId)
    (hscalar : isScalarForExplicitBoxing decl.type = true) :
    ExplicitResultPlan decl :=
  .cast sourceId ImpureType.tobject
    (.unbox
      hscalar)

end Runtime

end CertiLean

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/-- Let-value forms retained by the corresponding `visitLet` branch. -/
def ExplicitBoxingRetainedValue : LetValue .impure → Prop
  | .lit _
  | .erased
  | .oproj _ _
  | .uproj _ _
  | .sproj _ _ _
  | .reset _ _ => True
  | _ => False

/--
The syntax shapes handled by `visitLet`.

The relation uses real impure LCNF declarations on both sides. Generated
argument casts are represented by `ExplicitArgsPlan`; result correction is
represented by `ExplicitResultPlan`.
-/
inductive ExplicitLetShape :
    LetDecl .impure →
      ExplicitArgsPlan →
      (targetDecl : LetDecl .impure) →
      ExplicitResultPlan targetDecl →
      Prop where
  | retained
      (hretained : ExplicitBoxingRetainedValue value) :
      ExplicitLetShape
        {
          fvarId := fvarId
          binderName := binderName
          type := sourceType
          value := value
        }
        []
        {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value := value
        }
        .direct
  | constructor :
      ExplicitLetShape
        {
          fvarId := fvarId
          binderName := binderName
          type := sourceType
          value := .ctor info arguments.sourceArgs.toArray
        }
        arguments
        {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value := .ctor info arguments.outputArgs.toArray
        }
        .direct
  | reuse :
      ExplicitLetShape
        {
          fvarId := fvarId
          binderName := binderName
          type := sourceType
          value :=
            .reuse resetId info updateHeader
              arguments.sourceArgs.toArray
        }
        arguments
        {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value :=
            .reuse resetId info updateHeader
              arguments.outputArgs.toArray
        }
        .direct
  | fullApply
      (result :
        ExplicitResultPlan {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value := .fap functionName arguments.outputArgs.toArray
        }) :
      ExplicitLetShape
        {
          fvarId := fvarId
          binderName := binderName
          type := sourceType
          value := .fap functionName arguments.sourceArgs.toArray
        }
        arguments
        {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value := .fap functionName arguments.outputArgs.toArray
        }
        result
  | partialApply :
      ExplicitLetShape
        {
          fvarId := fvarId
          binderName := binderName
          type := sourceType
          value :=
            .pap sourceFunction arguments.sourceArgs.toArray
        }
        arguments
        {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value :=
            .pap targetFunction arguments.outputArgs.toArray
        }
        .direct
  | closureApply
      (result :
        ExplicitResultPlan {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value :=
            .fvar closureId arguments.outputArgs.toArray
        }) :
      ExplicitLetShape
        {
          fvarId := fvarId
          binderName := binderName
          type := sourceType
          value :=
            .fvar closureId arguments.sourceArgs.toArray
        }
        arguments
        {
          fvarId := fvarId
          binderName := binderName
          type := targetType
          value :=
            .fvar closureId arguments.outputArgs.toArray
        }
        result

/-- A proof-carrying plan for one transformed let declaration. -/
structure ExplicitLetPlan (sourceDecl : LetDecl .impure) where
  arguments : ExplicitArgsPlan
  targetDecl : LetDecl .impure
  result : ExplicitResultPlan targetDecl
  shape :
    ExplicitLetShape sourceDecl arguments targetDecl result

/-- The target code of a let plan before `next`: the argument casts wrapped around the result rewrite of `targetDecl`.
-/
def ExplicitLetPlan.wrap
    (plan : ExplicitLetPlan sourceDecl)
    (next : Code .impure) : Code .impure :=
  plan.arguments.wrap
    (plan.result.wrap plan.targetDecl next)

/--
Concrete execution of the target side of one `visitLet` plan.

The shape proof certifies the syntax relation. The two evaluation
proofs certify every generated argument cast and the resulting declaration
rewrite.
-/
inductive ExplicitLetPlan.Evaluation
    (primitives : Primitives)
    {sourceDecl : LetDecl .impure}
    (plan : ExplicitLetPlan sourceDecl)
    (state finalState : State) (value : Value) : Prop where
  | intro
      (argumentState : State)
      (harguments :
        ExplicitArgsPlan.Evaluation primitives.byteOrder
          plan.arguments state argumentState)
      (hresult :
        ExplicitResultPlan.Evaluation primitives
          plan.targetDecl plan.result
          argumentState finalState value) :
      Evaluation primitives plan state finalState value

/-- If the let plan evaluates from `state` to `finalState` and `next` executes from `finalState` to `result`, then
`plan.wrap next` executes from `state` to `result` in the concrete-boxing model. -/
theorem ExplicitLetPlan.Evaluation.toExec
    {primitives : Primitives}
    {sourceDecl : LetDecl .impure}
    {plan : ExplicitLetPlan sourceDecl}
    {state finalState : State}
    {value : Value}
    {joins : JoinEnv}
    {next : Code .impure}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitLetPlan.Evaluation primitives plan
        state finalState value)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        finalState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap next) result := by
  cases hevaluation with
  | intro argumentState harguments hresult =>
      exact harguments.toExec
        (hresult.toExec hnext)

end Runtime

end CertiLean

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

namespace Runtime

mutual

  /--
  A proof-carrying recursive plan for the control-flow part of
  `explicitBoxing`.

  Every index is real impure LCNF syntax. Let declarations delegate to
  `ExplicitLetPlan`; control-flow branches retain their shape while
  recursively relating nested code.
  -/
  inductive ExplicitCodePlan : Code .impure → Code .impure → Type where
    | letDecl
        (hlet : ExplicitLetPlan sourceDecl)
        (hnext :
          ExplicitCodePlan sourceNext targetNext) :
        ExplicitCodePlan
          (.let sourceDecl sourceNext)
          (hlet.wrap targetNext)
    | joinPoint
        (hbody :
          ExplicitCodePlan sourceBody targetBody)
        (hnext :
          ExplicitCodePlan sourceNext targetNext) :
        ExplicitCodePlan
          (.jp
            (.mk joinId binderName params sourceType sourceBody)
            sourceNext)
          (.jp
            (.mk joinId binderName params targetType targetBody)
            targetNext)
    | jump
        (arguments : ExplicitArgsPlan) :
        ExplicitCodePlan
          (.jmp joinId arguments.sourceArgs.toArray)
          (arguments.wrap <|
            .jmp joinId arguments.outputArgs.toArray)
    | cases
        (discriminator :
          ExplicitCastPlan sourceDiscr castDiscr
            sourceDiscrType targetDiscrType)
        (halts :
          ExplicitAltsPlan sourceAlts targetAlts) :
        ExplicitCodePlan
          (.cases <|
            .mk typeName sourceResultType sourceDiscr
              sourceAlts.toArray)
          (discriminator.wrap <|
            .cases <|
              .mk typeName targetResultType
                discriminator.outputId targetAlts.toArray)
    | return
        (value :
          ExplicitCastPlan sourceId castId
            sourceType resultType) :
        ExplicitCodePlan
          (.return sourceId)
          (value.wrap <| .return value.outputId)
    | unreachable :
        ExplicitCodePlan
          (.unreach sourceType)
          (.unreach targetType)
    | usizeSet
        (value :
          ExplicitCastPlan sourceId castId
            sourceType ImpureType.usize)
        (hnext :
          ExplicitCodePlan sourceNext targetNext) :
        ExplicitCodePlan
          (.uset objectId index sourceId sourceNext)
          (value.wrap <|
            .uset objectId index value.outputId targetNext)
    | scalarSet
        (value :
          ExplicitCastPlan sourceId castId sourceType fieldType)
        (hnext :
          ExplicitCodePlan sourceNext targetNext) :
        ExplicitCodePlan
          (.sset objectId index offset sourceId
            fieldType sourceNext)
          (value.wrap <|
            .sset objectId index offset value.outputId
              fieldType targetNext)

  /-- Recursive transformation plan for one case alternative. -/
  inductive ExplicitAltPlan : Alt .impure → Alt .impure → Type where
    | constructor
        (hcode :
          ExplicitCodePlan sourceCode targetCode) :
        ExplicitAltPlan
          (.ctorAlt info sourceCode)
          (.ctorAlt info targetCode)
    | default
        (hcode :
          ExplicitCodePlan sourceCode targetCode) :
        ExplicitAltPlan
          (.default sourceCode)
          (.default targetCode)

  /-- Pointwise recursive transformation plan for alternatives. -/
  inductive ExplicitAltsPlan :
      List (Alt .impure) → List (Alt .impure) → Type where
    | nil :
        ExplicitAltsPlan [] []
    | cons
        (hhead :
          ExplicitAltPlan sourceHead targetHead)
        (htail :
          ExplicitAltsPlan sourceTail targetTail) :
        ExplicitAltsPlan
          (sourceHead :: sourceTail)
          (targetHead :: targetTail)

end

/-- If `findCtorBody? tag` finds a body in the source alternatives of a plan, it finds a body in the target
alternatives, and the two bodies are related by some `ExplicitCodePlan`. -/
theorem ExplicitAltsPlan.findCtorBody?_some
    (hplan :
      ExplicitAltsPlan sourceAlts targetAlts)
    (hfind :
      findCtorBody? tag sourceAlts = some sourceBody) :
    ∃ targetBody,
      findCtorBody? tag targetAlts = some targetBody ∧
        Nonempty (ExplicitCodePlan sourceBody targetBody) := by
  cases hplan with
  | nil =>
      simp [findCtorBody?] at hfind
  | cons hhead htail =>
      cases hhead with
      | @constructor sourceCode targetCode info hcode =>
          by_cases htag : info.cidx = tag
          · have hbody : sourceCode = sourceBody := by
              simpa [findCtorBody?, htag] using hfind
            subst sourceBody
            refine ⟨targetCode, ?_, Nonempty.intro hcode⟩
            simp [findCtorBody?, htag]
          · have htailFind := by
              simpa [findCtorBody?, htag] using hfind
            obtain ⟨targetBody, htarget, hbodyPlan⟩ :=
              ExplicitAltsPlan.findCtorBody?_some
                htail htailFind
            refine ⟨targetBody, ?_, hbodyPlan⟩
            simpa [findCtorBody?, htag] using htarget
      | default hcode =>
          have htailFind := by
            simpa [findCtorBody?] using hfind
          obtain ⟨targetBody, htarget, hbodyPlan⟩ :=
            ExplicitAltsPlan.findCtorBody?_some
              htail htailFind
          exact
            ⟨targetBody,
              by simpa [findCtorBody?] using htarget,
              hbodyPlan⟩
termination_by sourceAlts.length

/-- If `findCtorBody? tag` finds no body in the source alternatives of a plan, it finds none in the target alternatives.
-/
theorem ExplicitAltsPlan.findCtorBody?_none
    (hplan :
      ExplicitAltsPlan sourceAlts targetAlts)
    (hfind :
      findCtorBody? tag sourceAlts = none) :
    findCtorBody? tag targetAlts = none := by
  cases hplan with
  | nil =>
      rfl
  | cons hhead htail =>
      cases hhead with
      | @constructor sourceCode targetCode info hcode =>
          by_cases htag : info.cidx = tag
          · simp [findCtorBody?, htag] at hfind
          · have htailFind := by
              simpa [findCtorBody?, htag] using hfind
            have htarget :=
              ExplicitAltsPlan.findCtorBody?_none
                htail htailFind
            simpa [findCtorBody?, htag] using htarget
      | default hcode =>
          have htailFind := by
            simpa [findCtorBody?] using hfind
          have htarget :=
            ExplicitAltsPlan.findCtorBody?_none
              htail htailFind
          simpa [findCtorBody?] using htarget
termination_by sourceAlts.length

/-- If `findDefaultBody?` finds a body in the source alternatives of a plan, it finds a body in the target alternatives,
and the two bodies are related by some `ExplicitCodePlan`. -/
theorem ExplicitAltsPlan.findDefaultBody?_some
    (hplan :
      ExplicitAltsPlan sourceAlts targetAlts)
    (hfind :
      findDefaultBody? sourceAlts = some sourceBody) :
    ∃ targetBody,
      findDefaultBody? targetAlts = some targetBody ∧
        Nonempty (ExplicitCodePlan sourceBody targetBody) := by
  cases hplan with
  | nil =>
      simp [findDefaultBody?] at hfind
  | cons hhead htail =>
      cases hhead with
      | constructor hcode =>
          have htailFind := by
            simpa [findDefaultBody?] using hfind
          obtain ⟨targetBody, htarget, hbodyPlan⟩ :=
            ExplicitAltsPlan.findDefaultBody?_some
              htail htailFind
          exact
            ⟨targetBody,
              by simpa [findDefaultBody?] using htarget,
              hbodyPlan⟩
      | @default sourceCode targetCode hcode =>
          have hbody : sourceCode = sourceBody := by
            simpa [findDefaultBody?] using hfind
          subst sourceBody
          exact
            ⟨targetCode, by simp [findDefaultBody?],
              Nonempty.intro hcode⟩
termination_by sourceAlts.length

/--
Case selection is preserved pointwise by the recursive alternative plan.

The theorem returns both the selected target body and the recursive code plan
relating it to the selected source body.
-/
theorem ExplicitAltsPlan.selectAlt?_some
    (hplan :
      ExplicitAltsPlan sourceAlts targetAlts)
    (hselect :
      selectAlt? tag sourceAlts = some sourceBody) :
    ∃ targetBody,
      selectAlt? tag targetAlts = some targetBody ∧
        Nonempty (ExplicitCodePlan sourceBody targetBody) := by
  unfold selectAlt? at hselect ⊢
  cases hctor :
      findCtorBody? tag sourceAlts with
  | none =>
      rw [hctor] at hselect
      have htargetNone :=
        hplan.findCtorBody?_none hctor
      rw [htargetNone]
      exact hplan.findDefaultBody?_some hselect
  | some body =>
      rw [hctor] at hselect
      have hbody : body = sourceBody :=
        Option.some.inj hselect
      subst sourceBody
      obtain ⟨targetBody, htarget, hbodyPlan⟩ :=
        hplan.findCtorBody?_some hctor
      rw [htarget]
      exact ⟨targetBody, rfl, hbodyPlan⟩

end Runtime

end CertiLean

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/--
The body shape generated by `mkBoxedVersion`.

Non-scalar parameters use identity argument plans. Scalar parameters use
unboxing plans. The result plan is identity for an object result and boxing
for a scalar result.
-/
structure BoxedWrapperPlan where
  functionName : Name
  arguments : ExplicitArgsPlan
  resultId : FVarId
  resultBinderName : Name
  resultType : Expr
  boxedResultId : FVarId
  boxedResultType : Expr
  resultPlan :
    ExplicitCastPlan resultId boxedResultId resultType boxedResultType

/-- The boxed-wrapper body: the argument casts, a let binding `resultId` to the full application of `functionName` to
the output arguments, the result cast, and a return of the cast output. -/
def BoxedWrapperPlan.body
    (plan : BoxedWrapperPlan) : Code .impure :=
  plan.arguments.wrap <|
    .let {
      fvarId := plan.resultId
      binderName := plan.resultBinderName
      type := plan.resultType
      value :=
        .fap plan.functionName plan.arguments.outputArgs.toArray
    } <|
      plan.resultPlan.wrap <|
        .return plan.resultPlan.outputId

/--
Concrete execution of a generated boxed-wrapper body.

The theorem uses the real `Exec` relation and the progressively
concrete runtime model. The call itself remains the named runtime refinement
obligation carried by `Primitives.call`.
-/
theorem BoxedWrapperPlan.exec
    {primitives : Primitives}
    {plan : BoxedWrapperPlan}
    {state argumentState callState finalState : State}
    {values : List Value}
    {callResult output : Value}
    {joins : JoinEnv}
    (harguments :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        plan.arguments state argumentState)
    (hvalues :
      EvalArgs (model primitives.withConcreteBoxing) argumentState
        plan.arguments.outputArgs values)
    (hcall :
      (model primitives.withConcreteBoxing).call
        plan.functionName values argumentState callState callResult)
    (hresult :
      ExplicitCastPlan.Evaluation primitives.byteOrder plan.resultPlan
        (callState.write plan.resultId callResult)
        finalState output) :
    Exec (model primitives.withConcreteBoxing) joins state
      plan.body (.returned output finalState) := by
  apply harguments.toFullApplyExec hvalues hcall
  exact hresult.toReturnExec

end Runtime

end CertiLean
