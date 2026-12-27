/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Text

import all Lean.Compiler.LCNF.Basic

/-!
# Inversion of the transparent emitter

Successful `Direct` emission inverted into the facts the simulation uses.
`BasicBlockEmissionReady` records that `Direct.emitBasicBlock` succeeds on the remaining
code, and its inversions carry that fact from a whole body to the children reached along
the source `Code` tree: cases, join points, ordinary lets, persistent and nonpersistent
increments and decrements, deletion, and tag, object-field, machine-word and
scalar-field updates.

`SemanticBridge` computes the emitted `return`, jump and erased argument, and decomposes
self tail calls: the source shape selected by `Direct.isTailCall`, the matching
basic-block emission with the decomposition of `Direct.emitTailCall` from
`EmitC.TailCall`, and the source execution of the call. It then defines the
continuation spines `JoinOnSpine` and `DeclaredJoinOnSpine` and proves where
`emitJoinPoints` and `emitCode` place each join label, with the join's parameter
declarations before it.
-/

@[expose] public section

/-!
### Basic-block emission readiness

Recursive semantic simulation follows the source `Code` tree, while successful
emission is initially known only for a complete function body.
This module packages successful `Direct.emitBasicBlock` execution as a
code-indexed invariant and provides the constructor inversions used to carry
that invariant to recursive children.

The certificate contains no target-runtime assumptions. It records only the
result of Lean's emitter.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF

/-- The emitter succeeds on this exact remaining basic block. -/
def BasicBlockEmissionReady
    (context : Direct.Context)
    (code : Code .impure) : Prop :=
  ∃ statements, Direct.emitBasicBlock context code = .ok statements

namespace BasicBlockEmissionReady

/-- Package one checked basic-block emission. -/
theorem ofEmission
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (emission :
      Direct.emitBasicBlock context code = .ok statements) :
    BasicBlockEmissionReady context code :=
  ⟨statements, emission⟩

/--
Invert successful cases emission into the exact singleton statement produced
by `Direct.emitCases`.
-/
theorem cases
    {context : Direct.Context}
    {caseInfo : Cases .impure}
    (ready :
      BasicBlockEmissionReady context (.cases caseInfo)) :
    ∃ statement,
      Direct.emitCases context caseInfo = .ok statement ∧
        Direct.emitBasicBlock context (.cases caseInfo) =
          .ok [statement] := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock] with statement
  subst emission
  exact ⟨statement, hstatement, whole⟩

/--
Invert successful ordinary-let emission into the exact emitted prefix and
successfully emitted continuation.
-/
theorem ordinaryLet
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (ready :
      BasicBlockEmissionReady context (.let declaration next))
    (notTail :
      Direct.isTailCall context (.let declaration next) = false) :
    ∃ surfacePrefix childStatements,
      Direct.emitLet context declaration = .ok surfacePrefix ∧
        Direct.emitBasicBlock context next = .ok childStatements ∧
        Direct.emitBasicBlock context (.let declaration next) =
          .ok (surfacePrefix ++ childStatements) := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock, notTail] with surfacePrefix childStatements
  subst emission
  exact ⟨surfacePrefix, childStatements, hsurfacePrefix, hchildStatements, whole⟩

/--
Invert successful nonpersistent-increment emission into the exact runtime-call
statement and successful emission of the recursive child.
-/
theorem nonpersistentIncrement
    {context : Direct.Context}
    {objectId : Lean.FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (ready :
      BasicBlockEmissionReady context
        (.inc objectId count check false next)) :
    ∃ increment childStatements,
      Direct.emitIncrement context objectId count check =
          .ok increment ∧
        Direct.emitBasicBlock context next =
          .ok childStatements ∧
        Direct.emitBasicBlock context
            (.inc objectId count check false next) =
          .ok (increment :: childStatements) := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock] with increment childStatements
  subst emission
  exact ⟨increment, childStatements, hincrement, hchildStatements, whole⟩

/--
Invert successful nonpersistent-decrement emission into the exact runtime-call
statement and successful emission of the recursive child.
-/
theorem nonpersistentDecrement
    {context : Direct.Context}
    {objectId : Lean.FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (ready :
      BasicBlockEmissionReady context
        (.dec objectId count check false objects next)) :
    ∃ decrement childStatements,
      Direct.emitDecrement context objectId count check objects =
          .ok decrement ∧
        Direct.emitBasicBlock context next =
          .ok childStatements ∧
        Direct.emitBasicBlock context
            (.dec objectId count check false objects next) =
          .ok (decrement :: childStatements) := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock] with decrement childStatements
  subst emission
  exact ⟨decrement, childStatements, hdecrement, hchildStatements, whole⟩

/--
Invert successful machine-word field emission into the exact two local reads,
natural literal, and recursively emitted child.
-/
theorem usizeSet
    {context : Direct.Context}
    {objectId valueId : Lean.FVarId}
    {index : Nat}
    {next : Code .impure}
    (ready :
      BasicBlockEmissionReady context
        (.uset objectId index valueId next)) :
    ∃ object literal value childStatements,
      context.local objectId = .ok object ∧
        Direct.natLiteral context index = .ok literal ∧
        context.local valueId = .ok value ∧
        Direct.emitBasicBlock context next =
          .ok childStatements ∧
        Direct.emitBasicBlock context
            (.uset objectId index valueId next) =
          .ok
            (.expression
                (Direct.runtimeCallWithPrototype
                  "lean_ctor_set_usize" .void
                  Direct.usizeSetParameterTypes
                  [object, literal, value]) ::
              childStatements) := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock] with object value literal childStatements
  subst emission
  exact ⟨object, literal, value, childStatements, hobject, hliteral, hvalue, hchildStatements, whole⟩

/--
Invert successful scalar-field emission into the selected finite scalar type,
the exact two local reads, byte-offset expression, and recursively emitted
child.
-/
theorem scalarSet
    {context : Direct.Context}
    {objectId valueId : Lean.FVarId}
    {wordIndex offset : Nat}
    {type : Lean.Expr}
    {next : Code .impure}
    (ready :
      BasicBlockEmissionReady context
        (.sset objectId wordIndex offset valueId type next)) :
    ∃ supported : Correspondence.ScalarFieldType,
      ∃ object offsetExpression value childStatements,
        supported.supported.expr = type ∧
          context.local objectId = .ok object ∧
          Direct.offsetExpression context wordIndex offset =
            .ok offsetExpression ∧
          context.local valueId = .ok value ∧
          Direct.emitBasicBlock context next =
            .ok childStatements ∧
          Direct.emitScalarUpdate context objectId wordIndex offset
              valueId type =
            .ok
              (.expression
                (Direct.runtimeCallWithPrototype
                  supported.update .void
                  (Direct.scalarUpdateParameterTypes type)
                  [object, offsetExpression, value])) ∧
          Direct.emitBasicBlock context
              (.sset objectId wordIndex offset valueId type next) =
            .ok
              (.expression
                  (Direct.runtimeCallWithPrototype
                    supported.update .void
                    (Direct.scalarUpdateParameterTypes type)
                    [object, offsetExpression, value]) ::
                childStatements) := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock] with update childStatements
  subst emission
  have updateWhole := hupdate
  lowering_cases hupdate [Direct.emitScalarUpdate] with object value operation offsetExpression
  subst hupdate
  obtain ⟨supported, type_eq, operation_eq⟩ := Correspondence.ScalarFieldType.of_updateName hoperation
  subst type
  subst operation
  exact ⟨supported, object, offsetExpression, value, childStatements, rfl, hobject, hoffsetExpression, hvalue,
    hchildStatements, updateWhole, whole⟩

end BasicBlockEmissionReady

end CertiLean.EmitC.Simulation

namespace CertiLean.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

/-- If `context.local fvarId` succeeds with `value`, `Direct.emitBasicBlock` emits `return fvarId` as the single
statement `return value;`. -/
theorem emit_return
    (context : Direct.Context)
    (fvarId : FVarId)
    (value : Surface.Expr)
    (hlocal : context.local fvarId = .ok value) :
    Direct.emitBasicBlock context (.return fvarId) =
      .ok [.return (some value)] := by
  rw [Direct.emitBasicBlock, hlocal]
  rfl

/-- If `context.joinInfo fvarId = some join`, `arguments` has as many entries as the join's parameters, the arguments
emit to `surfaceArguments` and their assignments to the join's parameters emit to `assignments`, then
`Direct.emitBasicBlock` emits the jump as `assignments` followed by a `goto` to the join's label. -/
theorem emit_jump
    {context : Direct.Context}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {surfaceArguments : List Surface.Expr}
    {assignments : List Surface.Statement}
    (hjoin :
      context.joinInfo fvarId = some join)
    (harity :
      arguments.size = join.params.size)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hassignments :
      (join.params.toList.zip surfaceArguments).mapM
          (fun assignment => do
            return Surface.Statement.assign
              (← Direct.parameterExpression assignment.1)
              assignment.2) =
        .ok assignments) :
    Direct.emitBasicBlock context (.jmp fvarId arguments) =
      .ok
        (assignments ++
          [Surface.Statement.goto
            (Direct.binderName join.binderName)]) := by
  simp only [Direct.emitBasicBlock, hjoin, harity,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, harguments]
  change
    (do
      let emittedAssignments ←
        (join.params.toList.zip surfaceArguments).mapM
          (fun (assignment : Param .impure × Surface.Expr) => do
            return Surface.Statement.assign
              (← Direct.parameterExpression assignment.1)
              assignment.2)
      return emittedAssignments ++
        [Surface.Statement.goto
          (Direct.binderName join.binderName)]) =
      .ok
        (assignments ++
          [Surface.Statement.goto
            (Direct.binderName join.binderName)])
  rw [hassignments]
  rfl

/-- If `Direct.natLiteral context 0` succeeds with `zero`, an erased argument emits as the boxed zero
`Direct.boxCall zero`. -/
theorem emitArg_erased
    {context : Direct.Context}
    {zero : Surface.Expr}
    (hzero :
      Direct.natLiteral context 0 = .ok zero) :
    Direct.emitArg context (.erased : Arg .impure) =
      .ok (Direct.boxCall zero) := by
  simp only [Direct.emitArg, Direct.zeroObject, hzero, Bind.bind,
    Except.bind, Pure.pure, Except.pure]

/-- Two free-variable identifiers with equal names are equal. -/
theorem fvarId_eq_of_name_eq
    {left right : FVarId}
    (hequality : left.name = right.name) :
    left = right := by
  cases left
  cases right
  cases hequality
  rfl

/--
The exact source syntax selected by `Direct.isTailCall`. The
predicate recognizes only a full application of the current function whose
result is returned immediately.
-/
structure SelfTailCallSelection
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (next : Code .impure) : Type where
  argumentArray : Array (Arg .impure)
  next_eq :
    next = .return declaration.fvarId
  declarationValue :
    declaration.value =
      .fap context.currentFunction argumentArray

/--
A successful tail-call test determines the exact self-call and
return syntax, including its argument array.
-/
def isTailCall_decompose
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (htail :
      Direct.isTailCall context (.let declaration next) = true) :
    SelfTailCallSelection context declaration next := by
  cases next <;> simp [Direct.isTailCall] at htail
  case «return» resultId =>
    rw [Utf8.FVarId.bytesBEq_eq, Utf8.Name.bytesBEq_eq] at htail
    cases hvalue : declaration.value with
    | lit literal =>
        simp [hvalue] at htail
    | erased =>
        simp [hvalue] at htail
    | proj _ _ _ purity =>
        cases purity
    | const _ _ _ purity =>
        cases purity
    | fvar functionId arguments =>
        simp [hvalue] at htail
    | ctor info arguments purity =>
        cases purity
        simp [hvalue] at htail
    | oproj index fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | uproj index fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | sproj wordIndex offset fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | fap functionName argumentArray purity =>
        simp only [hvalue, Bool.and_eq_true] at htail
        have hresult :
            resultId = declaration.fvarId :=
          eq_of_beq htail.1
        have hfunction :
            context.currentFunction = functionName :=
          Name.beq_iff_eq.mp htail.2
        refine
          { argumentArray := argumentArray
            next_eq := ?_
            declarationValue := ?_ }
        · rw [hresult]
        · simpa only [hfunction] using hvalue
    | pap functionName arguments purity =>
        cases purity
        simp [hvalue] at htail
    | box type fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | unbox fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | isShared fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | reset fields fvarId purity =>
        cases purity
        simp [hvalue] at htail
    | reuse fvarId info updateHeader arguments purity =>
        cases purity
        simp [hvalue] at htail

/--
Joint source-shape and emitter certificate for the tail-call branch selected
by the basic-block emitter.
-/
structure SelfTailCallBasicBlockEmission
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (statements : List Surface.Statement) : Type where
  selection :
    SelfTailCallSelection context declaration next
  tailCall :
    TailCallEmission context declaration statements
  tailCallEmission :
    Direct.emitTailCall context declaration = .ok statements
  basicBlockEmission :
    Direct.emitBasicBlock context (.let declaration next) =
      .ok statements

/--
The successful tail branch of `Direct.emitBasicBlock` exposes both the exact
self-call source syntax and the complete generated statement list.
-/
def emitBasicBlock_tailCall_decompose
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {statements : List Surface.Statement}
    (htail :
      Direct.isTailCall context (.let declaration next) = true)
    (hemitted :
      Direct.emitBasicBlock context (.let declaration next) =
        .ok statements) :
    SelfTailCallBasicBlockEmission context declaration next
      statements := by
  have htailEmission :
      Direct.emitTailCall context declaration = .ok statements := by
    simpa only [Direct.emitBasicBlock, htail, ite_true] using hemitted
  exact
    { selection := isTailCall_decompose htail
      tailCall := emitTailCall_decompose htailEmission
      tailCallEmission := htailEmission
      basicBlockEmission := hemitted }

/--
Source execution evidence for the exact self-tail-call syntax selected by the
emitter. The abstract runtime call and write/read law remain named
refinement obligations.
-/
structure SelfTailCallSourceExecution
    (rt : RuntimeModel)
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (statements : List Surface.Statement)
    (emission :
      SelfTailCallBasicBlockEmission context declaration next
        statements)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State) : Type where
  values : List rt.Value
  callState : rt.State
  result : rt.Value
  arguments :
    EvalArgs rt sourceState
      emission.selection.argumentArray.toList values
  call :
    rt.call context.currentFunction values sourceState callState
      result
  resultReadback :
    rt.read
        (rt.write callState declaration.fvarId result)
        declaration.fvarId =
      some result

/--
The source-side self-tail-call certificate constructs the exact impure-LCNF
big-step derivation selected by `Direct.isTailCall`.
-/
theorem SelfTailCallSourceExecution.toExec
    {rt : RuntimeModel}
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {statements : List Surface.Statement}
    {emission :
      SelfTailCallBasicBlockEmission context declaration next
        statements}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    (execution :
      SelfTailCallSourceExecution rt context declaration next
        statements emission sourceJoins sourceState) :
    Exec rt sourceJoins sourceState (.let declaration next)
      (.returned execution.result
        (rt.write execution.callState declaration.fvarId
          execution.result)) := by
  have hvalue :
      EvalLet rt sourceState declaration.type declaration.value
        execution.callState execution.result := by
    simpa only [emission.selection.declarationValue] using
      (EvalLet.fullApply execution.arguments execution.call)
  have hnext :
      Exec rt sourceJoins
        (rt.write execution.callState declaration.fvarId
          execution.result)
        next
        (.returned execution.result
          (rt.write execution.callState declaration.fvarId
            execution.result)) := by
    simpa only [emission.selection.next_eq] using
      (Exec.return execution.resultReadback)
  exact .letStep hvalue hnext

/--
Invert the source `let` and immediate return selected by a
self-tail call. The result equality is retained explicitly so an execution
induction indexed by an arbitrary `ExecResult` can rewrite to the canonical
call result and post-call local state.
-/
theorem SelfTailCallSourceExecution.ofEvalLetAndNext
    {rt : RuntimeModel}
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {statements : List Surface.Statement}
    {emission :
      SelfTailCallBasicBlockEmission context declaration next
        statements}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {sourceValue : rt.Value}
    {sourceResult : ExecResult rt}
    (valueStep :
      EvalLet rt sourceState declaration.type declaration.value
        evaluatedState sourceValue)
    (nextExecution :
      Exec rt sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (writeReadback :
      rt.read
          (rt.write evaluatedState declaration.fvarId sourceValue)
          declaration.fvarId =
        some sourceValue) :
    ∃ execution :
        SelfTailCallSourceExecution rt context declaration next
          statements emission sourceJoins sourceState,
      sourceResult =
        .returned execution.result
          (rt.write execution.callState declaration.fvarId
            execution.result) := by
  rw [emission.selection.declarationValue] at valueStep
  cases valueStep with
  | fullApply arguments call =>
      rw [emission.selection.next_eq] at nextExecution
      cases nextExecution with
      | «return» resultReadback =>
          rw [writeReadback] at resultReadback
          cases resultReadback
          exact
            ⟨{ values := _
               callState := evaluatedState
               result := sourceValue
               arguments := arguments
               call := call
               resultReadback := writeReadback },
              rfl⟩

/--
A join declaration occurs on the continuation spine traversed by
`emitJoinPoints`. This relation is defined over Lean's actual impure LCNF
datatype.
-/
inductive JoinOnSpine (target : FunDecl .impure) :
    Code .impure → Prop where
  | head (next : Code .impure) :
      JoinOnSpine target (.jp target next)
  | joinNext
      (declaration : FunDecl .impure)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target (.jp declaration next)
  | letNext
      (declaration : LetDecl .impure)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target (.let declaration next)
  | objectSetNext
      (objectId : FVarId)
      (index : Nat)
      (value : Arg .impure)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target (.oset objectId index value next)
  | usizeSetNext
      (objectId : FVarId)
      (index : Nat)
      (valueId : FVarId)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target (.uset objectId index valueId next)
  | scalarSetNext
      (objectId : FVarId)
      (wordIndex offset : Nat)
      (valueId : FVarId)
      (type : Expr)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target
        (.sset objectId wordIndex offset valueId type next)
  | setTagNext
      (objectId : FVarId)
      (tag : Nat)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target (.setTag objectId tag next)
  | incrementNext
      (objectId : FVarId)
      (count : Nat)
      (check persistent : Bool)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target
        (.inc objectId count check persistent next)
  | decrementNext
      (objectId : FVarId)
      (count : Nat)
      (check persistent : Bool)
      (objects : Option Nat)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target
        (.dec objectId count check persistent objects next)
  | deleteNext
      (objectId : FVarId)
      (next : Code .impure)
      (membership : JoinOnSpine target next) :
      JoinOnSpine target (.del objectId next)

/--
A join occurs on the declaration-producing continuation spine traversed by
`declareVariables`. The extra premise on `letNext` records the
exact point where the emitter would otherwise stop collecting declarations
because it recognized a tail call.
-/
inductive DeclaredJoinOnSpine
    (context : Direct.Context)
    (target : FunDecl .impure) :
    Code .impure → Prop where
  | head (next : Code .impure) :
      DeclaredJoinOnSpine context target (.jp target next)
  | joinNext
      (declaration : FunDecl .impure)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target (.jp declaration next)
  | letNext
      (declaration : LetDecl .impure)
      (next : Code .impure)
      (notTail :
        ¬Direct.isTailCall context (.let declaration next))
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target (.let declaration next)
  | objectSetNext
      (objectId : FVarId)
      (index : Nat)
      (value : Arg .impure)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target
        (.oset objectId index value next)
  | usizeSetNext
      (objectId : FVarId)
      (index : Nat)
      (valueId : FVarId)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target
        (.uset objectId index valueId next)
  | scalarSetNext
      (objectId : FVarId)
      (wordIndex offset : Nat)
      (valueId : FVarId)
      (type : Expr)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target
        (.sset objectId wordIndex offset valueId type next)
  | setTagNext
      (objectId : FVarId)
      (tag : Nat)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target
        (.setTag objectId tag next)
  | incrementNext
      (objectId : FVarId)
      (count : Nat)
      (check persistent : Bool)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target
        (.inc objectId count check persistent next)
  | decrementNext
      (objectId : FVarId)
      (count : Nat)
      (check persistent : Bool)
      (objects : Option Nat)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target
        (.dec objectId count check persistent objects next)
  | deleteNext
      (objectId : FVarId)
      (next : Code .impure)
      (membership : DeclaredJoinOnSpine context target next) :
      DeclaredJoinOnSpine context target (.del objectId next)

/--
Every declaration-producing spine is also the label-emission spine.
-/
theorem DeclaredJoinOnSpine.toJoinOnSpine
    {context : Direct.Context}
    {target : FunDecl .impure}
    {code : Code .impure}
    (membership : DeclaredJoinOnSpine context target code) :
    JoinOnSpine target code := by
  induction membership with
  | head next =>
      exact .head next
  | joinNext declaration next _ inductionHypothesis =>
      exact .joinNext declaration next inductionHypothesis
  | letNext declaration next _ _ inductionHypothesis =>
      exact .letNext declaration next inductionHypothesis
  | objectSetNext objectId index value next _ inductionHypothesis =>
      exact .objectSetNext objectId index value next inductionHypothesis
  | usizeSetNext objectId index valueId next _ inductionHypothesis =>
      exact .usizeSetNext objectId index valueId next inductionHypothesis
  | scalarSetNext objectId wordIndex offset valueId type next _
      inductionHypothesis =>
      exact .scalarSetNext objectId wordIndex offset valueId type next
        inductionHypothesis
  | setTagNext objectId tag next _ inductionHypothesis =>
      exact .setTagNext objectId tag next inductionHypothesis
  | incrementNext objectId count check persistent next _
      inductionHypothesis =>
      exact .incrementNext objectId count check persistent next
        inductionHypothesis
  | decrementNext objectId count check persistent objects next _
      inductionHypothesis =>
      exact .decrementNext objectId count check persistent objects next
        inductionHypothesis
  | deleteNext objectId next _ inductionHypothesis =>
      exact .deleteNext objectId next inductionHypothesis

/--
A parameter of a join on the declaration-producing spine occurs in the exact
declaration list for the enclosing code.
-/
theorem DeclaredJoinOnSpine.declarationMember
    {context : Direct.Context}
    {target : FunDecl .impure}
    {code : Code .impure}
    (spine : DeclaredJoinOnSpine context target code)
    {declarations : List (Surface.CType × String)}
    (hproduction :
      ConstructorCorrespondence.declarations? context code =
        some declarations)
    {parameter : Param .impure}
    (parameterMember : parameter ∈ target.params.toList) :
    ∃ surfaceType,
      Direct.ofImpureType parameter.type = .ok surfaceType ∧
        (surfaceType, Direct.binderName parameter.binderName) ∈
          declarations := by
  induction spine generalizing declarations with
  | head next =>
      cases hparameters :
          ConstructorCorrespondence.parameterDeclarations?
            target.params.toList with
      | none =>
          simp [ConstructorCorrespondence.declarations?,
            hparameters] at hproduction
      | some parameterDeclarations =>
          cases hrest :
              ConstructorCorrespondence.declarations?
                context next with
          | none =>
              simp [ConstructorCorrespondence.declarations?,
                hparameters, hrest] at hproduction
          | some rest =>
              simp [ConstructorCorrespondence.declarations?,
                hparameters, hrest] at hproduction
              subst declarations
              obtain ⟨surfaceType, typeEmission,
                  declarationMember⟩ :=
                ConstructorCorrespondence.parameterDeclarations_member
                  hparameters parameterMember
              exact
                ⟨surfaceType, typeEmission,
                  List.mem_append_left rest declarationMember⟩
  | joinNext declaration next _ inductionHypothesis =>
      cases hparameters :
          ConstructorCorrespondence.parameterDeclarations?
            declaration.params.toList with
      | none =>
          simp [ConstructorCorrespondence.declarations?,
            hparameters] at hproduction
      | some parameterDeclarations =>
          cases hrest :
              ConstructorCorrespondence.declarations?
                context next with
          | none =>
              simp [ConstructorCorrespondence.declarations?,
                hparameters, hrest] at hproduction
          | some rest =>
              simp [ConstructorCorrespondence.declarations?,
                hparameters, hrest] at hproduction
              subst declarations
              obtain ⟨surfaceType, typeEmission,
                  declarationMember⟩ :=
                inductionHypothesis hrest
              exact
                ⟨surfaceType, typeEmission,
                  List.mem_append_right parameterDeclarations
                    declarationMember⟩
  | letNext declaration next notTail _ inductionHypothesis =>
      cases htype :
          Direct.ofImpureType declaration.type with
      | error error =>
          simp [ConstructorCorrespondence.declarations?,
            notTail, ConstructorCorrespondence.resultValue?, htype]
            at hproduction
      | ok declarationType =>
          cases hrest :
              ConstructorCorrespondence.declarations?
                context next with
          | none =>
              simp [ConstructorCorrespondence.declarations?,
                notTail, ConstructorCorrespondence.resultValue?, htype,
                hrest] at hproduction
          | some rest =>
              simp [ConstructorCorrespondence.declarations?,
                notTail, ConstructorCorrespondence.resultValue?, htype,
                hrest] at hproduction
              subst declarations
              obtain ⟨surfaceType, typeEmission,
                  declarationMember⟩ :=
                inductionHypothesis hrest
              exact
                ⟨surfaceType, typeEmission,
                  by simp [declarationMember]⟩
  | objectSetNext objectId index value next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction
  | usizeSetNext objectId index valueId next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction
  | scalarSetNext objectId wordIndex offset valueId type next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction
  | setTagNext objectId tag next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction
  | incrementNext objectId count check persistent next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction
  | decrementNext objectId count check persistent objects next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction
  | deleteNext objectId next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa [ConstructorCorrespondence.declarations?] using
        hproduction

/--
A parameter of a join on the declaration-producing spine occurs as its exact
uninitialized automatic declaration in the Surface C list returned by
`declareVariables`.
-/
theorem DeclaredJoinOnSpine.declarationStatementMember
    {context : Direct.Context}
    {target : FunDecl .impure}
    {code : Code .impure}
    (spine : DeclaredJoinOnSpine context target code)
    {statements : List Surface.Statement}
    (hemitted :
      Direct.declareVariables context code = .ok statements)
    {parameter : Param .impure}
    (parameterMember : parameter ∈ target.params.toList) :
    ∃ surfaceType,
      Direct.ofImpureType parameter.type = .ok surfaceType ∧
        .declare .automatic surfaceType
            (Direct.binderName parameter.binderName) none ∈
          statements := by
  obtain ⟨declarations, hproduction, statements_eq⟩ :=
    ConstructorCorrespondence.declareVariables_text hemitted
  obtain ⟨surfaceType, typeEmission, declarationMember⟩ :=
    spine.declarationMember hproduction parameterMember
  refine ⟨surfaceType, typeEmission, ?_⟩
  rw [statements_eq]
  simpa [Surface.Statement.codeDeclarations] using
    (List.mem_map_of_mem
      (f := fun declaration : Surface.CType × String =>
        Surface.Statement.declare .automatic declaration.1
          declaration.2 none)
      declarationMember)

/--
Position of a join label in the Surface C list returned by
`emitJoinPoints`.
-/
structure SurfaceJoinPlacement
    (context : Direct.Context)
    (target : FunDecl .impure)
    (statements : List Surface.Statement)
    (body : Surface.Statement)
    (before after : List Surface.Statement) : Prop where
  bodyEmission :
    Direct.emitCode context target.value = .ok body
  statements_eq :
    statements =
      before ++
        Surface.Statement.label
            (Direct.binderName target.binderName) [body] ::
          after

/-- If `target` is a join on the continuation spine of `code` and `Direct.emitJoinPoints context code` succeeds with
`statements`, then `statements` contains the label of `target` with its emitted body at some position
(`SurfaceJoinPlacement`). -/
theorem JoinOnSpine.emission
    {context : Direct.Context}
    {target : FunDecl .impure}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (membership : JoinOnSpine target code)
    (hemitted :
      Direct.emitJoinPoints context code = .ok statements) :
    ∃ body before after,
      SurfaceJoinPlacement context target statements
        body before after := by
  induction membership generalizing statements with
  | head next =>
      obtain ⟨targetId, targetName, targetParams,
        targetType, targetValue⟩ := target
      lowering_cases hemitted [Direct.emitJoinPoints] with body rest
      subst hemitted
      exact ⟨body, [], rest, {
        bodyEmission := hbody
        statements_eq := by rfl
      }⟩
  | joinNext declaration next _ inductionHypothesis =>
      obtain ⟨declarationId, declarationName, declarationParams,
        declarationType, declarationValue⟩ := declaration
      lowering_cases hemitted [Direct.emitJoinPoints] with body rest
      subst hemitted
      obtain ⟨targetBody, before, after, placement⟩ :=
        inductionHypothesis hrest
      exact ⟨
        targetBody,
          Surface.Statement.label
              (Direct.binderName declarationName)
              [body] ::
            before,
        after, {
        bodyEmission := placement.bodyEmission
        statements_eq := by
          rw [placement.statements_eq]
          rfl
      }⟩
  | letNext declaration next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | objectSetNext objectId index value next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | usizeSetNext objectId index valueId next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | scalarSetNext objectId wordIndex offset valueId type next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | setTagNext objectId tag next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | incrementNext objectId count check persistent next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | decrementNext objectId count check persistent objects next _
      inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted
  | deleteNext objectId next _ inductionHypothesis =>
      apply inductionHypothesis
      simpa only [Direct.emitJoinPoints] using hemitted

/--
Position of a selected join label in the Surface C code block returned
by `emitCode`.
-/
structure SurfaceCodeJoinPlacement
    (context : Direct.Context)
    (target : FunDecl .impure)
    (statement : Surface.Statement)
    (body : Surface.Statement)
    (before after : List Surface.Statement) : Prop where
  bodyEmission :
    Direct.emitCode context target.value = .ok body
  statement_eq :
    statement =
      Surface.Statement.codeBlock
        (before ++
          Surface.Statement.label
              (Direct.binderName target.binderName) [body] ::
            after)

/--
Position of a selected join label together with the complete
declaration prefix emitted for the enclosing code and the selected join's
parameter declarations.
-/
structure DeclaredSurfaceCodeJoinPlacement
    (context : Direct.Context)
    (code : Code .impure)
    (target : FunDecl .impure)
    (statement : Surface.Statement)
    (body : Surface.Statement)
    (before after : List Surface.Statement) : Prop where
  placement :
    SurfaceCodeJoinPlacement context target statement body before after
  declarationsPrefix :
    ∀ {declarations},
      Direct.declareVariables context code = .ok declarations →
        ∃ rest, before = declarations ++ rest
  parameterDeclaration :
    ∀ {parameter : Param .impure},
      parameter ∈ target.params.toList →
        ∃ surfaceType,
          Direct.ofImpureType parameter.type = .ok surfaceType ∧
            .declare .automatic surfaceType
                (Direct.binderName parameter.binderName) none ∈
              before

/--
Every declaration produced for the enclosing code occurs before the selected
join label.
-/
theorem DeclaredSurfaceCodeJoinPlacement.declarationMember
    {context : Direct.Context}
    {code : Code .impure}
    {target : FunDecl .impure}
    {statement body : Surface.Statement}
    {before after declarations : List Surface.Statement}
    (placement :
      DeclaredSurfaceCodeJoinPlacement context code target statement
        body before after)
    {declaration : Surface.Statement}
    (declarationsEmission :
      Direct.declareVariables context code = .ok declarations)
    (member : declaration ∈ declarations) :
    declaration ∈ before := by
  obtain ⟨rest, prefix_eq⟩ :=
    placement.declarationsPrefix declarationsEmission
  rw [prefix_eq]
  exact List.mem_append_left rest member

/--
`emitCode` places every parameter declaration of a join on the
declaration-producing spine before that join's generated label.
-/
theorem DeclaredJoinOnSpine.codeEmission
    {context : Direct.Context}
    {target : FunDecl .impure}
    {code : Code .impure}
    {statement : Surface.Statement}
    (spine : DeclaredJoinOnSpine context target code)
    (hemitted :
      Direct.emitCode context code = .ok statement) :
    ∃ body before after,
      DeclaredSurfaceCodeJoinPlacement context code target statement
        body before after := by
  lowering_cases hemitted [Direct.emitCode] with declarations basic joins
  subst hemitted
  obtain ⟨body, before, after, joinPlacement⟩ :=
    spine.toJoinOnSpine.emission hjoins
  refine
    ⟨body, declarations ++ basic ++ before, after, {
      placement := {
        bodyEmission := joinPlacement.bodyEmission
        statement_eq := by
          rw [joinPlacement.statements_eq]
          simp only [List.append_assoc]
      }
      declarationsPrefix := by
        intro actualDeclarations actualEmission
        rw [hdeclarations] at actualEmission
        injection actualEmission with declarations_eq
        subst actualDeclarations
        exact
          ⟨basic ++ before, by
            simp only [List.append_assoc]⟩
      parameterDeclaration := ?_
    }⟩
  intro parameter parameterMember
  obtain ⟨surfaceType, typeEmission,
      declarationMember⟩ :=
    spine.declarationStatementMember hdeclarations
      parameterMember
  exact
    ⟨surfaceType, typeEmission,
      List.mem_append_left before
        (List.mem_append_left basic
          declarationMember)⟩

end CertiLean.EmitC.SemanticBridge
