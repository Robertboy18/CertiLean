/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Concrete.Let.Word
public import CertiLean.Simulation.Concrete.Let.LiteralStep
public import CertiLean.Simulation.Concrete.Let.WordNames

/-! Recursive word-literal steps at every lexical root. -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation Laws

local notation "ctx" => LP64ClightContext.context

/-- One exact source evaluation, uniform target prefix, and its located child. -/
structure WordNaturalLetEdge
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) (ids : ProjectionHeaderClight.Identifiers)
    (direct : Direct.Context) (function : Clight.Function)
    (strings : ToClight.StringTable)
    (functionContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (state : ToClight.State)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (world : BlockAllocation) (memory : Memory.State) (joins : JoinEnv)
    (source : Runtime.State) (decl : LetDecl .impure) (next : Code .impure)
    (value : Nat) (tail : List Clight.Statement) (root : Option LexicalRoot) where
  destination : LetLocal direct ctx state decl
  evaluated : Runtime.State
  sourceValue : Runtime.Value
  sourceEvaluation : EvalLet (Runtime.model primitives) source decl.type decl.value
    evaluated sourceValue
  concreteEvaluation : Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
    source evaluated sourceValue
  execution : ObjectLiteralLetExecution program runtime ids locals temps world source
    evaluated sourceValue memory destination (WordNatural.fresh state)
  traces : List (clightModel program runtime).Trace
  targetSteps : ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.executing function
        (literalCallClightStatement destination WordNatural.functionExpression
          [WordNatural.argument value] (WordNatural.fresh state))
        continuation locals temps memory) traces
      (.executing function .skip continuation locals
        (temps.set (WordNatural.fresh state).identifier execution.resultValue)
        execution.finalMemory)
  silent : ∀ trace ∈ traces, trace = runtime.emptyTrace
  child : FramedLocatedEntryRelation program runtime ids direct function strings
    functionContinuation (WordNatural.fresh state).finalState locals
    (temps.set (WordNatural.fresh state).identifier execution.resultValue)
    execution.laterAllocation execution.finalMemory joins
    (evaluated.write decl.fvarId sourceValue) next tail root

section

variable
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {ids : ProjectionHeaderClight.Identifiers} {direct : Direct.Context}
    {function : Clight.Function} {strings : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {state : ToClight.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {world : BlockAllocation} {memory : Memory.State} {joins : JoinEnv}
    {source evaluated : Runtime.State} {sourceValue : Runtime.Value}
    {decl : LetDecl .impure} {next : Code .impure} {value : Nat}
    {tail : List Clight.Statement} {root : Option LexicalRoot}

/-- The located entry and concrete allocator produce the entire word edge. -/
theorem WordNaturalLetEdge.ofLocatedEntry
    (boundary : WordProgramBoundary program)
    (allocator : Includes WordNatRuntimeLayer.Call runtime)
    (located : FramedLocatedEntryRelation program runtime ids direct function strings
      functionContinuation state locals temps world memory joins source (.let decl next) tail root)
    (target : direct.target = LP64ClightContext.context.target)
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : decl.value = .lit (.nat value))
    (valueStep : EvalLet (Runtime.model primitives) source decl.type decl.value evaluated sourceValue)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (object : Direct.isObjectType decl.type = true)
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none) :
    Nonempty (WordNaturalLetEdge program runtime primitives ids direct function strings
      functionContinuation state locals temps world memory joins source decl next value tail root) := by
  have notTail := isTailCall_let_literal (context := direct) (next := next) shape
  obtain ⟨destination⟩ := located.located.entry.leadingLetLocal notTail
  obtain ⟨block, lookup⟩ := located.located.letTargetLookup destination
  obtain ⟨execution, traces, run, silent⟩ := wordNaturalLetExecutionUniform boundary allocator
    target destination notSmall fits shape object valueStep literalRefinement function locals temps
    memory absent lookup located.located.entry.invariant.state located.frame
  have concrete : Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value)
      source evaluated sourceValue := concreteLiteralEvaluation literalRefinement (by
        simpa only [shape] using valueStep)
  exact ⟨⟨destination, evaluated, sourceValue, valueStep, concrete, execution, traces, run, silent,
    located.afterObjectLiteralLet notTail execution⟩⟩

/-- The child sequence chooses a continuation for one fixed prefix execution. -/
theorem FramedLocatedEntryRelation.wordNaturalLetSimulation
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation : ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
    (boundary : WordProgramBoundary program)
    (allocator : Includes WordNatRuntimeLayer.Call runtime)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (target : direct.target = LP64ClightContext.context.target)
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : decl.value = .lit (.nat value)) (object : Direct.isObjectType decl.type = true)
    (located : FramedLocatedEntryRelation program runtime ids direct function strings
      functionContinuation state locals temps world memory joins source (.let decl next) tail root)
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    (sourceTyped : SourceStateTyped direct source)
    (sourceExecution : Exec (Runtime.model primitives) joins source (.let decl next) sourceResult)
    (nextSimulation : ∀ edge : WordNaturalLetEdge program runtime primitives ids direct function
        strings functionContinuation state locals temps world memory joins source decl next value tail root,
      SourceStateTyped direct (edge.evaluated.write decl.fvarId edge.sourceValue) →
      Exec (Runtime.model primitives) joins (edge.evaluated.write decl.fvarId edge.sourceValue)
        next sourceResult →
      Nonempty (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation direct ctx
        (WordNatural.fresh state).finalState (Clight1FunctionEntry program runtime) function
        executionContinuation locals
        (temps.set (WordNatural.fresh state).identifier edge.execution.resultValue)
        edge.execution.finalMemory joins (edge.evaluated.write decl.fvarId edge.sourceValue)
        next sourceResult tail)) :
    Nonempty (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation direct ctx state
      (Clight1FunctionEntry program runtime) function executionContinuation locals temps memory
      joins source (.let decl next) sourceResult tail) := by
  obtain ⟨_, _, valueStep, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨edge⟩ := WordNaturalLetEdge.ofLocatedEntry boundary allocator located target
    notSmall fits shape valueStep literalRefinement object absent
  obtain ⟨statement, lowering, singleton⟩ :=
    ToClight.lowerStatements_singleton_success (WordNatural.lowerPrefix edge.destination fits)
  have statement_eq := (List.cons.inj singleton).1
  subst statement
  exact literalCallLetSimulation literalRefinement shape (by rw [shape]; exact object)
    edge.destination edge.sourceEvaluation edge.concreteEvaluation
    (WordNatural.emitLet target edge.destination notSmall fits shape)
    lowering edge.targetSteps (by simp [literalCallClightStatement]) sourceTyped sourceExecution
    (nextSimulation edge)

end

/-- A word literal extends recursive simulation at every frame, invariant and lexical root. -/
theorem LocatedRecursiveWith.wordNaturalLet
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      ctx runtimeHeader main}
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {ids : ProjectionHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {direct : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {joins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation : ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
    {tail : List Clight.Statement} {root : Option LexicalRoot}
    (environment : ErasedLetProgramEnvironment certified program runtime functionDeclaration direct
      lowered.function)
    (boundary : WordProgramBoundary program)
    (allocator : Includes WordNatRuntimeLayer.Call runtime)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {decl : LetDecl .impure} {next : Code .impure} {value : Nat}
    (shape : decl.value = .lit (.nat value)) (notSmall : ¬ value < UInt32.size)
    (fits : value < UInt64.size) (object : Direct.isObjectType decl.type = true)
    (preserves : LetPreservesWith invariant primitives decl)
    (nextRecursive : LocatedRecursiveWith frame invariant program runtime primitives ids direct
      lowered functionContinuation executionContinuation locals rootAllocation joins sourceResult
      resultRelation next tail root [FrameReady program runtime locals]) :
    LocatedRecursiveWith frame invariant program runtime primitives ids direct lowered
      functionContinuation executionContinuation locals rootAllocation joins sourceResult resultRelation
      (.let decl next) tail root [FrameReady program runtime locals] :=
  introWith fun premises located held sourceTyped holds rootExtension preserved sourceExecution => by
    obtain ⟨baseline⟩ := held _ (List.mem_singleton.mpr rfl)
    exact FramedLocatedEntryRelation.wordNaturalLetSimulation boundary allocator literalRefinement
      (programNatLiteralTargetCompatibilityAtDeclaration certified environment.directContext_eq rfl).target_eq
      notSmall fits shape object ⟨located, baseline⟩ (environment.wordIdentifierAbsent located)
      sourceTyped sourceExecution fun edge childTyped nextExecution =>
        nextRecursive.elimWith premises edge.child.located
          (fun premise member => by
            rw [List.mem_singleton.mp member]
            exact ⟨edge.child.frame⟩)
          childTyped (preserves.holds holds edge.sourceEvaluation)
          (rootExtension.trans edge.execution.allocationExtension)
          ((preserved.existing premises edge.execution.callPreservation).assignLocation
            premises edge.execution.destinationLookup edge.execution.assignment)
          nextExecution

end CertiLean.CompCert.V318.Concrete.Runtime
