/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.LetCall
public import CertiLean.Simulation.Concrete.Let.LiteralStep
public import CertiLean.Simulation.Concrete.Let.WordNames
public import CertiLean.Simulation.Concrete.WordProgramStore

/-!
# Natural literals of 64 bits, as a call and a store

The step `let x := n` for a natural number `n` with `2 ^ 32 ≤ n < 2 ^ 63`, in the form that
`LocatedRecursiveWith.letCallTo` takes (`LocatedEntryRelation.wordLetSimulation`). The emitter
writes the call `lean_uint64_to_nat(n##ULL)` of the inline function of `lean.h`, which returns the
tagged word of `n` without a call of the runtime library, so the step has no premise on the runtime.

A smaller literal is the call `lean_unsigned_to_nat`. A literal from `2 ^ 63` on is an object that
the runtime library allocates, which this step does not take (`LocatedRecursiveWith.wordNaturalLet`
takes both ranges, under the premises of the allocation).

The results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The step `let x := n` for a natural literal `n` with `2 ^ 32 ≤ n < 2 ^ 63`, for every result
relation, tail and lexical root: from a located entry of the `let` and its source execution, the
`let` has a recursive simulation when its continuation `next` has one from the entry after the call
(`nextSimulation`). The program declares `lean_uint64_to_nat` (`boundary`), no local of the function
hides that name (`absent`), and the literals of `primitives` are those of the 64-bit runtime
(`literalRefinement`). -/
theorem LocatedEntryRelation.wordLetSimulation
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {ids : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceJoins : JoinEnv}
    {sourceState : Runtime.State} {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (boundary : WordProgramBoundary program)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (target : directContext.target = LP64ClightContext.context.target)
    {declaration : LetDecl .impure} {next : Code .impure} {value : Nat}
    (valueShape : declaration.value = .lit (.nat value))
    (notSmall : ¬ value < UInt32.size) (small : value < 2 ^ 63)
    (object : Direct.isObjectType declaration.type = true)
    (located :
      LocatedEntryRelation program runtime ids directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState (.let declaration next) clightTail root)
    (absent : targetLocals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next) sourceResult)
    (nextSimulation :
      ∀ {value : Runtime.Value} {childLowering : ToClight.State}
        {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        (outcome :
          LetCallOutcome program runtime ids targetLocals allocation sourceState sourceState
            targetMemory destination value),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState value →
        targetMemory.PreservesExistingBlocks outcome.callMemory →
        LocatedEntryRelation program runtime ids directContext lowered.function
          lowered.stringTable functionContinuation childLowering targetLocals childTemps
          outcome.laterAllocation outcome.finalMemory sourceJoins
          (sourceState.write declaration.fvarId value) next clightTail root →
        SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
        Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
          next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
            sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
            clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail := isTailCall_let_literal (context := directContext) (next := next) valueShape
  have fits : value < UInt64.size := Nat.lt_trans small (by decide)
  obtain ⟨evaluated, result, valueStep, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have concrete : Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) sourceState evaluated
      result :=
    concreteLiteralEvaluation literalRefinement (by simpa only [valueShape] using valueStep)
  obtain ⟨rfl, rfl⟩ := concrete.deterministic (.natImmediate small)
  obtain ⟨destination⟩ := located.entry.leadingLetLocal notTail
  obtain ⟨block, lookup⟩ := located.letTargetLookup destination
  have destinationType := letObjectDestinationType destination object
  have relation := located.entry.invariant.state
  have objectLookup := lookup
  rw [destinationType] at objectLookup
  obtain ⟨_, afterCall, stored, run, _, effect⟩ :=
    boundary.smallWordStoreUniform runtime small lowered.function targetLocals targetTemps
      targetMemory absent relation.callerLocals (WordNatural.fresh loweringState).identifier
      objectLookup (left := ToClight.localExpr destination.generatedLocal.binding)
      (by rw [ToClight.localExpr, destination.generatedLocal.kind, destinationType])
  obtain ⟨later, extension, _, paired⟩ := relation.preserveTarget effect.preserved
  let outcome : LetCallOutcome program runtime ids targetLocals allocation evaluated evaluated
      targetMemory destination (.tagged value) :=
    { resultValue := .long (taggedWord value)
      laterAllocation := later
      callMemory := afterCall
      finalMemory := stored
      block
      initialRelation := relation
      allocationExtension := extension
      frame := effect.preserved.preservesReservedBlocks
        (fun _ ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup)
      destinationLookup := lookup
      assignment := by rw [destinationType]; exact effect.assigned
      valueRelated := ⟨.tagged value small, trivial⟩
      byValue := by rw [destinationType]; exact .pointer _ _
      casted := by rw [destinationType]; exact fun _ => rfl
      evaluatedRead_eq := fun _ => rfl
      finalRelation := paired.writeAssignLocal objectLookup declaration.fvarId _ effect.assigned }
  have emission := WordNatural.emitLet target destination notSmall fits valueShape
  obtain ⟨statement, lowering, singleton⟩ :=
    ToClight.lowerStatements_singleton_success (WordNatural.lowerPrefix destination fits)
  obtain rfl := (List.cons.inj singleton).1
  exact FramedLocatedEntryRelation.literalCallLetSimulation literalRefinement valueShape
    (by rw [valueShape]; exact object) destination valueStep concrete emission lowering run
    (by simp [literalCallClightStatement]) sourceTyped sourceExecution fun typed nextExecution =>
      nextSimulation outcome valueStep effect.preserved
        (located.afterLetCall notTail emission lowering
          (by simp [literalCallClightStatement, Clight.StatementList.declaredLabels,
            Clight.Statement.declaredLabels])
          outcome)
        typed nextExecution

end CertiLean.CompCert.V318.Concrete.Runtime
