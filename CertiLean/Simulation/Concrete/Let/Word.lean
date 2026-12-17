/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.WordProgramRelation
import CertiLean.Simulation.Concrete.Let.ObjectLiteral

/-! Exact LP64 word-literal execution and its located continuation. -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.Simulation Laws

local notation "ctx" => LP64ClightContext.context
local notation "objectPointer" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

/-- The same concrete execution supplies the prefix steps and the successor relation. -/
theorem wordNaturalLetExecutionUniform
    {program : CheckedProgram} (boundary : WordProgramBoundary program)
    {runtime : Runtime.Interface} (allocator : Includes WordNatRuntimeLayer.Call runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {ids : ProjectionHeaderClight.Identifiers}
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl)
    {value : Nat} (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : decl.value = .lit (.nat value))
    (object : Direct.isObjectType decl.type = true)
    {source evaluated : CertiLean.Runtime.State} {sourceValue : CertiLean.Runtime.Value}
    (valueStep : EvalLet (CertiLean.Runtime.model primitives)
      source decl.type decl.value evaluated sourceValue)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State)
    (absent : locals wordName = none)
    {destinationBlock : Block}
    (lookup : locals destination.generatedLocal.binding.identifier =
      some (destinationBlock, destination.generatedLocal.binding.type))
    {world : BlockAllocation}
    (relation : GeneratedFunctionStateRelation ids program.composites locals world source memory)
    (frame : Global.ProgramLocalFrameBaseline program runtime locals memory) :
    ∃ execution : ObjectLiteralLetExecution program runtime ids locals temps world source
        evaluated sourceValue memory destination (WordNatural.fresh state),
      ∃ traces,
        (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (literalCallClightStatement destination WordNatural.functionExpression
              [WordNatural.argument value] (WordNatural.fresh state))
            continuation locals temps memory) traces
          (.executing caller .skip continuation locals
            (temps.set (WordNatural.fresh state).identifier execution.resultValue)
            execution.finalMemory)) ∧
        (∀ trace ∈ traces, trace = runtime.emptyTrace) := by
  have literalStep : EvalLet (CertiLean.Runtime.model primitives) source decl.type
      (.lit (.nat value)) evaluated sourceValue := by
    simpa only [shape] using valueStep
  have concrete := concreteLiteralEvaluation literalRefinement literalStep
  have destinationType := letObjectDestinationType destination object
  have objectLookup : locals destination.generatedLocal.binding.identifier =
      some (destinationBlock, objectPointer) := by
    simpa only [destinationType] using lookup
  have typed : ToClight.localExpr destination.generatedLocal.binding =
      .variable destination.generatedLocal.binding.identifier objectPointer := by
    rw [ToClight.localExpr, destination.generatedLocal.kind, destinationType]
  by_cases small : value < 2 ^ 63
  · obtain ⟨rfl, rfl⟩ := concrete.deterministic (.natImmediate small)
    obtain ⟨traces, afterCall, stored, run, silent, effect⟩ :=
      boundary.smallWordStoreUniform runtime small caller locals temps memory absent
        relation.callerLocals (WordNatural.fresh state).identifier objectLookup typed
    obtain ⟨later, extension, _, paired⟩ := relation.preserveTarget effect.preserved
    have assigned : Memory.assign program.composites destination.generatedLocal.binding.type
        afterCall destinationBlock Offset.zero .full (.long (taggedWord value)) stored := by
      simpa only [destinationType] using effect.assigned
    refine ⟨{
      surfaceValue := WordNatural.surfaceValue value
      callFunction := WordNatural.functionExpression
      callArguments := [WordNatural.argument value]
      prefixEmission := WordNatural.emitLet target destination notSmall fits shape
      prefixLowering := WordNatural.lowerPrefix destination fits
      temporaryVariables := rfl
      sourceValueIsObject := trivial
      evaluatedRead_eq := fun _ => rfl
      objectType := object
      initialRelation := relation
      block := destinationBlock
      callMemory := afterCall
      finalMemory := stored
      laterAllocation := later
      resultValue := .long (taggedWord value)
      callPreservation := effect.preserved
      destinationLookup := lookup
      assignment := assigned
      allocationExtension := extension
      finalRelation := paired.writeAssignLocal objectLookup decl.fvarId _ effect.assigned
      valueRelated := ⟨.tagged value small, trivial⟩
      finalFrame := (frame.preserve effect.preserved).assignLocal lookup assigned
    }, traces, run, silent⟩
  · have large := Nat.le_of_not_lt small
    obtain ⟨rfl, rfl⟩ := concrete.deterministic (.natMPZ large)
    obtain ⟨block, afterCall, stored, run, effect⟩ :=
      boundary.largeWordStoreUniform runtime allocator large fits caller locals temps memory
        absent relation.callerLocals (WordNatural.fresh state).identifier objectLookup typed
    obtain ⟨later, extension, paired, related⟩ := relation.allocateMPZAtLast value
      effect.preserved effect.bound effect.valid effect.last
    have assigned : Memory.assign program.composites destination.generatedLocal.binding.type
        afterCall destinationBlock Offset.zero .full (.pointer block Offset.zero) stored := by
      simpa only [destinationType] using effect.assigned
    refine ⟨{
      surfaceValue := WordNatural.surfaceValue value
      callFunction := WordNatural.functionExpression
      callArguments := [WordNatural.argument value]
      prefixEmission := WordNatural.emitLet target destination notSmall fits shape
      prefixLowering := WordNatural.lowerPrefix destination fits
      temporaryVariables := rfl
      sourceValueIsObject := trivial
      evaluatedRead_eq := fun _ => rfl
      objectType := object
      initialRelation := relation
      block := destinationBlock
      callMemory := afterCall
      finalMemory := stored
      laterAllocation := later
      resultValue := .pointer block Offset.zero
      callPreservation := effect.preserved
      destinationLookup := lookup
      assignment := assigned
      allocationExtension := extension
      finalRelation := paired.writeAssignLocal objectLookup decl.fvarId _ effect.assigned
      valueRelated := related
      finalFrame := (frame.preserve effect.preserved).assignLocal lookup assigned
    }, _, run, ?_⟩
    exact fun _ member => (List.mem_replicate.mp member).2

/-- Choose one continuation after constructing the uniform execution package. -/
theorem wordNaturalLetExecution
    {program : CheckedProgram} (boundary : WordProgramBoundary program)
    {runtime : Runtime.Interface} (allocator : Includes WordNatRuntimeLayer.Call runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {ids : ProjectionHeaderClight.Identifiers}
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl)
    {value : Nat} (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : decl.value = .lit (.nat value))
    (object : Direct.isObjectType decl.type = true)
    {source evaluated : CertiLean.Runtime.State} {sourceValue : CertiLean.Runtime.Value}
    (valueStep : EvalLet (CertiLean.Runtime.model primitives)
      source decl.type decl.value evaluated sourceValue)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (absent : locals wordName = none)
    {destinationBlock : Block}
    (lookup : locals destination.generatedLocal.binding.identifier =
      some (destinationBlock, destination.generatedLocal.binding.type))
    {world : BlockAllocation}
    (relation : GeneratedFunctionStateRelation ids program.composites locals world source memory)
    (frame : Global.ProgramLocalFrameBaseline program runtime locals memory) :
    ∃ execution : ObjectLiteralLetExecution program runtime ids locals temps world source
        evaluated sourceValue memory destination (WordNatural.fresh state),
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (literalCallClightStatement destination WordNatural.functionExpression
              [WordNatural.argument value] (WordNatural.fresh state))
            continuation locals temps memory) traces
          (.executing caller .skip continuation locals
            (temps.set (WordNatural.fresh state).identifier execution.resultValue)
            execution.finalMemory) ∧
        (∀ trace ∈ traces, trace = runtime.emptyTrace) := by
  obtain ⟨execution, traces, run, silent⟩ := wordNaturalLetExecutionUniform boundary allocator
    target destination notSmall fits shape object valueStep literalRefinement caller locals temps
    memory absent lookup relation frame
  exact ⟨execution, traces, run continuation, silent⟩

/-- A word literal advances an actual framed located entry, retaining the same prefix run. -/
theorem wordNaturalLetOfLocatedEntry
    {root : Option LexicalRoot}
    {program : CheckedProgram} (boundary : WordProgramBoundary program)
    {runtime : Runtime.Interface} (allocator : Includes WordNatRuntimeLayer.Call runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {ids : ProjectionHeaderClight.Identifiers} {direct : Direct.Context}
    {function : Clight.Function} {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {state : ToClight.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {world : BlockAllocation} {memory : Memory.State} {sourceJoins : JoinEnv}
    {source evaluated : CertiLean.Runtime.State} {sourceValue : CertiLean.Runtime.Value}
    {decl : LetDecl .impure} {next : Code .impure} {tail : List Clight.Statement}
    (located : FramedLocatedEntryRelation program runtime ids direct function functionStringTable
      functionContinuation state locals temps world memory sourceJoins source (.let decl next) tail root)
    (target : direct.target = LP64ClightContext.context.target)
    {value : Nat} (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size)
    (shape : decl.value = .lit (.nat value))
    (valueStep : EvalLet (CertiLean.Runtime.model primitives)
      source decl.type decl.value evaluated sourceValue)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (object : Direct.isObjectType decl.type = true)
    (notTail : Direct.isTailCall direct (.let decl next) = false)
    (absent : locals wordName = none)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ (destination : LetLocal direct ctx state decl)
      (execution : ObjectLiteralLetExecution program runtime ids locals temps world source
        evaluated sourceValue memory destination (WordNatural.fresh state)), ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing function
          (literalCallClightStatement destination WordNatural.functionExpression
            [WordNatural.argument value] (WordNatural.fresh state))
          continuation locals temps memory) traces
        (.executing function .skip continuation locals
          (temps.set (WordNatural.fresh state).identifier execution.resultValue)
          execution.finalMemory) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      Nonempty (FramedLocatedEntryRelation program runtime ids direct function functionStringTable
        functionContinuation (WordNatural.fresh state).finalState locals
        (temps.set (WordNatural.fresh state).identifier execution.resultValue)
        execution.laterAllocation execution.finalMemory sourceJoins
        (evaluated.write decl.fvarId sourceValue) next tail root) := by
  obtain ⟨destination⟩ := located.located.entry.leadingLetLocal notTail
  obtain ⟨block, lookup⟩ := located.located.letTargetLookup destination
  obtain ⟨execution, traces, run, silent⟩ := wordNaturalLetExecution boundary allocator target
    destination notSmall fits shape object valueStep literalRefinement function locals temps memory
    continuation absent lookup located.located.entry.invariant.state located.frame
  exact ⟨destination, execution, traces, run, silent,
    ⟨located.afterObjectLiteralLet notTail execution⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime
