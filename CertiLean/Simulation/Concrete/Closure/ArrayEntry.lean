/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.ArrayLocals
public import CertiLean.Simulation.Declaration
public import CertiLean.CompCert.V318.Concrete.Memory.Locals

/-! # Entering a boxed declaration with its actual argument array

The lowered function has one parameter, the pointer to the temporary
block. Function entry allocates and fills the locals in fresh blocks.
Every subscript still reads its original word after these allocations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray

open Lean Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- The LP64 parameter type `lean_object **`. -/
def argumentType : Clight.CType :=
  .pointer (ToClight.pointerType LP64ClightContext.context.leanObjectType) Clight.noAttr

variable {program : CheckedProgram} {runtime : Runtime.Interface}
    {direct base : Direct.Context} {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {decl : Decl .impure} {info : Direct.FunctionInfo} {id : Clight.Ident}
    {memory prepared : Memory.State} {values : Nat → Value}

/-- Successful emission and lowering recover the statement boundary
between the generated loads and the first instruction of the body.
The loads introduce no labels. -/
theorem placementOfLowering {definition : Surface.FunctionDefinition}
    {table : ToClight.StringTable}
    (emission : BoxedEntryEmission direct base decl LP64ClightContext.context
      definition info code id argumentType)
    (loweredEq : ToClight.lowerFunction LP64ClightContext.context definition table = .ok lowered)
    (k : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ placement : EmittedFunctionStartPlacement direct code LP64ClightContext.context lowered k,
      placement.definition = definition := by
  have context := emission.context_eq
  subst direct
  obtain ⟨outer, statement, _, unpack, emit, bodyEq⟩ :=
    emitFunctionDefinition_boxed_body emission.requireFunction_eq emission.active emission.value_eq
      emission.boxed emission.emit_eq
  have lowering := loweredEq
  lowering_cases lowering [ToClight.lowerFunction]
    with ⟨parameters, parameterState⟩ ⟨body, finalState⟩ result
  rw [bodyEq] at hbody
  obtain ⟨prologue, state, rest, lowerPrefix, lowerRest, _⟩ :=
    ToClight.lowerStatements_append_success hbody
  obtain ⟨label, lowerLabel, _⟩ := ToClight.lowerStatements_singleton_success lowerRest
  have labelId : LP64ClightContext.context.identifier "_start" =
      some (LP64ClightContext.sourceIdentifier "_start") := rfl
  obtain ⟨statements, lowerBody, _⟩ := lower_label_success labelId lowerLabel
  have loads := boxedArgumentDeclarations_lowering unpack lowerPrefix
  exact ⟨{
    definition := definition
    stringTable := table
    parameters := parameters
    parameterState := parameterState
    bodyInitialLoweringState := state
    bodyFinalLoweringState := finalState
    surfaceOuterBefore := outer
    body := statement
    entryName := "_start"
    entryLabel := LP64ClightContext.sourceIdentifier "_start"
    clightOuterBefore := prologue
    bodyStatements := statements
    bodyEmission := emit
    definitionBody := bodyEq
    parametersLowering := hparameters
    entryIdentifier := labelId
    outerBeforeLowering := lowerPrefix
    bodyLowering := lowerBody
    functionLowering := loweredEq
    outerLabelsAbsent :=
      LabelReadiness.Clight.StatementList.LabelAbsent.findLabel (loads.labelsAbsent _) }, rfl⟩

/-- The single lowered parameter and its binding to the fresh array are
those of the emission. The argument words survive function entry. -/
theorem enter
    (placement : EmittedFunctionStartPlacement direct code LP64ClightContext.context
      lowered continuation)
    (target : direct.target = LP64ClightContext.context.target)
    (emission : BoxedEntryEmission direct base decl LP64ClightContext.context
      placement.definition info code id argumentType)
    (nodup : ((lowered.function.parameters ++ lowered.function.variables).map Prod.fst).Nodup)
    (ready : Prefix memory values decl.params.size decl.params.size prepared) :
    ∃ locals temps entry,
      BoxedDeclarationEntry
        (clightModel program runtime) (allocator program runtime)
        (ClightSemantics.functionEntry1 (clightModel program runtime) (allocator program runtime))
        direct base decl LP64ClightContext.context placement.definition info code id argumentType
        lowered.function [.pointer memory.nextBlock Offset.zero] memory.nextBlock Offset.zero
        prepared locals temps entry ∧
      Prefix memory values decl.params.size decl.params.size entry := by
  have params := DeclarationSimulation.EmittedFunctionStartPlacement.boxedFunctionParameters
    placement emission.requireFunction_eq emission.active emission.value_eq emission.boxed
    emission.emit_eq emission.identifier_eq emission.ofType_eq
  obtain ⟨locals, temps, entry, step⟩ := Laws.functionEntry_nonempty program runtime
    lowered.function [.pointer memory.nextBlock Offset.zero] prepared nodup
    (by
      rw [params]
      intro parameter member
      obtain rfl := List.mem_singleton.mp member
      exact .pointer _ _)
    (by rw [params]; rfl)
  refine ⟨locals, temps, entry, ?_, ready.extend
    (Memory.functionEntry_preservesExistingBlocks program runtime step)⟩
  exact {
    compatibility := NatLiteralTargetSupport.lp64.toCompatibility target
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    compCertLaws := Laws.boxedEntry program runtime LP64ClightContext.context rfl
    emission := emission
    entered := ⟨rfl, step, rfl⟩
    arrayBlockValid := ready.valid }

/-- A represented object casts to itself at the type of the local. -/
private theorem casted {v : Value}
    (canonical : Scalar.CanonicalFor
      (ToClight.pointerType LP64ClightContext.context.leanObjectType) v) :
    ClightSemantics.CastedValue (clightModel program runtime)
      (ToClight.pointerType LP64ClightContext.context.leanObjectType) v :=
  fun memory =>
    Scalar.cast_canonical (memory := memory) (Memory.scalarContext program.composites) canonical

/-- Execute the generated prologue for any represented arguments.
The emission and placement determine the declaration, its lowering,
the parameter type and the sequence of scalar loads. The resulting
Clight state is at the actual body, after the entry label. -/
theorem startRepresented
    (placement : EmittedFunctionStartPlacement direct code LP64ClightContext.context
      lowered continuation)
    (target : direct.target = LP64ClightContext.context.target)
    (emission : BoxedEntryEmission direct base decl LP64ClightContext.context
      placement.definition info code id argumentType)
    (nodup : ((lowered.function.parameters ++ lowered.function.variables).map Prod.fst).Nodup)
    (unique : (decl.params.toList.zipIdx.map parameterId).Nodup)
    (fits : 8 * decl.params.size ≤ 2 ^ 64) (before : Memory.State)
    {source : Nat → SourceValue} {blocks : SourceAddress → Block}
    (relation : ∀ i < decl.params.size, ValueRelation blocks (source i) (values i))
    (objects : ∀ i < decl.params.size, CertiLean.Runtime.Value.IsObject (source i)) :
    let model := clightModel program runtime
    let entry := ClightSemantics.functionEntry1 model (allocator program runtime)
    ∃ prepared locals temps initial traces body,
      prepare before values decl.params.size = some prepared ∧
      BoxedDeclarationEntry model (allocator program runtime) entry
        direct base decl LP64ClightContext.context placement.definition info code id argumentType
        lowered.function [.pointer before.nextBlock Offset.zero] before.nextBlock Offset.zero
        prepared locals temps initial ∧
      Prefix before values decl.params.size decl.params.size prepared ∧
      Loaded prepared values locals decl.params.toList.zipIdx initial body ∧
      ClightSemantics.Steps model entry
        (.executing lowered.function lowered.function.body continuation locals temps initial)
        traces (.executing lowered.function (Clight.Statement.sourceSeq placement.bodyStatements)
          continuation locals temps body) := by
  obtain ⟨prepared, stored, ready⟩ :=
    exists_represented before decl.params.size relation objects
  obtain ⟨locals, temps, initial, entered, filled⟩ := enter placement target emission nodup ready
  let model := clightModel program runtime
  let entry := ClightSemantics.functionEntry1 model (allocator program runtime)
  -- Only the declaration's indices are read. Outside them choose a
  -- canonical word without imposing any condition on the caller's data.
  let arguments : Nat → ArgumentWords.objects.Element model LP64ClightContext.context := fun i =>
    if h : i < decl.params.size then
      ⟨values i, casted ((relation i h).canonicalFor_objectPointer (objects i h) _ _)⟩
    else ⟨.long 1, casted (v := .long 1) trivial⟩
  have initialized : ArgumentWords.objects.Initialized model LP64ClightContext.context
      decl.params.size before.nextBlock Offset.zero arguments initial := by
    intro i below
    simp only [arguments, dite_eq_left below]
    exact filled.dereference program runtime fits i below
  obtain ⟨body, resources⟩ :=
    DeclarationSimulation.EmittedFunctionStartPlacement.existsWordResources
      (functionEntry := entry) .objects placement entered.sourceIdentifiersInjective
      entered.compCertLaws emission entered.entered.entry entered.entered.arguments_eq
      entered.arrayBlockValid initialized
  have assigned := loaded resources ready fits
    (fun i below => (relation i below).canonicalFor_objectPointer (objects i below) _ _)
    (Memory.functionEntry_localBlocksInjective program runtime entered.entered.entry)
    (fun {_ _ _} lookup existing => Laws.functionEntryPreexistingBlockDistinctFromLocals
      program runtime entered.entered.entry existing lookup rfl)
    (Memory.functionEntry_preservesExistingBlocks program runtime entered.entered.entry)
    (fun _ member => by simpa using List.snd_lt_of_mem_zipIdx member) unique
  obtain ⟨execution, statements⟩ := resources.execution entered.compatibility
    entered.compCertLaws.pointerAddition.toGeneratedPointerAdditionLaws
  have loweredBody := lowerFunction_generatedStart_body placement.definitionBody
    placement.parametersLowering placement.entryIdentifier placement.outerBeforeLowering
    placement.bodyLowering placement.functionLowering
  have outer :
      ClightSemantics.Steps model entry
        (.executing lowered.function lowered.function.body continuation locals temps initial)
        execution.statementPrefix.traces
        (.executing lowered.function
          (.label placement.entryLabel (Clight.Statement.sourceSeq placement.bodyStatements))
          continuation locals temps body) := by
    simpa only [loweredBody, statements, Clight.Statement.sourceSeq_singleton] using
      execution.statementPrefix.execution
  exact ⟨prepared, locals, temps, initial, _, body, stored, entered, ready, assigned,
    outer.trans (ClightSemantics.Steps.single .label)⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray
