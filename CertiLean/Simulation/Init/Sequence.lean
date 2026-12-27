/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Init.DirectInitialize

/-!
# Statement prefixes in sequence

The local statements of a module initializer are the statements of its declarations, one list
after another (`InitializationClight.localStatements`). `StatementPrefixExecution.append` runs two
statement prefixes in sequence, in every Clight model: the first before the Clight statements of
the second and the suffix, then the second before the suffix. The lowering of the concatenated
Surface-C statements is the concatenation of the two lowerings, and the traces are those of the
first prefix, then those of the second.

`InitializationClight.DirectInitializationsRun` records the runs of the direct initializations
`name = initializer();` of a list of statics, each from the hypotheses of
`InitializationClight.directInitializePrefix` at the state the earlier ones leave;
`DirectInitializationsRun.statementPrefix` makes them one statement prefix before every Clight
suffix that is not `skip`.
-/

@[expose] public section

namespace CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318

/-- The statement prefix `first ++ second` before the Clight suffix `clightSuffix`, from the
prefix `first` before the Clight statements of `rest` and `clightSuffix`, and the prefix `rest` of
`second` before `clightSuffix`, from the lowering state, environments and memory where `first`
ends. -/
def StatementPrefixExecution.append {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model} {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals middleLocals finalLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps middleTemps finalTemps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {first second : List Surface.Statement} {clightSuffix : List Clight.Statement}
    (rest :
      StatementPrefixExecution model clightContext middleLoweringState finalLoweringState
        functionEntry function continuation middleLocals middleTemps middleMemory finalLocals
        finalTemps finalMemory second clightSuffix)
    (firstPrefix :
      StatementPrefixExecution model clightContext initialLoweringState middleLoweringState
        functionEntry function continuation initialLocals initialTemps initialMemory middleLocals
        middleTemps middleMemory first (rest.clightStatements ++ clightSuffix)) :
    StatementPrefixExecution model clightContext initialLoweringState finalLoweringState
      functionEntry function continuation initialLocals initialTemps initialMemory finalLocals
      finalTemps finalMemory (first ++ second) clightSuffix where
  clightStatements := firstPrefix.clightStatements ++ rest.clightStatements
  traces := firstPrefix.traces ++ rest.traces
  lowering :=
    ToClight.lowerStatements_append clightContext first second _ _ _ _ _ firstPrefix.lowering
      rest.lowering
  execution := by
    rw [List.append_assoc]
    exact firstPrefix.execution.trans rest.execution

end CertiLean.EmitC.SemanticBridge

namespace CertiLean.EmitC.InitializationClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics

/--
The direct initializations `name = initializer();` of `statics` (each a global name, its Surface-C
type and its initializer), in order, ran in the frame of `caller` with the locals `locals`, from
the lowering state `state`, the temporaries `temps` and the memory `memory` to `final`,
`finalTemps` and `finalMemory`: each from the hypotheses of `directInitializePrefix` (the names and
the type resolved, the next fresh temporary, the resolved call of the initializer and its run, the
l-value of the global, the cast and the assignment of the result) at the state that the earlier
ones leave.
-/
inductive DirectInitializationsRun {model : Model} (clightContext : ToClight.Context)
    (functionEntry : FunctionEntry model) (caller : Clight.Function)
    (continuation : Continuation model) (locals : LocalEnvironment model) :
    List (String × SType × String) → ToClight.State → TempEnvironment model → model.Memory →
      ToClight.State → TempEnvironment model → model.Memory → Prop
  /-- No direct initialization. -/
  | nil (state : ToClight.State) (temps : TempEnvironment model) (memory : model.Memory) :
      DirectInitializationsRun clightContext functionEntry caller continuation locals [] state
        temps memory state temps memory
  /-- The direct initialization of `name` by `initializer`, then those of `statics`. -/
  | cons {statics : List (String × SType × String)} {state final : ToClight.State}
      {temps finalTemps : TempEnvironment model}
      {memory called stored finalMemory : model.Memory} {name initializer : String}
      {type : SType} {identifier initIdentifier temporary : Clight.Ident}
      {clightType : Clight.CType} {block : model.Block} {offset : model.Offset}
      {bitfield : model.Bitfield} {word converted : model.Value} {initTraces : List model.Trace}
      (nonvoid : type ≠ .void)
      (nameIdentifier : clightContext.identifier name = some identifier)
      (initializerIdentifier : clightContext.identifier initializer = some initIdentifier)
      (typeTranslation : ToClight.ofType clightContext type = .ok clightType)
      (fresh : clightContext.freshIdentifier state.nextFresh = some temporary)
      (target : GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps memory
        initIdentifier [] clightType Clight.defaultCallingConvention)
      (run : ∀ next : Continuation model,
        Steps model functionEntry
          (.calling target.calledFunction []
            (.call (some temporary) caller locals temps next) memory)
          initTraces
          (.executing caller .skip next locals (temps.set temporary word) called))
      (lvalue : EvalLValue model locals (temps.set temporary word) called
        (.variable identifier clightType) block offset bitfield)
      (cast : model.cast word clightType clightType called = some converted)
      (assign : model.assign clightType called block offset bitfield converted stored)
      (rest :
        DirectInitializationsRun clightContext functionEntry caller continuation locals statics
          (afterDirectInitialize state temporary clightType) (temps.set temporary word) stored
          final finalTemps finalMemory) :
      DirectInitializationsRun clightContext functionEntry caller continuation locals
        ((name, type, initializer) :: statics) state temps memory final finalTemps finalMemory

/-- The direct initializations of `statics`, run (`DirectInitializationsRun`), are the statement
prefix of their statements `name = initializer();` before every Clight suffix `suffix` that is not
`skip`, in every Clight model: each by `directInitializePrefix`, in sequence by
`SemanticBridge.StatementPrefixExecution.append`. -/
theorem DirectInitializationsRun.statementPrefix {model : Model}
    {clightContext : ToClight.Context} {functionEntry : FunctionEntry model}
    {caller : Clight.Function} {continuation : Continuation model}
    {locals : LocalEnvironment model} {statics : List (String × SType × String)}
    {state final : ToClight.State} {temps finalTemps : TempEnvironment model}
    {memory finalMemory : model.Memory}
    (runs :
      DirectInitializationsRun clightContext functionEntry caller continuation locals statics
        state temps memory final finalTemps finalMemory)
    {suffix : List Clight.Statement} (suffixNotSkip : Clight.Statement.sourceSeq suffix ≠ .skip) :
    Nonempty (SemanticBridge.StatementPrefixExecution model clightContext state final
      functionEntry caller continuation locals temps memory locals finalTemps finalMemory
      (statementsToSurface
        (statics.map fun static => directInitialize static.1 static.2.1 static.2.2))
      suffix) := by
  induction runs with
  | nil state temps memory =>
      exact ⟨.nil clightContext state functionEntry caller continuation locals temps memory suffix⟩
  | cons nonvoid nameIdentifier initializerIdentifier typeTranslation fresh target run lvalue cast
      assign _ restPrefix =>
      obtain ⟨rest⟩ := restPrefix
      exact ⟨rest.append (directInitializePrefix (continuation := continuation) nonvoid
        nameIdentifier initializerIdentifier typeTranslation fresh target run lvalue cast assign
        (Clight.Statement.sourceSeq_append_ne_skip_of_right _ _ suffixNotSkip))⟩

end CertiLean.EmitC.InitializationClight
