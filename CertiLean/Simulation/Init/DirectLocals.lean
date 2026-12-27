/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Init.Run
public import CertiLean.Simulation.Init.Sequence

/-!
# The local statements of a module initializer that are direct initializations

`SemanticBridge.StatementPrefixExecution.finalLowering_eq`: the final lowering state of a statement
prefix is the final state of every lowering chain of its statements, since lowering is a function
of the lowering state.

`InitializationRemainderExecution.directLocalStatements` gives the `localStatements` resource of
`PhaseBodyRemainderExecutionResources` for every module initializer whose local statements are the
direct initializations `name = initializer();` of a list of statics
(`InitializationClight.directInitialize`), in every Clight model: from their runs in every
continuation (`InitializationClight.DirectInitializationsRun`), as one statement prefix before the
terminal return of the initializer.
-/

@[expose] public section

namespace CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318

/-- The final lowering state `final` of a statement prefix of `surfaceStatements` from `initial`
is the final state `other` of every lowering chain of `surfaceStatements` from `initial`. -/
theorem StatementPrefixExecution.finalLowering_eq {model : ClightSemantics.Model}
    {clightContext : ToClight.Context} {initial final other : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model} {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals finalLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory} {surfaceStatements : List Surface.Statement}
    {clightSuffix targets : List Clight.Statement}
    (run :
      StatementPrefixExecution model clightContext initial final functionEntry function
        continuation initialLocals initialTemps initialMemory finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (chain : GeneratedMain.StatementChain clightContext initial surfaceStatements targets other) :
    final = other := by
  have same := run.lowering.symm.trans chain.lowering
  simp only [Except.ok.injEq, Prod.mk.injEq] at same
  exact same.2

end CertiLean.EmitC.SemanticBridge

namespace CertiLean.EmitC.InitializationRemainderExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC
open InitializationSimulation
open InitializationTerminalExecution

/--
The `localStatements` resource of `PhaseBodyRemainderExecutionResources`, in every Clight model and
every continuation, for a module initializer whose local statements are the direct initializations
`name = initializer();` of `statics` (each a global name, its Surface-C type and its initializer):
when these run in the frame of the initializer with the locals `locals` in every continuation
(`InitializationClight.DirectInitializationsRun`), from the lowering state after the imported
calls, the temporaries `temps` and the memory `memory` to `finalTemps` and `finalMemory`, they are
the statement prefix of the local statements before the terminal return, ending at the lowering
state after the local statements.
-/
noncomputable def directLocalStatements
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (okZero : OkZeroFinalReturnLoweringData data shape)
    {model : ClightSemantics.Model} {functionEntry : ClightSemantics.FunctionEntry model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps finalTemps : ClightSemantics.TempEnvironment model}
    {memory finalMemory : model.Memory}
    {statics : List (String × Surface.CType × String)} {final : ToClight.State}
    (direct :
      shape.localStatements =
        statics.map fun static =>
          InitializationClight.directInitialize static.1 static.2.1 static.2.2)
    (runs : ∀ continuation : ClightSemantics.Continuation model,
      InitializationClight.DirectInitializationsRun context functionEntry
        occurrence.loweredFunction.function continuation locals statics
        (data.phaseBodyRemainder shape).afterImports temps memory final finalTemps finalMemory)
    (continuation : ClightSemantics.Continuation model) :
    SemanticBridge.StatementPrefixExecution model context
      (data.phaseBodyRemainder shape).afterImports
      (data.phaseBodyRemainder shape).afterLocals
      functionEntry occurrence.loweredFunction.function continuation
      locals temps memory locals finalTemps finalMemory
      (InitializationClight.statementsToSurface shape.localStatements)
      [(data.phaseBodyRemainder shape).returnStatement] := by
  have run := Classical.choice ((runs continuation).statementPrefix
    (suffix := [(data.phaseBodyRemainder shape).returnStatement])
    (by
      rw [Clight.Statement.sourceSeq_singleton]
      exact OkZeroFinalReturnLoweringData.statement_ne_skip okZero))
  have chain := (data.phaseBodyRemainder shape).localChain
  rw [direct] at chain ⊢
  rw [← run.finalLowering_eq chain]
  exact run

end CertiLean.EmitC.InitializationRemainderExecution
