/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Body

/-!
# Calls of functions with ordinary parameters

A function whose parameters are passed as C parameters, not through the
`lean_object** _args` array of a boxed entry, has no generated statement
before its `_start` label: CompCert's `function_entry1` binds the parameters
itself. An exact body certificate at the entry locals and memory therefore
extends to the complete internal call (`BodyCertificate.internalExecution`), and a certificate at
every function entry of a call that has one gives its steps to a related state
(`BodyCertificate.exists_steps`).
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.DeclarationSimulation

/--
Execute an emitted function whose definition has no statement before
`_start`, from its Clight internal-call state, to the target state of an exact
body certificate taken at the locals and memory produced by function entry.
-/
theorem BodyCertificate.internalExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    (certificate :
      BodyCertificate resultRelation directContext clightContext
        functionEntry lowered continuation entryLocals entryTemps entryMemory
        sourceJoins sourceState code sourceResult emitted)
    (outerEmpty : emitted.surfaceOuterBefore = [])
    {arguments : List model.Value}
    {initialMemory : model.Memory}
    (entry :
      functionEntry lowered.function arguments initialMemory entryLocals
        entryTemps entryMemory) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry
        (.calling (.internal lowered.function) arguments continuation
          initialMemory)
        traces certificate.recursive.simulation.targetState := by
  let placement :=
    GeneratedFunctionStartPlacement.ofEmittedFunctionStart
      certificate.generated emitted certificate.bodyInitialLoweringState_eq
  have placementOuter : placement.surfaceOuterBefore = [] := outerEmpty
  have outerLowering := placement.outerBeforeLowering
  rw [placementOuter, ToClight.lowerStatements] at outerLowering
  have outerResult :=
    Except.ok.inj
      (show Except.ok ([], placement.parameterState) = _ from outerLowering)
  have clightOuter_eq : placement.clightOuterBefore = [] :=
    (congrArg Prod.fst outerResult).symm
  have state_eq :
      certificate.generated.bodyInitialLoweringState =
        placement.parameterState :=
    (congrArg Prod.snd outerResult).symm
  let execution :
      GeneratedFunctionStartPrefixExecution placement continuation
        entryLocals entryTemps entryMemory := {
    outer := {
      clightStatements := []
      traces := []
      lowering := by
        rw [placementOuter, state_eq, ToClight.lowerStatements]
        rfl
      execution := by
        simpa using
          (ClightSemantics.Steps.refl
            (functionEntry := functionEntry)
            (.executing lowered.function
              (Clight.Statement.sourceSeq
                [.label placement.entryLabel
                  (Clight.Statement.sourceSeq
                    certificate.generated.labelBodyStatements)])
              continuation entryLocals entryTemps entryMemory)) }
    bodyContinuation_eq := rfl }
  exact execution.internalFunctionExecution entry

/--
The call of an emitted function whose definition has no statement before `_start` takes Clight
steps to a state related to the source result, when the call has a function entry and every
function entry has a body certificate, at a result relation that may depend on the entry locals
and on a root `root` the certificate chooses.
-/
theorem BodyCertificate.exists_steps
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {Root : Sort _}
    {relation :
      ClightSemantics.LocalEnvironment model → Root → ExecResult rt →
        ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {arguments : List model.Value}
    {initialMemory : model.Memory}
    (entry :
      ∃ entryLocals entryTemps entryMemory,
        functionEntry lowered.function arguments initialMemory entryLocals entryTemps entryMemory)
    (certificate :
      ∀ {entryLocals entryTemps entryMemory},
        functionEntry lowered.function arguments initialMemory entryLocals entryTemps
            entryMemory →
          ∃ root,
            Nonempty
              (BodyCertificate (relation entryLocals root) directContext clightContext
                functionEntry lowered continuation entryLocals entryTemps entryMemory
                sourceJoins sourceState code sourceResult emitted))
    (outerEmpty : emitted.surfaceOuterBefore = []) :
    ∃ entryLocals root traces targetState,
      ClightSemantics.Steps model functionEntry
          (.calling (.internal lowered.function) arguments continuation initialMemory)
          traces targetState ∧
        relation entryLocals root sourceResult targetState := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ := entry
  obtain ⟨root, ⟨certificate⟩⟩ := certificate entry
  obtain ⟨traces, steps⟩ := certificate.internalExecution outerEmpty entry
  exact ⟨entryLocals, root, traces, _, steps, certificate.resultRelated⟩

end CertiLean.EmitC.Simulation
