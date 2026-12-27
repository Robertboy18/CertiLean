/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Envelope
public import CertiLean.EmitC.Upstream.Actions
public import CertiLean.Program.Pipeline
public import Lean.Elab.Command

import all CertiLean.EmitC.Upstream.Actions
import all CertiLean.EmitC.Upstream.Pinned
import all Lean.Compiler.LCNF.EmitC

/-!
# Pinned access to Lean's emitter

Lean 4.37 exports `emitCForDecls` but keeps the stages private. Unfolding the package of
pinned stages here checks the reconstructed actions and their composition by reflexivity.
The recorded run and verified stage trace use the same composition.
-/

public section

namespace CertiLean.EmitC.UpstreamBridge

/-- `reconstructedFileHeader` is definitionally equal to the pinned `emitFileHeader`. -/
theorem reconstructedFileHeader_eq_upstream :
    reconstructedFileHeader = emitFileHeader := by
  rfl

/-- `reconstructedFileFooter` is definitionally equal to the pinned `emitFileFooter`. -/
theorem reconstructedFileFooter_eq_upstream :
    reconstructedFileFooter = emitFileFooter := by
  rfl

/-- `reconstructedWithErrRet` is definitionally equal to the pinned `withErrRet`. -/
theorem reconstructedWithErrRet_eq_upstream :
    reconstructedWithErrRet = withErrRet := by
  rfl

/-- `reconstructedEmitMarkPersistent` is definitionally equal to the pinned `emitMarkPersistent`. -/
theorem reconstructedEmitMarkPersistent_eq_upstream :
    reconstructedEmitMarkPersistent = emitMarkPersistent := by
  rfl

/-- `reconstructedEmitDeclInit` is definitionally equal to the pinned `emitDeclInit`. -/
theorem reconstructedEmitDeclInit_eq_upstream :
    reconstructedEmitDeclInit = emitDeclInit := by
  rfl

/-- `reconstructedEmitInitFn` is definitionally equal to the pinned `emitInitFn`. -/
theorem reconstructedEmitInitFn_eq_upstream :
    reconstructedEmitInitFn = emitInitFn := by
  rfl

/-- `reconstructedEmitLegacyInitFn` is definitionally equal to the pinned `emitLegacyInitFn`. -/
theorem reconstructedEmitLegacyInitFn_eq_upstream :
    reconstructedEmitLegacyInitFn = emitLegacyInitFn := by
  rfl

/-- `reconstructedEmitMainFnIfNeeded` is definitionally equal to the pinned `emitMainFnIfNeeded`. -/
theorem reconstructedEmitMainFnIfNeeded_eq_upstream :
    reconstructedEmitMainFnIfNeeded = emitMainFnIfNeeded := by
  rfl

/-- `reconstructedMain` is definitionally equal to the pinned private emitter `main`. -/
theorem reconstructedMain_eq_upstream :
    reconstructedMain = main := by
  rfl

end CertiLean.EmitC.UpstreamBridge

namespace CertiLean.EmitC.OutputComposition

open Lean Lean.Compiler.LCNF UpstreamBridge

/--
The public emitter is exactly the bridged private-stage composition, not a
separately implemented approximation.
-/
theorem emitCForDeclsViaBridge_eq :
    emitCForDeclsViaBridge = emitCForDecls := by
  funext moduleName declarationNames
  simp only [emitCForDeclsViaBridge, emitCForDecls,
    reconstructedMain_eq_upstream]
  rfl

end CertiLean.EmitC.OutputComposition

namespace CertiLean.EmitC.Public

open Lean
open Lean.Compiler.LCNF

/-- The execution recorded by an `EmitCForDeclsRun` is also an execution of the bridged composition
`OutputComposition.emitCForDeclsViaBridge`, from the same initial states and with the same output and final states. -/
theorem EmitCForDeclsRun.bridge_run_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    (run :
      EmitCForDeclsRun moduleName declarationNames output) :
    (OutputComposition.emitCForDeclsViaBridge
          moduleName declarationNames
        |>.run run.coreContext run.coreState) run.ioState =
      EST.Out.ok
        (output, run.finalCoreState)
        run.finalIOState := by
  simpa only
      [OutputComposition.emitCForDeclsViaBridge_eq] using
    run.run_eq

end CertiLean.EmitC.Public

namespace CertiLean.EmitC.StageTrace

open Lean

/--
The trace interface implies the same exact public-run, initialization,
Clight-lowering, and complete generated-C equation as the search-based
certificate path.
-/
theorem VerifiedStageTrace.sound
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (trace :
      VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext) :
    (OutputComposition.emitCForDeclsViaBridge
          moduleName declarationNames
        |>.run trace.run.coreContext trace.run.coreState)
        trace.run.emitIOState =
      EST.Out.ok
        (output, trace.run.emitFinalCoreState)
        trace.run.emitFinalIOState ∧
    Initialization.initializationAndMainText
        moduleName resolved.environment
        resolved.localDeclarations =
      .ok trace.trace.initializationAndMain ∧
    ToClight.lowerTranslationUnit
        clightContext trace.unit =
      .ok trace.lowered ∧
    output =
      Envelope.fileHeaderText
          moduleName resolved.environment.imports ++
        trace.unit.render ++
        trace.trace.initializationAndMain ++
        Envelope.fileFooterText :=
  ⟨(Pipeline.Public.ResolvedEmitCForDeclsRun.toEmitterBridge trace.run).bridge_run_eq,
    trace.toGeneratedCTranslationUnitCertificate.sound⟩

end CertiLean.EmitC.StageTrace
