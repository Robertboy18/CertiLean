/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Elab.Command
import CertiLean.ToClight.Main
import CertiLeanExamples.ExitSeven.Source
import CertiLean.ToClight.Init
import CertiLean.Program.Pipeline
import CertiLean.Program.Unit
import CertiLean.Runtime.Lowering.LP64

/-!
# Differential test of the transparent emitter

The real pinned `EmitC` runs on fixed impure declarations, and the test compares
its output with the transparent emitter of the library: first stage by stage
through the instrumented snapshot emitter, then for complete translation units
under both generated-C file layouts. The `run_cmd` at the end runs the
comparison whenever `lake build CertiLeanTest` elaborates this module.
-/

/-!
## Instrumented execution of the pinned C emitter

This module runs the real pinned top-level emitter actions and records the
complete mutable emitter state after each stage. The snapshots include the
output buffer and all three name-mangling caches.

The checked buffer certificate validates the cumulative append equations and
therefore proves that the final instrumented buffer is exactly the four-stage
trace rendering. It does not assume equations for Lean's opaque `ST.Ref`
primitives and does not identify the instrumented run with every public
`emitCForDecls` run.
-/

namespace CertiLean.EmitC.Instrumented

open Lean
open Lean.Compiler.LCNF
open UpstreamBridge

/--
Emitter states observed immediately after the four top-level stages.
-/
structure StateSnapshots where
  afterHeader : UpstreamBridge.State
  afterFunctionSection : UpstreamBridge.State
  afterInitializationAndMain : UpstreamBridge.State
  afterFooter : UpstreamBridge.State

def stateBuffer (state : UpstreamBridge.State) : String :=
  UpstreamBridge.State.buf state

/--
Remove the number of characters in a preceding cumulative buffer. The checked
certificate below separately validates that the preceding buffer is an exact
prefix.
-/
def suffixAfter (before after : String) : String :=
  String.ofList <| after.toList.drop before.toList.length

def StateSnapshots.trace
    (snapshots : StateSnapshots) : StageTrace.Trace := {
  header := stateBuffer snapshots.afterHeader
  functionSection :=
    suffixAfter
      (stateBuffer snapshots.afterHeader)
      (stateBuffer snapshots.afterFunctionSection)
  initializationAndMain :=
    suffixAfter
      (stateBuffer snapshots.afterFunctionSection)
      (stateBuffer snapshots.afterInitializationAndMain)
  footer :=
    suffixAfter
      (stateBuffer snapshots.afterInitializationAndMain)
      (stateBuffer snapshots.afterFooter)
}

def StateSnapshots.output
    (snapshots : StateSnapshots) : String :=
  stateBuffer snapshots.afterFooter

/--
Kernel-checked cumulative-buffer equations for an instrumented execution.
-/
structure CheckedStageBuffers
    (snapshots : StateSnapshots) where
  trace : StageTrace.Trace
  trace_eq :
    trace = snapshots.trace
  function_section_eq :
    stateBuffer snapshots.afterFunctionSection =
      stateBuffer snapshots.afterHeader ++
        trace.functionSection
  initialization_and_main_eq :
    stateBuffer snapshots.afterInitializationAndMain =
      stateBuffer snapshots.afterFunctionSection ++
        trace.initializationAndMain
  footer_eq :
    stateBuffer snapshots.afterFooter =
      stateBuffer snapshots.afterInitializationAndMain ++
        trace.footer

theorem CheckedStageBuffers.output_eq
    {snapshots : StateSnapshots}
    (checked : CheckedStageBuffers snapshots) :
    snapshots.output = checked.trace.render := by
  calc
    snapshots.output =
        stateBuffer snapshots.afterInitializationAndMain ++
          checked.trace.footer :=
      checked.footer_eq
    _ =
        (stateBuffer snapshots.afterFunctionSection ++
            checked.trace.initializationAndMain) ++
          checked.trace.footer :=
      congrArg
        (fun accumulated => accumulated ++ checked.trace.footer)
        checked.initialization_and_main_eq
    _ =
        ((stateBuffer snapshots.afterHeader ++
              checked.trace.functionSection) ++
            checked.trace.initializationAndMain) ++
          checked.trace.footer :=
      congrArg
        (fun accumulated =>
          (accumulated ++ checked.trace.initializationAndMain) ++
            checked.trace.footer)
        checked.function_section_eq
    _ = checked.trace.render := by
      rw [checked.trace_eq]
      simp only [StageTrace.Trace.render, StateSnapshots.trace,
        String.append_assoc]

/--
Validate every cumulative stage boundary without searching the final output.
-/
def StateSnapshots.certify
    (snapshots : StateSnapshots) :
    Option (CheckedStageBuffers snapshots) :=
  if functionSectionEq :
      stateBuffer snapshots.afterFunctionSection =
        stateBuffer snapshots.afterHeader ++
          snapshots.trace.functionSection then
    if initializationAndMainEq :
        stateBuffer snapshots.afterInitializationAndMain =
          stateBuffer snapshots.afterFunctionSection ++
            snapshots.trace.initializationAndMain then
      if footerEq :
          stateBuffer snapshots.afterFooter =
            stateBuffer snapshots.afterInitializationAndMain ++
              snapshots.trace.footer then
        some {
          trace := snapshots.trace
          trace_eq := rfl
          function_section_eq := functionSectionEq
          initialization_and_main_eq := initializationAndMainEq
          footer_eq := footerEq
        }
      else
        none
    else
      none
  else
    none

/--
The initialization and optional process-entry-point stage used by the pinned
top-level emitter.
-/
def emitInitializationAndMain : PublicEmitM Unit := do
  if (← getEnv).header.isModule then
    emitInitFn (phases := .runtime)
    emitInitFn (phases := .comptime)
    emitLegacyInitFn
  else
    emitInitFn (phases := .all)
  emitMainFnIfNeeded

/--
Run the real pinned top-level stage actions and snapshot the complete mutable
state after each stage.
-/
def main : PublicEmitM StateSnapshots := do
  emitFileHeader
  let afterHeader ← get
  emitFnDecls
  emitFns
  let afterFunctionSection ← get
  emitInitializationAndMain
  let afterInitializationAndMain ← get
  emitFileFooter
  let afterFooter ← get
  return {
    afterHeader
    afterFunctionSection
    afterInitializationAndMain
    afterFooter
  }

/--
The exact public declaration collection, source-order sort, impure compiler
phase, emitter context, and initial state used by `emitCForDecls`, with stage
snapshots retained in the result.
-/
def emitCForDeclsWithSnapshots
    (moduleName : Name)
    (declarationNames : Array Name) :
    CoreM (StateSnapshots × UpstreamBridge.State) := do
  let (localDeclarations, otherModuleDeclarations) ←
    collectUsedDecls declarationNames
  let environment ← getEnv
  let indexMap :=
    getImpureDeclIndices environment declarationNames
  let localDeclarations :=
    localDeclarations.qsort fun left right =>
      indexMap[left.name]! < indexMap[right.name]!
  main
    |>.run
        (Context.create
          localDeclarations otherModuleDeclarations moduleName)
    |>.run State.empty
    |>.run (phase := .impure)

/--
Checked agreement between the final state returned by `StateRefT.run` and the
last in-action snapshot, together with the cumulative stage equations.
-/
structure CheckedExecution
    (snapshots : StateSnapshots)
    (finalState : UpstreamBridge.State) where
  stages : CheckedStageBuffers snapshots
  final_buffer_eq :
    stateBuffer finalState = snapshots.output

theorem CheckedExecution.output_eq
    {snapshots : StateSnapshots}
    {finalState : UpstreamBridge.State}
    (checked : CheckedExecution snapshots finalState) :
    stateBuffer finalState = checked.stages.trace.render :=
  checked.final_buffer_eq.trans checked.stages.output_eq

/--
Build a proof-producing certificate from the values returned by an
instrumented mutable execution.
-/
def certifyExecution
    (snapshots : StateSnapshots)
    (finalState : UpstreamBridge.State) :
    Option (CheckedExecution snapshots finalState) :=
  match snapshots.certify with
  | none =>
      none
  | some stages =>
      if finalBufferEq :
          stateBuffer finalState = snapshots.output then
        some {
          stages
          final_buffer_eq := finalBufferEq
        }
      else
        none

end CertiLean.EmitC.Instrumented

/-!
## Execution audit for complete generated C translation units

This module runs the complete pinned mutable emitter and compares its final
buffer with the independently reconstructed header, function section,
initialization and optional entry point, and footer under both generated-C
file layouts.
-/

namespace CertiLean.Audit.EmitCTranslationUnit

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open Lean.Elab.Command
open CertiLean.CompCert.V318
open CertiLean.EmitC

def objectDeclaration : Decl .impure where
  toSignature := {
    name := `CertiLean.Audit.EmitCTranslationUnit.objectValue
    levelParams := []
    type := ImpureType.object
    params := #[]
  }
  value := .code (.unreach ImpureType.object)
  recursive := false
  inlineAttr? := none

def scalarDeclaration : Decl .impure where
  toSignature := {
    name := `CertiLean.Audit.EmitCTranslationUnit.scalarValue
    levelParams := []
    type := ImpureType.uint32
    params := #[]
  }
  value := .code (.unreach ImpureType.uint32)
  recursive := false
  inlineAttr? := none

def parameter (name : Name) : Param .impure where
  fvarId := .mk name
  binderName := name
  type := ImpureType.object
  borrow := false

def voidParameter (name : Name) : Param .impure where
  fvarId := .mk name
  binderName := name
  type := ImpureType.void
  borrow := false

def parameterizedDeclaration : Decl .impure where
  toSignature := {
    name := `CertiLean.Audit.EmitCTranslationUnit.parameterized
    levelParams := []
    type := ImpureType.object
    params := #[parameter `input]
  }
  value := .code (.unreach ImpureType.object)
  recursive := false
  inlineAttr? := none

def mainDeclaration
    (arity : Nat) : Decl .impure where
  toSignature := {
    name := `main
    levelParams := []
    type := ImpureType.object
    params :=
      if arity == 2 then
        #[parameter `args, voidParameter `ioState]
      else
        #[voidParameter `ioState]
  }
  value := .code (.unreach ImpureType.object)
  recursive := false
  inlineAttr? := none

def runtimeBoundary : Resolve.RuntimeBoundary where
  closureMaxArgs := Lean.closureMaxArgs
  target := .lp64
  targetValid := by
    simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
      Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  inlineExpansion := fun _ _ _ => none

abbrev appendIdentifierBits :=
  LP64ClightContext.appendIdentifierBits

abbrev appendIdentifierCharacter :=
  LP64ClightContext.appendIdentifierCharacter

abbrev sourceIdentifier :=
  LP64ClightContext.sourceIdentifier

abbrev freshIdentifier :=
  LP64ClightContext.freshIdentifier

theorem freshIdentifier_injective :
    Function.Injective freshIdentifier :=
  LP64ClightContext.freshIdentifier_injective

abbrev initializationClightContext :=
  LP64ClightContext.context

/--
The concrete translation-unit context supplies the exact generated identifier
requested at every temporary-allocation index.
-/
abbrev initializationFreshIdentifierSupply :=
  LP64ClightContext.freshIdentifierSupply

def emittedInitializationAndMain
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM String :=
  withEnv environment do
    let context :=
      UpstreamBridge.Context.create
        declarations #[] moduleName
    let action : UpstreamBridge.PublicEmitM Unit := do
      if (← getEnv).header.isModule then
        UpstreamBridge.emitInitFn (phases := .runtime)
        UpstreamBridge.emitInitFn (phases := .comptime)
        UpstreamBridge.emitLegacyInitFn
      else
        UpstreamBridge.emitInitFn (phases := .all)
      UpstreamBridge.emitMainFnIfNeeded
    let (_, state) ←
      CompilerM.run
        ((action.run context).run UpstreamBridge.State.empty)
        (phase := .impure)
    return UpstreamBridge.State.buf state

def emittedModuleInitializations
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM String :=
  withEnv environment do
    let context :=
      UpstreamBridge.Context.create
        declarations #[] moduleName
    let action : UpstreamBridge.PublicEmitM Unit := do
      if (← getEnv).header.isModule then
        UpstreamBridge.emitInitFn (phases := .runtime)
        UpstreamBridge.emitInitFn (phases := .comptime)
        UpstreamBridge.emitLegacyInitFn
      else
        UpstreamBridge.emitInitFn (phases := .all)
    let (_, state) ←
      CompilerM.run
        ((action.run context).run UpstreamBridge.State.empty)
        (phase := .impure)
    return UpstreamBridge.State.buf state

def emittedEntryPoint
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM String :=
  withEnv environment do
    let context :=
      UpstreamBridge.Context.create
        declarations #[] moduleName
    let action : UpstreamBridge.PublicEmitM Unit :=
      UpstreamBridge.emitMainFnIfNeeded
    let (_, state) ←
      CompilerM.run
        ((action.run context).run UpstreamBridge.State.empty)
        (phase := .impure)
    return UpstreamBridge.State.buf state

def emittedTranslationUnit
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM String :=
  withEnv environment do
    let context :=
      UpstreamBridge.Context.create
        declarations #[] moduleName
    let (_, state) ←
      CompilerM.run
        ((UpstreamBridge.reconstructedMain.run context).run
          UpstreamBridge.State.empty)
        (phase := .impure)
    return UpstreamBridge.State.buf state

def emittedInstrumentedTrace
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM (Except String (String × StageTrace.Trace)) :=
  withEnv environment do
    let context :=
      UpstreamBridge.Context.create
        declarations #[] moduleName
    let (snapshots, finalState) ←
      CompilerM.run
        ((Instrumented.main.run context).run
          UpstreamBridge.State.empty)
        (phase := .impure)
    match
        Instrumented.certifyExecution snapshots finalState with
    | none =>
        return .error
          "instrumented cumulative stage equations were not validated"
    | some checked =>
        return .ok
          (Instrumented.stateBuffer finalState,
            checked.stages.trace)

def transparentTrace
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM (Except String StageTrace.Trace) :=
  withEnv environment do
    let internalized ←
      CompilerM.run
        (Resolve.internalizeDeclarations declarations)
        (phase := .impure)
    match
        Resolve.resolveFunctionSection
          (.ofEnvironment environment) declarations internalized #[] with
    | .error error =>
        return .error s!"function resolution failed: {repr error}"
    | .ok resolved =>
        match resolved.emit runtimeBoundary with
        | .error error =>
            return .error s!"function rendering failed: {repr error}"
        | .ok functionSection =>
            match
                Initialization.initializationAndMainText
                  moduleName (.ofEnvironment environment) declarations with
            | .error error =>
                return .error
                  s!"initialization rendering failed: {repr error}"
            | .ok initializationAndMain =>
                return .ok {
                  header :=
                    Envelope.fileHeaderText
                      moduleName environment.imports
                  functionSection := functionSection.render
                  initializationAndMain
                  footer := Envelope.fileFooterText
                }

def transparentTranslationUnit
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CoreM (Except String String) :=
  withEnv environment do
    let internalized ←
      CompilerM.run
        (Resolve.internalizeDeclarations declarations)
        (phase := .impure)
    match
        Resolve.resolveFunctionSection
          (.ofEnvironment environment) declarations internalized #[] with
    | .error error =>
        return .error s!"function resolution failed: {repr error}"
    | .ok resolved =>
        match resolved.emit runtimeBoundary with
        | .error error =>
            return .error s!"function rendering failed: {repr error}"
        | .ok functionSection =>
            match
                Initialization.initializationAndMainText
                  moduleName (.ofEnvironment environment) declarations with
            | .error error =>
                return .error
                  s!"initialization rendering failed: {repr error}"
            | .ok initializationAndMain =>
                return .ok <|
                  Envelope.fileHeaderText
                      moduleName environment.imports ++
                    functionSection.render ++
                    initializationAndMain ++
                    Envelope.fileFooterText

def checkRendering
    (label : String)
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CommandElabM Unit := do
  let actual ← liftCoreM <|
    emittedInitializationAndMain
      moduleName environment declarations
  match
      Initialization.initializationAndMainText
        moduleName (.ofEnvironment environment) declarations with
  | .ok expected =>
      unless actual == expected do
        throwError
          "{label}: generated initialization/entry-point text differs"
  | .error error =>
      throwError
        "{label}: transparent renderer rejected the input: {repr error}"

def checkInitializationClight
    (label : String)
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CommandElabM Unit := do
  let actual ← liftCoreM <|
    emittedModuleInitializations
      moduleName environment declarations
  match
      InitializationClight.build
        moduleName (.ofEnvironment environment) declarations with
  | .error error =>
      throwError
        "{label}: typed module initialization construction failed: {repr error}"
  | .ok program =>
    match
        Initialization.moduleInitializationsText
          moduleName (.ofEnvironment environment) declarations with
    | .error error =>
      throwError
        "{label}: initialization specification failed: {repr error}"
    | .ok text =>
      unless program.render == text do
        throwError
          "{label}: typed module initialization rendering differs from the transparent specification\n\ntyped:\n{program.render}\nspecification:\n{text}"
      unless actual == text do
        throwError
          "{label}: typed module initialization differs from the real emitter"
      match
          ToClight.lowerTranslationUnit
            initializationClightContext program.surfaceUnit with
      | .error error =>
          throwError
            "{label}: typed module initialization Clight lowering failed: {repr error}"
      | .ok _ =>
          pure ()

def checkEntryPointClight
    (label : String)
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure))
    (declaration : Decl .impure) :
    CommandElabM Unit := do
  let actual ← liftCoreM <|
    emittedEntryPoint moduleName environment declarations
  match
      EntryPointClight.build
        moduleName (.ofEnvironment environment) declaration with
  | .error error =>
      throwError
        "{label}: typed entry-point construction failed: {repr error}"
  | .ok program =>
    match
        Initialization.mainText
          moduleName (.ofEnvironment environment) declaration with
    | .error error =>
      throwError
        "{label}: entry-point specification failed: {repr error}"
    | .ok text =>
      unless program.render == text do
        throwError
          "{label}: typed entry-point rendering differs from the transparent specification\n\ntyped:\n{program.render}\nspecification:\n{text}"
      unless actual == text do
        throwError
          "{label}: typed entry point differs from the real emitter"
      match
          ToClight.lowerTranslationUnit
            initializationClightContext
            (program.nonWindowsSurfaceUnit
              initializationClightContext.target.charSignedness) with
      | .error error =>
          throwError
            "{label}: typed entry-point Clight lowering failed: {repr error}"
      | .ok _ =>
          pure ()

def checkClight
    (label : String)
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CommandElabM Unit := do
  let internalized ← liftCoreM <| withEnv environment do
    CompilerM.run
      (Resolve.internalizeDeclarations declarations)
      (phase := .impure)
  match
      Resolve.resolveFunctionSection
        (.ofEnvironment environment) declarations internalized #[] with
  | .error error =>
      throwError
        "{label}: complete Clight function resolution failed: {repr error}"
  | .ok resolved =>
    match resolved.emit runtimeBoundary with
    | .error error =>
      throwError
        "{label}: complete Clight function construction failed: {repr error}"
    | .ok functionSection =>
      match
          Clight.build
            moduleName (.ofEnvironment environment) declarations with
      | .error error =>
        throwError
          "{label}: complete Clight generated-section construction failed: {repr error}"
      | .ok sections =>
        match
            Initialization.initializationAndMainText
              moduleName (.ofEnvironment environment) declarations with
        | .error error =>
          throwError
            "{label}: complete Clight source specification failed: {repr error}"
        | .ok text =>
          unless sections.render == text do
            throwError
              "{label}: combined typed generated sections differ from the source specification"
          match
              ToClight.lowerTranslationUnit
                initializationClightContext
                (sections.withFunctionSection
                  functionSection
                  initializationClightContext.target.charSignedness) with
          | .error error =>
              throwError
                "{label}: combined executable translation-unit Clight lowering failed: {repr error}"
          | .ok _ =>
              pure ()

def checkTranslationUnitRendering
    (label : String)
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CommandElabM Unit := do
  let actual ← liftCoreM <|
    emittedTranslationUnit moduleName environment declarations
  match ← liftCoreM <|
      transparentTranslationUnit moduleName environment declarations with
  | .ok expected =>
      unless actual == expected do
        throwError
          "{label}: complete generated C translation unit differs"
  | .error error =>
      throwError "{label}: {error}"

def checkInstrumentedRendering
    (label : String)
    (moduleName : Name)
    (environment : Environment)
    (declarations : Array (Decl .impure)) :
    CommandElabM Unit := do
  let ordinary ← liftCoreM <|
    emittedTranslationUnit moduleName environment declarations
  let instrumented ← liftCoreM <|
    emittedInstrumentedTrace moduleName environment declarations
  let expected ← liftCoreM <|
    transparentTrace moduleName environment declarations
  match instrumented, expected with
  | .ok (output, actualTrace), .ok expectedTrace =>
      unless output == ordinary do
        throwError
          "{label}: instrumented output differs from ordinary emitter output"
      unless output == actualTrace.render do
        throwError
          "{label}: certified instrumented stages do not render the output"
      unless actualTrace.header == expectedTrace.header do
        throwError
          "{label}: instrumented header differs from the transparent renderer"
      unless
          actualTrace.functionSection ==
            expectedTrace.functionSection do
        throwError
          "{label}: instrumented function section differs from the transparent renderer"
      unless
          actualTrace.initializationAndMain ==
            expectedTrace.initializationAndMain do
        throwError
          "{label}: instrumented initialization/entry-point stage differs from the transparent renderer"
      unless actualTrace.footer == expectedTrace.footer do
        throwError
          "{label}: instrumented footer differs from the transparent renderer"
  | .error error, _ =>
      throwError "{label}: {error}"
  | _, .error error =>
      throwError "{label}: {error}"

def checkEnvironment
    (labelPrefix : String)
    (modulePrefix : Name)
    (environment : Environment) :
    CommandElabM Unit := do
  let declarations := #[
    objectDeclaration,
    scalarDeclaration,
    parameterizedDeclaration
  ]
  checkRendering
    (labelPrefix ++ "-library")
    (modulePrefix ++ `Library)
    environment
    declarations
  checkTranslationUnitRendering
    (labelPrefix ++ "-library")
    (modulePrefix ++ `Library)
    environment
    declarations
  checkInstrumentedRendering
    (labelPrefix ++ "-library")
    (modulePrefix ++ `Library)
    environment
    declarations
  checkInitializationClight
    (labelPrefix ++ "-library")
    (modulePrefix ++ `Library)
    environment
    declarations
  checkClight
    (labelPrefix ++ "-library")
    (modulePrefix ++ `Library)
    environment
    declarations
  checkRendering
    (labelPrefix ++ "-main-one-argument")
    (modulePrefix ++ `MainOne)
    environment
    (declarations.push <| mainDeclaration 1)
  checkTranslationUnitRendering
    (labelPrefix ++ "-main-one-argument")
    (modulePrefix ++ `MainOne)
    environment
    (declarations.push <| mainDeclaration 1)
  checkInstrumentedRendering
    (labelPrefix ++ "-main-one-argument")
    (modulePrefix ++ `MainOne)
    environment
    (declarations.push <| mainDeclaration 1)
  checkEntryPointClight
    (labelPrefix ++ "-main-one-argument")
    (modulePrefix ++ `MainOne)
    environment
    (declarations.push <| mainDeclaration 1)
    (mainDeclaration 1)
  checkClight
    (labelPrefix ++ "-main-one-argument")
    (modulePrefix ++ `MainOne)
    environment
    (declarations.push <| mainDeclaration 1)
  checkRendering
    (labelPrefix ++ "-main-two-arguments")
    (modulePrefix ++ `MainTwo)
    environment
    (declarations.push <| mainDeclaration 2)
  checkTranslationUnitRendering
    (labelPrefix ++ "-main-two-arguments")
    (modulePrefix ++ `MainTwo)
    environment
    (declarations.push <| mainDeclaration 2)
  checkInstrumentedRendering
    (labelPrefix ++ "-main-two-arguments")
    (modulePrefix ++ `MainTwo)
    environment
    (declarations.push <| mainDeclaration 2)
  checkEntryPointClight
    (labelPrefix ++ "-main-two-arguments")
    (modulePrefix ++ `MainTwo)
    environment
    (declarations.push <| mainDeclaration 2)
    (mainDeclaration 2)
  checkClight
    (labelPrefix ++ "-main-two-arguments")
    (modulePrefix ++ `MainTwo)
    environment
    (declarations.push <| mainDeclaration 2)

def checkLayout
    (label : String)
    (moduleName : Name)
    (isModule : Bool)
    (environment : Environment) :
    CommandElabM Unit := do
  unless environment.header.isModule == isModule do
    throwError "{label}: unexpected module layout"
  let some checked := environment.toKernelEnv.find? `main
    | throwError "{label}: missing kernel declaration `main`"
  let some entry := environment.find? `main
    | throwError "{label}: missing elaborator declaration `main`"
  unless entry.name == `main && entry.type == checked.type &&
      checked.type == mkApp (mkConst ``IO) (mkConst ``UInt32) do
    throwError "{label}: expected a checked `main : IO UInt32`, found {checked.type}"
  checkEnvironment label moduleName environment

end CertiLean.Audit.EmitCTranslationUnit

section

/-
The root `main : IO UInt32` whose generated entry point the test checks is the
one of `CertiLeanExamples.ExitSeven.Source`, imported above: a library has
one root `main`.
-/

open Lean.Elab.Command

run_cmd do
  CertiLean.Audit.EmitCTranslationUnit.checkLayout "legacy"
    `CertiLean.Audit.EmitCTranslationUnit.Legacy false (← Lean.getEnv)

end

namespace CertiLean.EmitC.Mangle

/-! Check the numeric suffix of a mangled name and the package prefix of a module initializer. -/

example : name (.num (.str .anonymous "x") 1) "v_" = "v_x_1_" := by
  decide +kernel

example :
    moduleInitializationFunctionName `CertiLean.Program.Unit
        (some "certiLean") .all =
      "initialize_certiLean_CertiLean_Program_Unit" := by
  decide +kernel

end CertiLean.EmitC.Mangle

namespace CertiLean.EmitC.ToClight

#guard natArithSymbolBytes = EmitC.NatArithClight.Kind.all.map fun kind => Utf8.bytes kind.symbol

#guard intArithSymbolBytes = EmitC.IntArithClight.Kind.all.map fun kind => Utf8.bytes kind.symbol

#guard toIntSymbolBytes = EmitC.IntArithClight.ToInt.all.map fun conversion => Utf8.bytes conversion.symbol

#guard int64ToIntNameBytes = Utf8.bytes EmitC.IntArithClight.int64ToIntName

end CertiLean.EmitC.ToClight
