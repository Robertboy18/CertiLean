/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Upstream
import CertiLean.EmitC.Resolve

/-!
# Validation against Lean's public C emitter

The transparent constructor in `Direct` is useful only when it is tied back to
the string returned by Lean's real public `emitCForDecls` entry point. This
module retains an exact successful `CoreM` execution and provides a
proof-producing validator for rendered function-definition slices.

The complete translation-unit composition is built in `EmitC.Pipeline`.
-/

namespace CertiLean.EmitC.Public

open Lean
open Lean.Compiler.LCNF

/--
A kernel-checkable decomposition witnessing one rendered string as a
contiguous slice of another.
-/
structure RenderedSplit
    (needle output : String) where
  before : String
  after : String
  output_eq :
    output = before ++ needle ++ after

/--
Search for `needle` in `output`, then retain the result only after checking
the exact string decomposition. The search chooses the first occurrence.
-/
def findRenderedSplit
    (needle output : String) :
    Option (RenderedSplit needle output) :=
  match output.find? needle with
  | none =>
      none
  | some position =>
      let before := (output.sliceTo position).copy
      let suffix := (output.sliceFrom position).copy
      let after :=
        String.ofList
          (suffix.toList.drop needle.toList.length)
      if outputEq :
          output = before ++ needle ++ after then
        some {
          before
          after
          output_eq := outputEq
        }
      else
        none

/--
A kernel-checkable decomposition witnessing that one rendered string is the
suffix of another.
-/
structure RenderedSuffix
    (suffix output : String) where
  before : String
  output_eq :
    output = before ++ suffix

/--
Compute the candidate prefix before `suffix`, then retain it only after
checking the exact string equation.
-/
def findRenderedSuffix
    (suffix output : String) :
    Option (RenderedSuffix suffix output) :=
  let before := (output.dropEnd suffix.length).copy
  if outputEq :
      output = before ++ suffix then
    some {
      before
      output_eq := outputEq
    }
  else
    none

/--
An exact successful execution of Lean 4.37.0's public C-emission entry point.
-/
structure EmitCForDeclsRun
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String) where
  coreContext : Core.Context
  coreState : Core.State
  finalCoreState : Core.State
  ioState : ST.Internal.Void IO.RealWorld
  finalIOState : ST.Internal.Void IO.RealWorld
  run_eq :
    (emitCForDecls moduleName declarationNames
        |>.run coreContext coreState) ioState =
      EST.Out.ok (output, finalCoreState) finalIOState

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

/--
Successful executions of both public C emission and transparent
function-section preparation from the same Lean environment, options, and
initial core state.
-/
structure ResolvedEmitCForDeclsRun
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection) where
  coreContext : Core.Context
  coreState : Core.State
  emitFinalCoreState : Core.State
  prepareFinalCoreState : Core.State
  emitIOState : ST.Internal.Void IO.RealWorld
  emitFinalIOState : ST.Internal.Void IO.RealWorld
  prepareIOState : ST.Internal.Void IO.RealWorld
  prepareFinalIOState : ST.Internal.Void IO.RealWorld
  emit_run_eq :
    (emitCForDecls moduleName declarationNames
        |>.run coreContext coreState) emitIOState =
      EST.Out.ok (output, emitFinalCoreState) emitFinalIOState
  prepare_run_eq :
    (Resolve.prepareFunctionSection declarationNames
        |>.run coreContext coreState) prepareIOState =
      EST.Out.ok
        (.ok resolved, prepareFinalCoreState)
        prepareFinalIOState

/--
The exact function text produced by the transparent constructor occurs as one
contiguous slice of the public emitter output.
-/
structure FunctionSlice
    (context : Direct.Context)
    (declaration : Decl .impure)
    (output : String) where
  definition : Surface.FunctionDefinition
  direct_eq :
    Direct.emitFunctionDefinition context declaration =
      .ok (some definition)
  before : String
  after : String
  output_eq :
    output = before ++ definition.render ++ after

/--
The complete declaration-and-definition section occurs contiguously in the
public output.
-/
structure FunctionSectionSlice
    (context : Direct.Context)
    (otherModuleNames : List Name)
    (localDeclarations : List (Decl .impure))
    (output : String) where
  functionUnit : Surface.TranslationUnit
  direct_eq :
    Direct.emitFunctionSection context otherModuleNames localDeclarations =
      .ok functionUnit
  before : String
  after : String
  output_eq :
    output = before ++ functionUnit.render ++ after

/-- `Direct.emitFunctionSection` succeeds on `localDeclarations` and the rendering of the resulting translation unit
occurs as a contiguous slice of `output`. -/
def ContainsRenderedFunctionSection
    (context : Direct.Context)
    (otherModuleNames : List Name)
    (localDeclarations : List (Decl .impure))
    (output : String) : Prop :=
  ∃ functionUnit before after,
    Direct.emitFunctionSection
        context otherModuleNames localDeclarations =
      .ok functionUnit ∧
    output = before ++ functionUnit.render ++ after

/-- A `FunctionSectionSlice` proves `ContainsRenderedFunctionSection` for the same context, module names, declarations
and output. -/
theorem FunctionSectionSlice.sound
    {context : Direct.Context}
    {otherModuleNames : List Name}
    {localDeclarations : List (Decl .impure)}
    {output : String}
    (slice :
      FunctionSectionSlice
        context otherModuleNames localDeclarations output) :
    ContainsRenderedFunctionSection
      context otherModuleNames localDeclarations output := by
  exact ⟨slice.functionUnit, slice.before, slice.after,
    slice.direct_eq, slice.output_eq⟩

end CertiLean.EmitC.Public
