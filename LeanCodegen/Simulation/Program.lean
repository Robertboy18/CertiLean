/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Env
import LeanCodegen.Simulation.Let.Scalar

/-!
# The complete-program theorems

The body correspondence stated in the complete generated program, the
increment resources at an emitted declaration occurrence, and target
compatibility of the complete program.
-/

/-!
## Universal correspondence in the complete generated program

This module applies `UniversalBodyCorrespondence` to the exact declaration
occurrence selected from the complete generated translation unit.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge

/--
Execute the exact generated declaration occurrence for one real source
execution.

Unlike the lower-level complete-program theorem, the caller supplies a
universal correspondence provider and an actual source `Exec` derivation.
The produced assembled execution is indexed by `PinnedResultRelation`, so its
source result is provably the result of that supplied execution.
-/
theorem emittedProgramDeclarationExecutionOfSourceExecution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {initialMemory : model.Memory}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program initialMemory)
    {declaration : Decl .impure}
    (occurrence :
      ProgramSimulation.EmittedDeclarationOccurrence
        certificate laws declaration)
    {directContext : Direct.Context}
    {code : Code .impure}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        occurrence.selection.loweredFunction continuation)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryLocals callerLocals :
      ClightSemantics.LocalEnvironment model}
    {entryTemps callerTemps :
      ClightSemantics.TempEnvironment model}
    {entryMemory : model.Memory}
    {arguments : List model.Value}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceResult : ExecResult rt}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    (callerLocalAbsent :
      callerLocals occurrence.selection.identifier = none)
    (placementDefinition :
      emitted.definition = occurrence.definition)
    (placementStringTable :
      emitted.stringTable = occurrence.selection.inputStringTable)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility
        directContext clightContext)
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (compCertLaws :
      RuntimeRefinement.CompCertV318BoxedEntryLaws
        model clightContext allocator)
    (functionEntry_eq :
      functionEntry =
        ClightSemantics.functionEntry1 model allocator)
    (hcontext :
      directContext = {
        resolved.context runtime with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (hinfo :
      Direct.requireFunction
          (resolved.context runtime) declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue : declaration.value = .code code)
    (hboxed :
      (resolved.context runtime).closureMaxArgs <
          declaration.params.size ∧
        info.boxedName = true)
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext (.pointer .leanObjectPointer) =
        .ok clightType)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator
        occurrence.selection.loweredFunction.function arguments
        initialMemory entryLocals entryTemps entryMemory)
    (arguments_eq :
      arguments = [model.pointerValue arrayBlock arrayOffset])
    (arrayBlockValid :
      model.validBlock initialMemory arrayBlock)
    (initialized :
      RuntimeRefinement.InitializedBoxedArgumentArray model clightContext
        declaration.params.size arrayBlock arrayOffset values entryMemory)
    (sourceExecution :
      Exec rt sourceJoins sourceState code sourceResult)
    (correspondence :
      UniversalBodyCorrespondence resultRelation directContext
        clightContext functionEntry
        occurrence.selection.loweredFunction continuation
        entryLocals entryTemps sourceJoins sourceState code emitted
        (fun outerMemory =>
          let generatedLocal :=
            DeclarationSimulation.EmittedFunctionStartPlacement.boxedParameterLocalBindingCertificate
              emitted hinfo hactive hvalue hboxed
                (by
                  simpa [placementDefinition] using occurrence.emission)
              hidentifier htype
          RuntimeRefinement.GeneratedBoxedArgumentExecutionResources
            directContext model clightContext generatedLocal functionEntry
            occurrence.selection.loweredFunction.function continuation
            entryLocals entryTemps arrayBlock arrayOffset
            [.label emitted.entryLabel
              (Clight.Statement.sourceSeq emitted.bodyStatements)]
            declaration.params.toList.zipIdx emitted.surfaceOuterBefore
            emitted.parameterState emitted.clightOuterBefore
            emitted.bodyInitialLoweringState entryMemory outerMemory)) :
    Nonempty
      (DeclarationAssembledSimulation.AssembledDeclarationExecution
        occurrence.selection emitted
        (resultRelation :=
          PinnedResultRelation resultRelation sourceResult)
        (functionEntry := functionEntry)
        (entryLocals := entryLocals)
        (callerLocals := callerLocals)
        (entryTemps := entryTemps)
        (callerTemps := callerTemps)
        (entryMemory := entryMemory)
        (initialMemory := initialMemory)
        (arguments := arguments)
        (sourceJoins := sourceJoins)
        (sourceState := sourceState)) := by
  apply
    ProgramSimulation.EmittedFunctionStartPlacement.emittedProgramDeclarationExecution
      occurrence emitted callerLocalAbsent placementDefinition
      placementStringTable
      ⟨compatibility, sourceIdentifiersInjective, compCertLaws,
        ⟨⟨hcontext, hinfo, hactive, hvalue, occurrence.emission⟩, hboxed,
          hidentifier, htype⟩,
        ⟨functionEntry_eq, entry, arguments_eq⟩, arrayBlockValid⟩
      initialized
  intro outerMemory resources
  exact correspondence sourceExecution outerMemory resources

end LeanCodegen.EmitC.Simulation

/-!
## Increment resources at an exact generated declaration occurrence

This module specializes reusable ownership-increment runtime laws to the
function occurrence selected from the complete generated translation unit.
The function-local name certificate is constructed from the actual declaration
emission equation and checked lowering placement.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames

end LeanCodegen.EmitC.Simulation

/-!
## Target compatibility from the complete generated program

The checked complete-program certificate records that the direct emitter and
the Clight lowerer use the same target. At a selected generated declaration,
the function context changes only the current function and parameter list, so
its target remains the one retained by that certificate.

For the pinned LP64 backend, these facts derive the natural- and
scalar-literal target compatibility consumed by generated expression,
boxed-argument, and `size_t` proofs.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC.RuntimeRefinement

/--
Derive target compatibility for one selected generated declaration from the
exact complete-program certificate and the pinned LP64 target equation.
-/
theorem programNatLiteralTargetCompatibilityAtDeclaration
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : LeanCodegen.CompCert.V318.Clight.Ident}
    {declaration : Decl .impure}
    {directContext : Direct.Context}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext header main)
    (context_eq :
      directContext = {
        resolved.context runtime with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (target_eq :
      clightContext.target = Surface.TargetModel.lp64) :
    NatLiteralTargetCompatibility directContext clightContext := by
  apply NatLiteralTargetSupport.toCompatibility
  · rw [target_eq]
    exact NatLiteralTargetSupport.lp64
  · rw [context_eq]
    simpa using
      certificate.clight.source.envelope.functionSection
        |>.directTarget_eq

/--
Extend the complete-program natural-literal compatibility with the pointer
width required by scalar-literal `size_t` lowering.
-/
theorem programLiteralTargetCompatibilityAtDeclaration
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : LeanCodegen.CompCert.V318.Clight.Ident}
    {declaration : Decl .impure}
    {directContext : Direct.Context}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext header main)
    (context_eq :
      directContext = {
        resolved.context runtime with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (target_eq :
      clightContext.target = Surface.TargetModel.lp64) :
    LiteralLowering.TargetCompatibility directContext clightContext where
  toNatLiteralTargetCompatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration certificate
      context_eq target_eq
  pointer_supported := by
    right
    rw [target_eq]
    rfl

/--
The pinned LP64 target equation supplies the exact pointer-width fact used by
the `USize` scalar-literal execution.
-/
theorem scalarLiteralTargetOfLp64
    {clightContext : ToClight.Context}
    (target_eq :
      clightContext.target = Surface.TargetModel.lp64) :
    ScalarLiteralTarget clightContext where
  pointerBits := by
    rw [target_eq]
    rfl

end LeanCodegen.EmitC.Simulation
