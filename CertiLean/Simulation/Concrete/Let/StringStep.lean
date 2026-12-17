/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.BigNatStep
import CertiLean.Simulation.Concrete.Let.String

/-!
# Recursive step of string-literal lets

A `let` of a string literal with an object-represented destination is emitted as a call of
`lean_mk_string_unchecked` on the string global of the literal and its byte and character counts.
Over the concrete literal layer `LiteralRuntimeLayer.extend base` of every base interface, such a
`let` extends a recursive generated-body simulation of its continuation to the `let`
(`LocatedRecursiveWith.stringLet`), for every program, root frame, invariant, result relation and
Clight tail, at the entry premise `FrameReady` (the complete-program frame of the initialized
globals), which the step keeps. The step is the string-literal edge
(`StringLetEdge.ofLocatedEntry`) through the one-statement literal step
(`FramedLocatedEntryRelation.literalCallLetSimulation`, shared with the natural literals). With
`LocatedRecursiveWith.natLiteralLet` over the inner string layer, one step covers a `let` of every
natural or string literal (`LocatedRecursiveWith.allocatingLiteralLet`).

The call target is resolved in the assembled program from the external
`lean_mk_string_unchecked` declaration of the runtime header
(`LiteralCallExecution.resolvedStringTarget`), whose identifier no generated local shadows
(`LiteralFunctionNames.mkStringUncheckedGeneratedNameSeparation`). The string globals of the
function and their addresses follow from the containment of the function's string table in the
final string table of the certificate, as for the natural literals of `Let/BigNatStep.lean`.
-/

namespace CertiLean.EmitC.LiteralFunctionNames

open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeFunctionNames

/-- `lean_mk_string_unchecked` is separated from generated local-name families. -/
theorem mkStringUncheckedGeneratedNameSeparation :
    GeneratedFunctionNameSeparation LiteralHeaderClight.mkStringUncheckedName :=
  generatedNameSeparation LiteralHeaderClight.mkStringUncheckedName (by decide)

end CertiLean.EmitC.LiteralFunctionNames

namespace CertiLean.EmitC.LiteralCallExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Resolve the external `lean_mk_string_unchecked` declaration of the runtime header in the
assembled program, from a local environment without its identifier. -/
def resolvedStringTarget
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate context runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.mkStringUnchecked.identifier = none) :
    ResolvedStringTarget model locals temps memory context header where
  target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (certified.headerFunctionResolution globalLaws
        header.mkStringUnchecked.member)
      localAbsent
      (by rw [stringFundef_eq_external]; rfl)
      (classification.classifyFunctionType _ _ _)
  calledFunction_eq := rfl

end CertiLean.EmitC.LiteralCallExecution

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace ErasedLetProgramEnvironment

/-- Resolve the external `lean_mk_string_unchecked` target at one recursive entry. -/
def stringResolvedTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState code clightTail root) :
    LiteralCallExecution.ResolvedStringTarget
      (clightModel program runtime) targetLocals targetTemps initialMemory
      LP64ClightContext.context header := by
  apply LiteralCallExecution.resolvedStringTarget certified header
  · rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime initialMemory
  · exact functionClassification program runtime
  · exact located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        LiteralHeaderClight.mkStringUncheckedName
        header.mkStringUnchecked.identifier
        LiteralFunctionNames.mkStringUncheckedGeneratedNameSeparation
        header.mkStringUnchecked.identifier_eq))

end ErasedLetProgramEnvironment

namespace LocatedRecursiveWith

/--
A `let` of a string literal with an object-represented destination extends a recursive simulation
`LocatedRecursiveWith` of its continuation code over the concrete literal layer
`LiteralRuntimeLayer.extend base`, at every root frame, invariant, result relation and Clight
tail, under the entry premise `FrameReady` (the complete-program frame of the initialized
globals), to the `let`, under the same execution continuation, when the `let` preserves the
invariant (`preserves`, `LetPreservesWith`, `True` at `none`) and the function's string table lies
in the final string table of the certificate (`finalMember`). The step is the string-literal edge,
which calls `lean_mk_string_unchecked` on the string global of the literal, resolved in the
assembled program from the runtime header `header`
(`ErasedLetProgramEnvironment.stringResolvedTarget`). The string globals come from
`ErasedLetProgramEnvironment.literalStringGlobalAvailable`, and their addresses from
`ErasedLetProgramEnvironment.literalStringAddressAvailable` at the initial memory of `FrameReady`,
since every identifier of the final table is a resolved name `__stringlit_N`
(`ToClight.lowerTranslationUnit_stringNames`). `literalRefinement` states that every literal step
of the primitive set is a step of the concrete literal relation. The call preserves every existing
block, the assignment writes the destination local, whose block is not reserved, and the
complete-program frame is kept.
-/
theorem stringLet
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (LiteralRuntimeLayer.extend base)) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        (LiteralRuntimeLayer.extend base) functionDeclaration directContext
        lowered.function)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (finalMember :
      ∀ entry, entry ∈ lowered.stringTable.entries →
        entry ∈ certified.clight.lowered.stringTable.entries)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : String}
    (valueShape : declaration.value = .lit (.str value))
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program (LiteralRuntimeLayer.extend base)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation next clightTail none
        [FrameReady program (LiteralRuntimeLayer.extend base) targetLocals]) :
    LocatedRecursiveWith frame invariant program (LiteralRuntimeLayer.extend base)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      resultRelation (.let declaration next) clightTail none
      [FrameReady program (LiteralRuntimeLayer.extend base) targetLocals] :=
  introWith fun premises located held sourceTyped holds rootExtension preserved
      sourceExecution => by
    obtain ⟨baseline⟩ := held _ (List.mem_singleton.mpr rfl)
    have stringGlobal :
        LiteralStringGlobalAvailable program.input LP64ClightContext.context
          lowered.stringTable :=
      environment.literalStringGlobalAvailable finalMember
    obtain ⟨_, _, valueStep, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
    obtain ⟨edge⟩ :=
      StringLetEdge.ofLocatedEntry (located := ⟨located, baseline⟩) valueShape valueStep
        literalRefinement objectType (isTailCall_let_literal valueShape)
        (programNatLiteralTargetCompatibilityAtDeclaration certified
          environment.directContext_eq rfl)
        stringGlobal
        (environment.literalStringAddressAvailable stringGlobal baseline.initialized
          fun member =>
            ToClight.lowerTranslationUnit_stringNames certified.clight.lower_eq
              (finalMember _ member))
        (environment.stringResolvedTarget header located) environment.namesNodup
    exact
      FramedLocatedEntryRelation.literalCallLetSimulation literalRefinement valueShape
        (by rw [valueShape]; exact objectType) edge.destination
        edge.execution.sourceEvaluation edge.execution.concreteEvaluation
        edge.execution.lowering.prefixEmission edge.execution.lowering.statementLowering
        edge.execution.targetExecution.targetSteps (by simp [literalCallClightStatement])
        sourceTyped sourceExecution
        fun childTyped nextExecution =>
          nextRecursive.elimWith premises edge.child.located
            (fun premise member => by
              rw [List.mem_singleton.mp member]
              exact Nonempty.intro edge.child.frame)
            childTyped
            (preserves.holds holds edge.execution.sourceEvaluation)
            (rootExtension.trans
              edge.execution.toObjectLiteral.allocationExtension)
            ((preserved.existing premises
                edge.execution.toObjectLiteral.callPreservation).assignLocation
              premises edge.execution.toObjectLiteral.destinationLookup
              edge.execution.toObjectLiteral.assignment)
            nextExecution

/--
**A `let` of every allocating literal** (a natural number or a string) with an object-represented
destination, over the literal layer `LiteralRuntimeLayer.extend base` of every base interface, at
the entry premise `FrameReady`: it extends a recursive simulation of its continuation at
`FrameReady` to the `let`, at every root frame, invariant, result relation and Clight tail. A
natural literal is `natLiteralLet` over the inner string layer (`lean_unsigned_to_nat` below
`UInt32.size`, `lean_cstr_to_nat` from it on), a string literal is `stringLet`
(`lean_mk_string_unchecked`). The string literals and decimal strings of the function lie in the
final string table of the certificate (`finalMember`).
-/
theorem allocatingLiteralLet
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (LiteralRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (LiteralRuntimeLayer.extend base)) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        (LiteralRuntimeLayer.extend base) functionDeclaration directContext
        lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (finalMember :
      ∀ entry, entry ∈ lowered.stringTable.entries →
        entry ∈ certified.clight.lowered.stringTable.entries)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (allocating : (∃ value, literal = .nat value) ∨ ∃ value, literal = .str value)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program (LiteralRuntimeLayer.extend base)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation next clightTail none
        [FrameReady program (LiteralRuntimeLayer.extend base) targetLocals]) :
    LocatedRecursiveWith frame invariant program (LiteralRuntimeLayer.extend base)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      resultRelation (.let declaration next) clightTail none
      [FrameReady program (LiteralRuntimeLayer.extend base) targetLocals] := by
  rcases allocating with ⟨value, rfl⟩ | ⟨value, rfl⟩
  · exact natLiteralLet (base := StringRuntimeLayer.extend base) environment literalHeader
      literalRefinement finalMember valueShape objectType preserves nextRecursive
  · exact stringLet environment literalHeader.external literalRefinement finalMember valueShape
      objectType preserves nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
