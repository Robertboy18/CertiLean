/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.BigNat
import CertiLean.Simulation.Concrete.StraightLine
import CertiLean.ToClight.StringNames

/-!
# Recursive steps of large natural lets

A `let` of a natural literal at least `UInt32.size` with an object-represented destination is
emitted as a call of `lean_cstr_to_nat` on the decimal string of the literal. Over the concrete
`lean_cstr_to_nat` layer `CstrToNatRuntimeLayer.extend base` of every base interface, such a `let`
extends a recursive generated-body simulation of its continuation to the `let`
(`LocatedRecursiveWith.cstrNaturalLet`), for every program, root frame, invariant, result relation
and Clight tail. The step is the cstr-natural edge (`CstrNaturalLetEdge.ofLocatedEntry`), which
reads the string global of the literal: it needs the complete-program frame of the initialized
globals at every entry, carried as the entry premise `FrameReady`, which the step keeps.

The call target is resolved in the assembled program from the external `lean_cstr_to_nat`
declaration of the runtime header (`LiteralCallExecution.resolvedCstrTarget`), whose identifier no
generated local shadows (`LiteralFunctionNames.cstrToNatGeneratedNameSeparation`).
Every entry of the final string table of a complete-program certificate has its string global in
the assembled program (`Program.Certificate.finalStringGlobal_mem`), which gives the string-global
obligation of every function whose string table lies in the final one. The string-address
obligation follows from an initial memory of the program and the `__stringlit_N` names of the
table's identifiers (`ErasedLetProgramEnvironment.literalStringAddressAvailable`). Every identifier
of the final string table has such a name (`ToClight.lowerTranslationUnit_stringNames`), so
`LocatedRecursiveWith.cstrNaturalLetOfFinal` needs only the containment of the function's table in
the final one.
-/

namespace CertiLean.EmitC.LiteralFunctionNames

open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeFunctionNames

/-- `lean_cstr_to_nat` is separated from generated local-name families. -/
theorem cstrToNatGeneratedNameSeparation :
    GeneratedFunctionNameSeparation LiteralHeaderClight.cstrToNatName :=
  generatedNameSeparation LiteralHeaderClight.cstrToNatName (by decide)

/--
The identifier names `__stringlit_N` of generated string globals are separated from the generated
local-name families: binder names begin with `v`, the other local names with `_` and a letter.
-/
theorem stringGlobalNameSeparation (index : Nat) :
    GeneratedFunctionNameSeparation ("__stringlit_" ++ toString index) where
  binder_ne := by
    intro name equality
    have firstCharacter :=
      congrArg (fun value : String => value.toList.head?) equality
    simp [Direct.binderName, Mangle.name] at firstCharacter
  argumentArray_ne := by
    intro equality
    have secondCharacter :=
      congrArg (fun value : String => value.toList.tail.head?) equality
    simp at secondCharacter
  temporary_ne := by
    intro temporary equality
    have secondCharacter :=
      congrArg (fun value : String => value.toList.tail.head?) equality
    simp at secondCharacter
  boxedArguments_ne := by
    intro equality
    have secondCharacter :=
      congrArg (fun value : String => value.toList.tail.head?) equality
    simp at secondCharacter

end CertiLean.EmitC.LiteralFunctionNames

namespace CertiLean.EmitC.LiteralCallExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Resolve the external `lean_cstr_to_nat` declaration of the runtime header in the assembled
program, from a local environment without its identifier. -/
def resolvedCstrTarget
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
    (localAbsent : locals header.cstrToNat.identifier = none) :
    ResolvedCstrTarget model locals temps memory context header where
  target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (certified.headerFunctionResolution globalLaws
        header.cstrToNat.member)
      localAbsent
      (by rw [cstrFundef_eq_external]; rfl)
      (classification.classifyFunctionType _ _ _)
  calledFunction_eq := rfl

end CertiLean.EmitC.LiteralCallExecution

namespace CertiLean.EmitC.Program

open Lean
open CertiLean.CompCert.V318

/--
Every entry of the final string table of a complete-program certificate has its string global
among the definitions of the assembled program: translation-unit lowering starts from the empty
table, so every final entry was generated together with its global (`ToClight.lowerItems_registry`),
and assembly places all string globals, in the order `strings`, before the header definitions.
-/
theorem Certificate.finalStringGlobal_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {value : String}
    {identifier : Clight.Ident}
    (member :
      (value, identifier) ∈ certificate.clight.lowered.stringTable.entries) :
    ToClight.stringGlobal context identifier value ∈
      certificate.program.definitions := by
  obtain ⟨items, _bodies, itemsLowering, _bodiesLowering, _resolved, loweredEq⟩ :=
    ToClight.lowerTranslationUnit_eq_ok certificate.clight.lower_eq
  have generated :
      ToClight.stringGlobal context identifier value ∈
        certificate.clight.lowered.stringGlobals := by
    rw [loweredEq] at member ⊢
    rcases (ToClight.lowerItems_registry context _ itemsLowering).covered
        value identifier member with inherited | generated
    · simp at inherited
    · exact generated
  have assembled := certificate.assemble_eq
  unfold assemble at assembled
  cases helpersResult : helperDefinitions context with
  | error error =>
      simp only [helpersResult, Bind.bind, Except.bind] at assembled
      cases assembled
  | ok helpers =>
      simp only [helpersResult, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at assembled
      split at assembled
      · injection assembled with programEq
        rw [← programEq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (certificate.strings.permutation.mem_iff.mpr generated)))
      · cases assembled

/--
The string-global obligation `LiteralStringGlobalAvailable` of a function whose string table is
contained in the final string table of a complete-program certificate.
-/
theorem Certificate.literalStringGlobalAvailable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {functionStringTable : ToClight.StringTable}
    (finalMember :
      ∀ entry, entry ∈ functionStringTable.entries →
        entry ∈ certificate.clight.lowered.stringTable.entries) :
    Simulation.LiteralStringGlobalAvailable certificate.program context
      functionStringTable :=
  fun member => certificate.finalStringGlobal_mem (finalMember _ member)

end CertiLean.EmitC.Program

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

/-- `FrameReady program runtime targetLocals`: the entry premise that the target memory keeps the
initialized complete-program globals beneath the locals `targetLocals`
(`Global.ProgramLocalFrameBaseline`), at every world and source state. -/
def FrameReady (program : CheckedProgram) (runtime : Runtime.Interface)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)) :
    BlockAllocation → Runtime.State → Memory.State → Prop :=
  fun _ _ targetMemory =>
    Nonempty (Global.ProgramLocalFrameBaseline program runtime targetLocals targetMemory)

namespace FramedLocatedEntryRelation

/--
A `let` of a literal whose generated C is one statement and whose destination type fits the
literal (`resultReady`), over every runtime interface `runtime`: from a typed source state and a
source execution of the `let`, it has a recursive generated-body simulation followed by
`clightTail` under `resultRelation` and `executionContinuation` when its continuation `next` has
one after the step (`nextSimulation`, at the typed written source state and the execution of
`next`). The statement
is the lowering (`statementLowering`) of the emitted assignment (`prefixEmission`), and it runs
under every statement continuation from the entry locals, temporaries and memory to the
temporaries `finalTemps` and the memory `finalMemory` (`targetSteps`). The concrete literal
evaluation (`concreteEvaluation`) fixes the source result through `literalRefinement`.
`cstrNaturalLetSimulation` and the string-literal step are its instances.
-/
theorem literalCallLetSimulation
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState finalLoweringState : ToClight.State}
    {targetMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {statementTraces : List (clightModel program runtime).Trace}
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueShape : declaration.value = .lit literal)
    (resultReady : LetResultTypeReady declaration.type declaration.value)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (sourceEvaluation :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (concreteEvaluation :
      Runtime.LiteralEvaluation RuntimeLimits.lean64 literal
        sourceState evaluatedState sourceValue)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok [surfaceStatement])
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context surfaceStatement).run
          loweringState =
        .ok (clightStatement, finalLoweringState))
    (targetSteps :
      ∀ statementContinuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.executing function clightStatement statementContinuation
            targetLocals targetTemps targetMemory)
          statementTraces
          (.executing function .skip statementContinuation
            targetLocals finalTemps finalMemory))
    (statementNonempty : clightStatement ≠ .skip)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      SourceStateTyped directContext
          (evaluatedState.write declaration.fvarId sourceValue) →
        Exec (Runtime.model primitives) sourceJoins
          (evaluatedState.write declaration.fvarId sourceValue) next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context finalLoweringState
            (Clight1FunctionEntry program runtime) function executionContinuation
            targetLocals finalTemps finalMemory sourceJoins
            (evaluatedState.write declaration.fvarId sourceValue) next
            sourceResult clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) function executionContinuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨stepState, stepValue, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have literalStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.lit literal) stepState stepValue := by
    simpa only [valueShape] using valueStep
  obtain ⟨state_eq, value_eq⟩ :=
    Runtime.LiteralEvaluation.deterministic concreteEvaluation
      (concreteLiteralEvaluation literalRefinement literalStep)
  have writtenExecution :
      Exec (Runtime.model primitives) sourceJoins
        (evaluatedState.write declaration.fvarId sourceValue) next sourceResult := by
    rw [state_eq, value_eq]
    exact nextExecution
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId sourceValue) :=
    sourceTyped.afterLet
      ⟨destination.destinationSurfaceType,
        destination.typeEmission,
        destination.localEmission⟩
      resultReady literalRefinement sourceEvaluation
  obtain ⟨child⟩ := nextSimulation childTyped writtenExecution
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.ordinaryLet notTail sourceEvaluation child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission child.simulation.emission)
      statementLowering
      (targetSteps
        (.sequence
          (Clight.Statement.sourceSeq
            (child.simulation.clightStatements ++ clightTail))
          executionContinuation))
      statementNonempty⟩

/--
A `let` of a natural literal at least `UInt32.size` with an object-represented destination, from
a framed located entry of the `let` (at the root `none`) followed by the Clight statements
`clightTail` over the concrete `lean_cstr_to_nat` layer, a typed source state and a source
execution of the `let`, has a recursive generated-body simulation followed by `clightTail` under
`resultRelation` and `executionContinuation` when its continuation `next` has one after the step
(`nextSimulation`). `nextSimulation` receives the cstr-natural edge (`CstrNaturalLetEdge`: the
destination local, the registered decimal string, the fresh temporary, the source evaluation, the
concrete call and assignment and the framed located entry of `next`), the typed written source
state and the execution of `next`. `target` resolves `lean_cstr_to_nat` at the entry;
`stringGlobal` and `stringAddress` give the string globals of the function's string table and
their addresses; `literalRefinement` states that every literal step of the primitive set is a step
of the concrete literal relation.
-/
theorem cstrNaturalLetSimulation
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (CstrToNatRuntimeLayer.extend base)) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (stringGlobal :
      LiteralStringGlobalAvailable program.input
        LP64ClightContext.context lowered.stringTable)
    (stringAddress :
      LiteralStringAddressAvailable
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context lowered.function lowered.stringTable)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : ¬ literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (located :
      FramedLocatedEntryRelation program
        (CstrToNatRuntimeLayer.extend base) projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.let declaration next) clightTail)
    (target :
      LiteralCallExecution.ResolvedCstrTarget
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        targetLocals targetTemps targetMemory LP64ClightContext.context
        header)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ edge :
        CstrNaturalLetEdge base program primitives header projectionIds
          directContext lowered.function lowered.stringTable functionContinuation
          loweringState targetLocals targetTemps allocation targetMemory sourceJoins
          sourceState declaration next literal clightTail,
        SourceStateTyped directContext
          (edge.evaluatedState.write declaration.fvarId edge.sourceValue) →
        Exec (Runtime.model primitives) sourceJoins
          (edge.evaluatedState.write declaration.fvarId edge.sourceValue) next
          sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context edge.fresh.finalState
            (Clight1FunctionEntry program (CstrToNatRuntimeLayer.extend base))
            lowered.function executionContinuation targetLocals
            (targetTemps.set edge.fresh.identifier
              edge.execution.targetExecution.resultValue)
            edge.execution.targetExecution.finalMemory sourceJoins
            (edge.evaluatedState.write declaration.fvarId edge.sourceValue) next
            sourceResult clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState
        (Clight1FunctionEntry program (CstrToNatRuntimeLayer.extend base))
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨_, _, valueStep, _⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨edge⟩ :=
    CstrNaturalLetEdge.ofLocatedEntry located range valueShape valueStep
      literalRefinement objectType notTail compatibility stringGlobal
      stringAddress target namesNodup
  exact
    literalCallLetSimulation literalRefinement valueShape (by rw [valueShape]; exact objectType)
      edge.destination
      edge.execution.sourceEvaluation edge.execution.concreteEvaluation
      edge.execution.lowering.prefixEmission edge.execution.lowering.statementLowering
      edge.execution.targetExecution.targetSteps (by simp [literalCallClightStatement])
      sourceTyped sourceExecution (nextSimulation edge)

end FramedLocatedEntryRelation

namespace ErasedLetProgramEnvironment

/-- Resolve the external `lean_cstr_to_nat` target at one recursive entry. -/
def cstrResolvedTarget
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
    LiteralCallExecution.ResolvedCstrTarget
      (clightModel program runtime) targetLocals targetTemps initialMemory
      LP64ClightContext.context header := by
  apply LiteralCallExecution.resolvedCstrTarget certified header
  · rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime initialMemory
  · exact functionClassification program runtime
  · exact located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        LiteralHeaderClight.cstrToNatName
        header.cstrToNat.identifier
        LiteralFunctionNames.cstrToNatGeneratedNameSeparation
        header.cstrToNat.identifier_eq))


/-- The definition names of the checked program of an erased-let environment are distinct. -/
theorem namesNodup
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
        runtime functionDeclaration directContext function) :
    (program.input.definitions.map Prod.fst).Nodup := by
  rw [environment.checkedProgramInput]
  exact certified.definitionNamesNodup

/--
The string-global obligation of a function of an erased-let environment whose string table is
contained in the final string table of the certificate.
-/
theorem literalStringGlobalAvailable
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
    {functionStringTable : ToClight.StringTable}
    (finalMember :
      ∀ entry, entry ∈ functionStringTable.entries →
        entry ∈ certified.clight.lowered.stringTable.entries) :
    LiteralStringGlobalAvailable program.input LP64ClightContext.context
      functionStringTable := by
  rw [environment.checkedProgramInput]
  exact certified.literalStringGlobalAvailable finalMember

/--
The string-address obligation of a function of an erased-let environment: every entry of its
string table whose identifier is the resolved name `__stringlit_N` of some index `N` (`named`), and
whose string global is in the program (`stringGlobal`), evaluates to the address of the global's
block at every function-entry local environment, when the program has an initial memory
(`initialized`). No local of the function has that identifier
(`LiteralFunctionNames.stringGlobalNameSeparation`).
-/
theorem literalStringAddressAvailable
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
    {functionStringTable : ToClight.StringTable}
    (stringGlobal :
      LiteralStringGlobalAvailable program.input LP64ClightContext.context
        functionStringTable)
    {initialMemory : Memory.State}
    (initialized :
      Global.initialMemory program.input = some initialMemory)
    (named :
      ∀ {value : String} {identifier : Clight.Ident},
        (value, identifier) ∈ functionStringTable.entries →
          ∃ index : Nat,
            LP64ClightContext.context.identifier
                ("__stringlit_" ++ toString index) = some identifier) :
    LiteralStringAddressAvailable (clightModel program runtime)
      LP64ClightContext.context function functionStringTable := by
  intro locals temps memory value identifier member allocation
  obtain ⟨index, identifier_eq⟩ := named member
  have localAbsent : locals identifier = none :=
    allocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        ("__stringlit_" ++ toString index) identifier
        (LiteralFunctionNames.stringGlobalNameSeparation index) identifier_eq))
  obtain ⟨block, symbol, -, -⟩ :=
    Global.initialMemory_generatedStringReadback program.input
      LP64ClightContext.context initialMemory identifier value
      environment.namesNodup (stringGlobal member) initialized
  exact ⟨block, localAbsent, .addressOf (.global localAbsent symbol)⟩

end ErasedLetProgramEnvironment

namespace LocatedRecursiveWith

/--
A `let` of a natural literal at least `UInt32.size` with an object-represented destination extends a
recursive simulation `LocatedRecursiveWith` of its continuation code over the concrete
`lean_cstr_to_nat` layer `CstrToNatRuntimeLayer.extend base`, at every root frame, invariant, result
relation and Clight tail, under the entry premise `FrameReady` (the complete-program frame of the
initialized globals), to the `let`, under the same execution continuation, when the `let` preserves
the invariant (`preserves`, `LetPreservesWith`, `True` at `none`). The step is the cstr-natural
edge, which calls `lean_cstr_to_nat` on the registered decimal string, resolved in the assembled
program from the runtime header `header` (`ErasedLetProgramEnvironment.cstrResolvedTarget`);
`stringGlobal` and `stringAddress` give the string globals of the function's string table
(`ErasedLetProgramEnvironment.literalStringGlobalAvailable` gives them when the table is in the
final one) and their addresses (`ErasedLetProgramEnvironment.literalStringAddressAvailable` gives
them from an initial memory and the `__stringlit_N` names), and `literalRefinement` that every
literal step of the primitive set is a step of the concrete literal relation. The definition names
are distinct by the certificate (`ErasedLetProgramEnvironment.namesNodup`). The call preserves every
existing block, the assignment writes the destination local, whose block is not reserved, and the
complete-program frame is kept. It is `FramedLocatedEntryRelation.cstrNaturalLetSimulation` with the
simulation of the continuation at the edge's framed located entry.
-/
theorem cstrNaturalLet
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
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (CstrToNatRuntimeLayer.extend base)) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        (CstrToNatRuntimeLayer.extend base) functionDeclaration directContext
        lowered.function)
    (header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (stringGlobal :
      LiteralStringGlobalAvailable program.input
        LP64ClightContext.context lowered.stringTable)
    (stringAddress :
      LiteralStringAddressAvailable
        (clightModel program (CstrToNatRuntimeLayer.extend base))
        LP64ClightContext.context lowered.function lowered.stringTable)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : ¬ literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program (CstrToNatRuntimeLayer.extend base)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation next clightTail none
        [FrameReady program (CstrToNatRuntimeLayer.extend base) targetLocals]) :
    LocatedRecursiveWith frame invariant program (CstrToNatRuntimeLayer.extend base)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      resultRelation (.let declaration next) clightTail none
      [FrameReady program (CstrToNatRuntimeLayer.extend base) targetLocals] :=
  introWith fun premises located held sourceTyped holds rootExtension preserved
      sourceExecution => by
    obtain ⟨baseline⟩ := held _ (List.mem_singleton.mpr rfl)
    exact
      FramedLocatedEntryRelation.cstrNaturalLetSimulation literalRefinement
        (programNatLiteralTargetCompatibilityAtDeclaration certified
          environment.directContext_eq rfl)
        stringGlobal stringAddress environment.namesNodup valueShape range objectType
        ⟨located, baseline⟩ (environment.cstrResolvedTarget header located) sourceTyped
        sourceExecution
        fun edge childTyped nextExecution =>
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
`cstrNaturalLet` with the string globals and their addresses derived from the containment of the
function's string table in the final string table of the certificate (`finalMember`). The string
globals come from `ErasedLetProgramEnvironment.literalStringGlobalAvailable`, and the addresses
from `ErasedLetProgramEnvironment.literalStringAddressAvailable` at the initial memory of the entry
premise `FrameReady`, since every identifier of the final table is a resolved name `__stringlit_N`
(`ToClight.lowerTranslationUnit_stringNames`).
-/
theorem cstrNaturalLetOfFinal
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
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (CstrToNatRuntimeLayer.extend base)) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        (CstrToNatRuntimeLayer.extend base) functionDeclaration directContext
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
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : ¬ literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program (CstrToNatRuntimeLayer.extend base)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation next clightTail none
        [FrameReady program (CstrToNatRuntimeLayer.extend base) targetLocals]) :
    LocatedRecursiveWith frame invariant program (CstrToNatRuntimeLayer.extend base)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      resultRelation (.let declaration next) clightTail none
      [FrameReady program (CstrToNatRuntimeLayer.extend base) targetLocals] :=
  introWith fun premises located held sourceTyped holds rootExtension preserved
      sourceExecution => by
    obtain ⟨baseline⟩ := held _ (List.mem_singleton.mpr rfl)
    have stringGlobal :
        LiteralStringGlobalAvailable program.input LP64ClightContext.context
          lowered.stringTable :=
      environment.literalStringGlobalAvailable finalMember
    exact
      (cstrNaturalLet environment header literalRefinement stringGlobal
          (environment.literalStringAddressAvailable stringGlobal baseline.initialized
            fun member =>
              ToClight.lowerTranslationUnit_stringNames certified.clight.lower_eq
                (finalMember _ member))
          valueShape range objectType preserves nextRecursive).elimWith
        premises located held sourceTyped holds rootExtension preserved sourceExecution


/--
`naturalLet` at the entry premise `FrameReady`: a `let` of a natural literal below
`UInt32.size` with an object-represented destination extends a recursive simulation of its
continuation at `FrameReady` to the `let` at `FrameReady`, at every root frame, invariant, result
relation and Clight tail. The call of `lean_unsigned_to_nat` preserves every existing block, and
the assignment writes only the destination local, so the complete-program frame of the entry is
kept at the continuation (as in `FramedLocatedEntryRelation.afterNaturalLet`).
-/
theorem naturalLetFramed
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
    {functionDeclaration : Decl .impure}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail none
        [FrameReady program runtime targetLocals]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail none
      [FrameReady program runtime targetLocals] :=
  introWith fun premises located held sourceTyped holds rootExtension preserved
      sourceExecution => by
    obtain ⟨baseline⟩ := held _ (List.mem_singleton.mpr rfl)
    exact
      LocatedEntryRelation.naturalLetSimulation environment literalHeader literalRefinement
        valueShape range objectType located sourceTyped sourceExecution
        fun edge valueStep childTyped nextExecution =>
          nextRecursive.elimWith premises edge.child
            (fun premise member => by
              rw [List.mem_singleton.mp member]
              exact
                ⟨(baseline.preserve edge.execution.targetExecution.callPreservation).assignLocal
                  edge.execution.targetExecution.destinationLookup
                  (by
                    simpa [ToClight.localExpr, edge.destination.generatedLocal.kind,
                      Clight.Expr.typeOf, clightModel] using
                        edge.execution.targetExecution.assignment.assignResult)⟩)
            childTyped (preserves.holds holds valueStep)
            (rootExtension.trans edge.execution.targetExecution.allocationExtension)
            ((preserved.existing premises
                edge.execution.targetExecution.callPreservation).assignLocation
              premises edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
            nextExecution

/--
**A `let` of every natural literal** with an object-represented destination, over the
`lean_cstr_to_nat` layer `CstrToNatRuntimeLayer.extend base` of every base interface, at the entry
premise `FrameReady`: it extends a recursive simulation of its continuation at `FrameReady` to the
`let`, at every root frame, invariant, result relation and Clight tail. A literal below
`UInt32.size` is the call of `lean_unsigned_to_nat` exposed by `literalHeader`
(`naturalLetFramed`). A larger one is the call of `lean_cstr_to_nat` on its decimal string global,
resolved from the external certificate `literalHeader.external` (`cstrNaturalLetOfFinal`), when the function's string table lies in the
final string table of the certificate (`finalMember`).
-/
theorem natLiteralLet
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
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (CstrToNatRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (CstrToNatRuntimeLayer.extend base)) → Prop}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        (CstrToNatRuntimeLayer.extend base) functionDeclaration directContext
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
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program (CstrToNatRuntimeLayer.extend base)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation next clightTail none
        [FrameReady program (CstrToNatRuntimeLayer.extend base) targetLocals]) :
    LocatedRecursiveWith frame invariant program (CstrToNatRuntimeLayer.extend base)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      resultRelation (.let declaration next) clightTail none
      [FrameReady program (CstrToNatRuntimeLayer.extend base) targetLocals] := by
  by_cases range : literal < UInt32.size
  · exact naturalLetFramed environment literalHeader literalRefinement valueShape range
      objectType preserves nextRecursive
  · exact cstrNaturalLetOfFinal environment literalHeader.external literalRefinement finalMember
      valueShape range objectType preserves nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
