/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Leaf
import LeanCodegen.Simulation.Root
import LeanCodegen.Simulation.Entry.Params

/-!
# Concrete root assembly

Entering a generated function on the concrete model: declaration-free lowering, the
root invariant and relation, root assembly, and the closed bodies whose only
statement is a `return`.
-/

/-!
## Declaration-free lowering

When the declaration pass emits no automatic variables, lowering
that empty prefix leaves the generated body's initial state unchanged. This
small compiler fact is used by terminal return bodies.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace DeclarationFreeLowering

/-- A declaration-free generated block starts in the emitted initial state. -/
theorem basicInitialState_eq
    {directContext : Direct.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBodies : List Clight.Statement}
    (singleton :
      SingletonEmittedCodeLowering directContext
        LP64ClightContext.context code surfaceBody initialState finalState
        clightBodies)
    (declarationsEmpty :
      Direct.declareVariables directContext code = .ok []) :
    singleton.lowering.basicInitialState = initialState := by
  have declarations_eq :
      singleton.lowering.surfaceDeclarations = [] := by
    apply Except.ok.inj
    exact
      singleton.lowering.declarationsEmission.symm.trans declarationsEmpty
  have lowering := singleton.lowering.declarationsLowering
  rw [declarations_eq] at lowering
  have emptyLowering :
      (ToClight.lowerStatements LP64ClightContext.context []).run
          initialState =
        .ok ([], initialState) := by
    rw [ToClight.lowerStatements]
    rfl
  have outputs_eq :=
    Except.ok.inj (emptyLowering.symm.trans lowering)
  exact (congrArg Prod.snd outputs_eq).symm

end DeclarationFreeLowering

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Root world-indexed invariants

Complete-program function entry supplies runtime and lexical resources before
whole-code readiness and exact current-parameter placement are selected from
the emitted declaration. This module separates those two stages and constructs
the ordinary recursive world invariant once both are available.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
Runtime and allocation resources available at the generated-function root.
Current-parameter placement and whole-code readiness are attached separately.
-/
structure AllocationRootRuntimeInvariant
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Prop where
  state :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation sourceState targetMemory
  lexicalResources :
    Nonempty
      (AllocationLexicalEntry.Resources program runtime directContext
        function.returnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
  localEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function loweringState
      targetLocals

/--
Root runtime resources after exact generated current-parameter placement has
been attached.
-/
structure AllocationRootEntryInvariant
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Prop where
  state :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation sourceState targetMemory
  lexicalResources :
    Nonempty
      (AllocationLexicalEntry.Resources program runtime directContext
        function.returnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
  localEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function loweringState
      targetLocals
  currentParameterLocals :
    FunctionParameterLocalBoundary directContext
      LP64ClightContext.context function loweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)

namespace AllocationRootEntryInvariant

/-- Attach exact generated current-parameter placement to root runtime facts. -/
theorem ofRuntimeInvariant
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (runtimeEntry :
      AllocationRootRuntimeInvariant program runtime projectionIds
        directContext function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
    (currentParameterLocals :
      FunctionParameterLocalBoundary directContext
        LP64ClightContext.context function loweringState
        (directContext.currentParameters.toList.filter
          fun parameter => !parameter.type.isVoid)) :
    AllocationRootEntryInvariant program runtime projectionIds
      directContext function loweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState code root where
  state := runtimeEntry.state
  lexicalResources := runtimeEntry.lexicalResources
  localEntry := runtimeEntry.localEntry
  currentParameterLocals := currentParameterLocals

/--
Attach whole-code readiness selected from the exact emitted declaration and
construct the ordinary recursive world invariant.
-/
theorem withStaticReadiness
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationRootEntryInvariant program runtime projectionIds
        directContext function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
    (cNamesReady :
      NameReadiness.CodeCNamesReady directContext code)
    (joinResolutionReady :
      Nonempty
        (JoinResolutionReadiness.CodeReady directContext code))
    (jumpTypesReady :
      Readiness.CodeJumpTypesReady directContext code)
    (selfCallsReady :
      Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        code)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          (clightModel program runtime) directContext
          LP64ClightContext.context code))
    (objectRepresentationsReady :
      ObjectRepresentationReadiness.CodeReady directContext code)
    (scalarBoxingReady :
      ScalarBoxingReadiness.CodeReady code)
    (returnsReady :
      ReturnReadiness directContext function.returnType code)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext
        LP64ClightContext.context function sourceJoins code) :
    AllocationEntryInvariant program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code root := by
  rcases entry.lexicalResources with ⟨resources⟩
  exact {
    state := entry.state
    lexicalEntry :=
      ⟨resources.withStaticReadiness cNamesReady joinResolutionReady
        jumpTypesReady selfCallsReady partialApplicationsReady
        objectRepresentationsReady scalarBoxingReady⟩
    localEntry := entry.localEntry
    currentParameterLocals := entry.currentParameterLocals
    returnsReady := returnsReady
    partialApplicationLocalsReady := partialApplicationLocalsReady
  }

/--
Transport the static-free root invariant through checked lowering that
preserves existing generated-local lookups.
-/
theorem afterLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationRootEntryInvariant program runtime projectionIds
        directContext function initialLoweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState code root)
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals = some binding →
          ToClight.findLocal? name finalLoweringState.locals = some binding)
    (finalAgreement :
      finalLoweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (lexicalResources :
      Nonempty
        (AllocationLexicalEntry.Resources program runtime directContext
          function.returnType finalLoweringState targetLocals targetTemps allocation
          targetMemory sourceJoins sourceState code root)) :
    AllocationRootEntryInvariant program runtime projectionIds
      directContext function finalLoweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState code root where
  state := entry.state
  lexicalResources := lexicalResources
  localEntry :=
    entry.localEntry.rebaseLoweringStateWithAgreement finalAgreement
  currentParameterLocals :=
    entry.currentParameterLocals.rebaseLoweringState preservesLocal

end AllocationRootEntryInvariant

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Root world-indexed relations

This module transports a static-free root invariant through the exact
automatic-declaration prefix of an emitted body. Whole-code
readiness selected from the declaration occurrence then upgrades the result to
the ordinary recursive world relation used by instruction edges.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
The complete root relation after declaration-prefix lowering but before
whole-code occurrence readiness has been attached.
-/
structure RootEntryRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Prop where
  invariant :
    AllocationRootEntryInvariant program runtime projectionIds
      directContext function loweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState code root
  checkedLowering :
    CheckedBasicBlockLowering directContext LP64ClightContext.context
      loweringState code
  declaredLocals :
    DeclaredLocals directContext LP64ClightContext.context
      loweringState code

namespace RootEntryRelation

/--
Attach occurrence-selected whole-code readiness and obtain the ordinary
recursive relation.
-/
theorem toEntryRelation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      RootEntryRelation program runtime projectionIds
        directContext function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
    (cNamesReady :
      NameReadiness.CodeCNamesReady directContext code)
    (joinResolutionReady :
      Nonempty
        (JoinResolutionReadiness.CodeReady directContext code))
    (jumpTypesReady :
      Readiness.CodeJumpTypesReady directContext code)
    (selfCallsReady :
      Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        code)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          (clightModel program runtime) directContext
          LP64ClightContext.context code))
    (objectRepresentationsReady :
      ObjectRepresentationReadiness.CodeReady directContext code)
    (scalarBoxingReady :
      ScalarBoxingReadiness.CodeReady code)
    (returnsReady :
      ReturnReadiness directContext function.returnType code)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext
        LP64ClightContext.context function sourceJoins code) :
    AllocationEntryRelation program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code root where
  invariant :=
    entry.invariant.withStaticReadiness cNamesReady joinResolutionReady
      jumpTypesReady selfCallsReady partialApplicationsReady
      objectRepresentationsReady scalarBoxingReady returnsReady
      partialApplicationLocalsReady
  checkedLowering := entry.checkedLowering
  declaredLocals := entry.declaredLocals

/--
Transport a root invariant through the exact generated declaration prefix to
the beginning of its selected basic block.
-/
theorem ofEmittedCodeLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {code : Code .impure}
    {root : Option LexicalRoot}
    {surfaceBody : Surface.Statement}
    {bodyInitialState bodyFinalState : ToClight.State}
    {clightBody : Clight.Statement}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    (lowering :
      EmittedCodeLowering directContext LP64ClightContext.context code
        surfaceBody bodyInitialState bodyFinalState clightBody)
    (entry :
      AllocationRootEntryInvariant program runtime projectionIds
        directContext function bodyInitialState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root) :
    RootEntryRelation program runtime projectionIds
      directContext function lowering.basicInitialState targetLocals
      targetTemps allocation targetMemory sourceJoins sourceState code root := by
  rcases entry.lexicalResources with ⟨resources⟩
  let preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name bodyInitialState.locals = some binding →
          ToClight.findLocal? name lowering.basicInitialState.locals =
            some binding :=
    fun {name binding} initialLookup =>
      ToClight.lowerStatements_preservesLocal LP64ClightContext.context
        lowering.surfaceDeclarations bodyInitialState
        lowering.clightDeclarations lowering.basicInitialState name binding
        lowering.declarationsLowering initialLookup
  exact {
    invariant :=
      entry.afterLowering preservesLocal
        (ToClight.lowerStatements_preservesSourceIdentifiers
          LP64ClightContext.context lowering.surfaceDeclarations
          bodyInitialState lowering.clightDeclarations
          lowering.basicInitialState entry.localEntry.loweringIdentifiers
          lowering.declarationsLowering)
        ⟨resources.afterLowering preservesLocal⟩
    checkedLowering := lowering.checkedBasic
    declaredLocals := DeclaredLocals.ofLowering lowering
  }

end RootEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Root assembly for world-indexed execution

This module enters the exact generated `_start` body with a `BlockAllocation`
relation. It derives the automatic-declaration prefix, current-parameter
placement, nested-join tail, and generated-code region from the real emitted
function, then attaches whole-code readiness to produce the located recursive
entry consumed by concrete instruction edges.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

universe u

/-- The selected singleton lowering and its exact located world entry. -/
structure LocatedRoot
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (outerMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation)
    (root : Option LexicalRoot := none) : Type where
  singleton :
    SingletonEmittedCodeLowering directContext LP64ClightContext.context code
      emitted.body emitted.bodyInitialLoweringState
      emitted.bodyFinalLoweringState emitted.bodyStatements
  located :
    LocatedEntryRelation program runtime projectionIds
      directContext lowered.function lowered.stringTable continuation
      singleton.lowering.basicInitialState entryLocals entryTemps allocation
      outerMemory sourceJoins sourceState code singleton.lowering.clightJoins root

/-- Runtime resources available at the exact start of an emitted body. -/
structure RootEnvironment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation)
    (entryResources : Memory.State → Sort u)
    (root : Option LexicalRoot := none) : Prop where
  entryInvariant :
    ∀ (outerMemory : Memory.State),
      entryResources outerMemory →
        AllocationRootRuntimeInvariant program runtime projectionIds
          directContext lowered.function emitted.bodyInitialLoweringState
          entryLocals entryTemps allocation outerMemory sourceJoins sourceState code root

namespace RootEnvironment

/--
Construct the exact located root entry for one emitted function.
-/
theorem toLocatedEntry
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {entryResources : Memory.State → Sort u}
    (environment :
      RootEnvironment program runtime projectionIds
        directContext lowered continuation entryLocals entryTemps allocation
        sourceJoins sourceState code emitted entryResources root)
    {outerMemory : Memory.State}
    (resources : entryResources outerMemory)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    (context_eq :
      directContext = {
        baseContext with
        currentFunction := declaration.name
        currentParameters := declaration.params
      })
    (functionInfo :
      Direct.requireFunction baseContext declaration.name = .ok info)
    (active :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (value :
      declaration.value = .code code)
    (functionEmission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some emitted.definition))
    (parametersReady :
      NameReadiness.JoinParametersResolverReady directContext
        declaration.params.toList)
    (boxedParametersReady :
      NameReadiness.BoxedEntryParametersReady baseContext declaration)
    (labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique directContext code)
    (sourceIdentifiersInjective :
      LP64ClightContext.context.SourceIdentifiersInjective)
    (cNamesReady :
      NameReadiness.CodeCNamesReady directContext code)
    (joinResolutionReady :
      Nonempty
        (JoinResolutionReadiness.CodeReady directContext code))
    (jumpTypesReady :
      Readiness.CodeJumpTypesReady directContext code)
    (selfCallsReady :
      Readiness.CodeSelfCallsReady
        directContext.currentFunction directContext.currentParameters.toList
        code)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady
          (clightModel program runtime) directContext
          LP64ClightContext.context code))
    (objectRepresentationsReady :
      ObjectRepresentationReadiness.CodeReady directContext code)
    (scalarBoxingReady :
      ScalarBoxingReadiness.CodeReady code)
    (returnTypesReady :
      ReturnTypeReadiness.CodeReady directContext declaration.type code)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext
        LP64ClightContext.context lowered.function sourceJoins code) :
    Nonempty
      (LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted root) := by
  rcases
      SingletonEmittedCodeLowering.ofLowering
        emitted.bodyEmission emitted.bodyLowering with
    ⟨singleton⟩
  let lowering := singleton.lowering
  let currentParameterLocals :=
    EmittedFunctionStartPlacement.currentFunctionParameterLocals
      emitted ⟨context_eq, functionInfo, active, value, functionEmission⟩
      parametersReady boxedParametersReady
  let rootEntry :=
    AllocationRootEntryInvariant.ofRuntimeInvariant
      (environment.entryInvariant outerMemory resources)
      currentParameterLocals
  let rootRelation :=
    RootEntryRelation.ofEmittedCodeLowering lowering rootEntry
  have sourceResult :
      Direct.ofImpureType declaration.type =
        .ok emitted.definition.result :=
    emitFunctionDefinition_result functionInfo active value functionEmission
  have targetResult :
      ToClight.ofType LP64ClightContext.context emitted.definition.result =
        .ok lowered.function.returnType :=
    emitted.functionReturnType
  let returnsReady :
      ReturnReadiness directContext
        lowered.function.returnType code :=
    ⟨declaration.type,
      ⟨emitted.definition.result, sourceResult, targetResult⟩,
      returnTypesReady⟩
  let recursiveEntry :=
    rootRelation.toEntryRelation cNamesReady joinResolutionReady
      jumpTypesReady selfCallsReady partialApplicationsReady
      objectRepresentationsReady scalarBoxingReady returnsReady
      partialApplicationLocalsReady
  let rootRegion :=
    singleton.rootRegion emitted context_eq functionInfo active value
      functionEmission labelsUnique sourceIdentifiersInjective
  exact
    ⟨{
      singleton := singleton
      located := {
        entry := recursiveEntry
        codeRegion := ⟨⟨continuation.callContinuation, rootRegion⟩⟩
      }
    }⟩

end RootEnvironment

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Root assembly for an exact world-indexed return

A terminal return has neither an automatic-declaration prefix nor a nested
join-point suffix. Its recursive basic-block state is therefore the exact
initial state of the emitted body. This module connects the
concrete return leaf to the actual emitted-function placement and exposes the
public exact-body certificate.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace LocatedRoot

/--
Attach an exact concrete return leaf to its emitted body root.
-/
theorem returnBodyResources
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    {emitted :
      EmittedFunctionStartPlacement directContext (.return fvarId)
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState (.return fvarId) emitted)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceRead : sourceState.read fvarId = some sourceValue) :
    Nonempty
      (ReturnBodyResources
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        root.singleton.lowering.basicInitialState functionEntry lowered
        continuation entryLocals entryTemps outerMemory sourceJoins sourceState
        fvarId sourceValue emitted) := by
  rcases
      root.located.entry.returnLeafResources sourceTyped rootExtension
        sourceRead with
    ⟨leaf⟩
  exact
    ⟨{
      leaf := leaf
      bodyInitialLoweringState_eq :=
        DeclarationFreeLowering.basicInitialState_eq
          root.singleton (by
            simp [Direct.declareVariables, Pure.pure, Except.pure])
    }⟩

/--
The actual emitted body exactly simulates one source return.
-/
theorem returnBodyCertificate
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    {emitted :
      EmittedFunctionStartPlacement directContext (.return fvarId)
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState (.return fvarId) emitted)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceRead : sourceState.read fvarId = some sourceValue) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context functionEntry lowered
        continuation entryLocals entryTemps outerMemory sourceJoins sourceState
        (.return fvarId) (.returned sourceValue sourceState) emitted) := by
  rcases
      root.returnBodyResources sourceTyped rootExtension sourceRead with
    ⟨resources⟩
  exact ⟨resources.toBodyCertificate⟩

end LocatedRoot

end LeanCodegen.CompCert.V318.Concrete.Runtime
