/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Basic
import LeanCodegen.Simulation.Induction
import LeanCodegen.Simulation.Lexical.Entry
import LeanCodegen.Simulation.Refinement

/-!
# Entry relations and source typing

The relations that hold at every recursive program point of a generated function. After
`notScalar_of_objectType`, which links object-pointer types to
`isScalarForExplicitBoxing`, `EntryInvariant` gathers the concrete facts kept
at each recursive entry: the state relation, the lexical certificate, writable by-value
locals, the generated-local entry, current-parameter placement and partial-application
readiness. `RootRuntimeInvariant` and `RootEntryInvariant` are the
root forms, and `EntryRelation` and `RootEntryRelation` add checked emission and
lowering of the current block, with transport across lowering prefixes and persistent
reference-count operations.

The module continues with the semantic assembly of generated code over
`EmittedCodeLowering` (`generated`, `assembly`, `childEntry`) and
`SourceTypingProvider`, the dynamic source typing of generated-C execution.
-/

namespace LeanCodegen.EmitC.ExplicitBoxingObjectReadiness

open Lean

open Lean.Compiler.LCNF

open LeanCodegen

open LeanCodegen.Runtime

/-- A type classified as an object pointer is non-scalar for explicit boxing. -/
theorem notScalar_of_objectType
    {type : Expr}
    (objectType : Direct.isObjectType type = true) :
    isScalarForExplicitBoxing type = false := by
  -- Over `isObjectType`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
  unfold Direct.isObjectType at objectType
  supported_cases at objectType <;> first | rfl | cases objectType

end LeanCodegen.EmitC.ExplicitBoxingObjectReadiness

namespace LeanCodegen

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

namespace EmitC.Simulation

open LeanCodegen.EmitC.RuntimeRefinement

namespace RuntimeRefinement

variable
  {primitives : Runtime.Primitives}
  {model : ClightSemantics.Model}
  {clightContext : ToClight.Context}

/--
The concrete facts retained at every recursive entry.

The writable-local field is initialized by the exact generated function entry
and preserved by every generated scalar assignment.
-/
structure EntryInvariant
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure) : Prop where
  state :
    refinement.StateRelation sourceState targetMemory
  targetLocalsMatch :
    targetLocals =
      refinement.jumpRuntime.toJumpRuntimeRefinement.TargetLocals
  lexicalEntry :
    Nonempty
      (LexicalEntry
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        loweringState targetLocals targetTemps targetMemory sourceJoins
        sourceState code)
  storesAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model targetLocals targetMemory
  localEntry :
    JumpLocalEntry model clightContext directContext
      function loweringState targetLocals
  currentParameterLocals :
    FunctionParameterLocalBoundary directContext clightContext
      function loweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)
  partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.Environment
      directContext clightContext function sourceJoins code

namespace EntryInvariant

/--
Transport a recursive entry across checked lowering that may add declarations
but preserves every local lookup that existed at the incoming state.
-/
theorem afterLowering
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {initialCode finalCode : Code .impure}
    (entry :
      EntryInvariant refinement directContext function
        initialLoweringState targetLocals targetTemps targetMemory
        sourceJoins sourceState initialCode)
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals = some binding →
          ToClight.findLocal? name finalLoweringState.locals = some binding)
    (finalAgreement :
      finalLoweringState.SourceIdentifiersAgree clightContext)
    (lexicalEntry :
      Nonempty
        (LexicalEntry
          refinement.jumpRuntime.toJumpRuntimeRefinement directContext
          finalLoweringState targetLocals targetTemps targetMemory sourceJoins
          sourceState finalCode))
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment
        directContext clightContext function sourceJoins finalCode) :
    EntryInvariant refinement directContext function
      finalLoweringState targetLocals targetTemps targetMemory sourceJoins
      sourceState finalCode where
  state := entry.state
  targetLocalsMatch := entry.targetLocalsMatch
  lexicalEntry := lexicalEntry
  storesAvailable := entry.storesAvailable
  localEntry :=
    entry.localEntry.rebaseLoweringStateWithAgreement finalAgreement
  currentParameterLocals :=
    entry.currentParameterLocals.rebaseLoweringState preservesLocal
  partialApplicationLocalsReady := partialApplicationLocalsReady

end EntryInvariant

/--
The runtime and allocation resources supplied at the complete-program root.

Current-function parameter placement is omitted deliberately: it is a fact
about the generated function and is attached by root assembly from the exact
emitter occurrence.
-/
structure RootRuntimeInvariant
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure) : Prop where
  state :
    refinement.StateRelation sourceState targetMemory
  targetLocalsMatch :
    targetLocals =
      refinement.jumpRuntime.toJumpRuntimeRefinement.TargetLocals
  lexicalResources :
    Nonempty
      (LexicalEntry.Resources
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        loweringState targetLocals targetTemps targetMemory sourceJoins
        sourceState code)
  storesAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model targetLocals targetMemory
  localEntry :
    JumpLocalEntry model clightContext directContext
      function loweringState targetLocals

/--
The complete root invariant after exact generated current-parameter placement
has been attached.
-/
structure RootEntryInvariant
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure) : Prop where
  state :
    refinement.StateRelation sourceState targetMemory
  targetLocalsMatch :
    targetLocals =
      refinement.jumpRuntime.toJumpRuntimeRefinement.TargetLocals
  lexicalResources :
    Nonempty
      (LexicalEntry.Resources
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        loweringState targetLocals targetTemps targetMemory sourceJoins
        sourceState code)
  storesAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model targetLocals targetMemory
  localEntry :
    JumpLocalEntry model clightContext directContext
      function loweringState targetLocals
  currentParameterLocals :
    FunctionParameterLocalBoundary directContext clightContext
      function loweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)

/--
The recursive entry relation retains both the shared state/local
invariant and checked emission and Clight lowering of the exact
current block.
-/
def EntryRelation
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function) :
    RecursiveEntryRelation (Runtime.model primitives) model :=
  fun loweringState _ targetLocals targetTemps targetMemory sourceJoins sourceState
      code _ _ =>
    EntryInvariant refinement directContext function loweringState
        targetLocals targetTemps targetMemory sourceJoins sourceState code ∧
      CheckedBasicBlockLowering directContext clightContext loweringState code ∧
      DeclaredLocals directContext clightContext loweringState code

section EntryProjections

/-! The projections of `EntryRelation`, at every refinement, context, entry state and result. -/

variable
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (entry :
      refinement.EntryRelation directContext function loweringState continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState code
        sourceResult clightTail)

include entry

/--
At a recursive entry, the source state and the target memory are related by the state relation of
the refinement (`refinement.StateRelation`).
-/
theorem EntryRelation.state :
    refinement.StateRelation sourceState targetMemory :=
  EntryInvariant.state entry.1

/-- Recover the exact lexical certificate carried by a recursive entry. -/
theorem EntryRelation.lexicalEntry :
    Nonempty
      (LexicalEntry
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        loweringState targetLocals targetTemps targetMemory sourceJoins
        sourceState code) :=
  entry.1.lexicalEntry

/-- Every generated by-value local is writable at a recursive entry. -/
theorem EntryRelation.storesAvailable :
    ClightSemantics.ByValueLocalStoreAvailable
      model targetLocals targetMemory :=
  EntryInvariant.storesAvailable entry.1

/-- The actual recursive Clight locals realize every generated local. -/
theorem EntryRelation.localEntry :
    JumpLocalEntry model clightContext directContext
      function loweringState targetLocals :=
  EntryInvariant.localEntry entry.1

/-- Recover the complete generated-local provider at a recursive entry. -/
theorem EntryRelation.declaredLocals :
    DeclaredLocals directContext clightContext loweringState code :=
  entry.2.2

end EntryProjections

/--
The concrete persistent-increment constructor discharges its recursive entry
transport without an additional simulation assumption.
-/
theorem EntryRelation.persistentIncrement
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState childState : Runtime.State}
    {objectId : Lean.FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {sourceValue : Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (step :
      (Runtime.model primitives).increment sourceValue count check true
        sourceState childState)
    (entry :
      refinement.EntryRelation directContext function loweringState continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.inc objectId count check true next) sourceResult clightTail) :
    refinement.EntryRelation directContext function loweringState continuation
      targetLocals targetTemps targetMemory sourceJoins childState next
      sourceResult clightTail := by
  have state_eq :=
    Runtime.model_persistent_increment_state_eq primitives step
  subst childState
  rcases entry.1.lexicalEntry with ⟨lexicalEntry⟩
  let transition :
      CodeReadinessTransition directContext
        (.inc objectId count check true next) next :=
    CodeReadinessTransition.incrementNext
  exact
    ⟨{
      state := entry.1.state
      targetLocalsMatch := entry.1.targetLocalsMatch
      lexicalEntry :=
        ⟨lexicalEntry.withReadiness
          (transition.source lexicalEntry.ready)
          (transition.cNames lexicalEntry.cNamesReady)
          (transition.joinResolution
            lexicalEntry.joinResolutionReady)
          (transition.jumpTypes lexicalEntry.jumpTypesReady)
          (transition.selfCalls lexicalEntry.selfCallsReady)
          (transition.partialApplications
            lexicalEntry.partialApplicationsReady)
          (transition.objectRepresentations
            lexicalEntry.objectRepresentationsReady)⟩
      storesAvailable := entry.1.storesAvailable
      localEntry := entry.1.localEntry
      currentParameterLocals := entry.1.currentParameterLocals
      partialApplicationLocalsReady :=
        entry.1.partialApplicationLocalsReady.mapCurrent
          transition.partialApplicationLocals
    }, entry.2.1.persistentIncrement,
      DeclaredLocals.incrementNext entry.declaredLocals⟩

/--
The named persistent-decrement contract discharges the corresponding silent
recursive entry transport.
-/
theorem EntryRelation.persistentDecrement
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState childState : Runtime.State}
    {objectId : Lean.FVarId}
    {count : Nat}
    {check : Bool}
    {knownObjects : Option Nat}
    {next : Code .impure}
    {sourceValue : Runtime.Value}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (step :
      (Runtime.model primitives).decrement sourceValue count check true
        knownObjects sourceState childState)
    (entry :
      refinement.EntryRelation directContext function loweringState continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        (.dec objectId count check true knownObjects next) sourceResult
        clightTail) :
    refinement.EntryRelation directContext function loweringState continuation
      targetLocals targetTemps targetMemory sourceJoins childState next
      sourceResult clightTail := by
  have state_eq :=
    refinement.persistentDecrement.state_eq step
  subst childState
  rcases entry.1.lexicalEntry with ⟨lexicalEntry⟩
  let transition :
      CodeReadinessTransition directContext
        (.dec objectId count check true knownObjects next) next :=
    CodeReadinessTransition.decrementNext
  exact
    ⟨{
      state := entry.1.state
      targetLocalsMatch := entry.1.targetLocalsMatch
      lexicalEntry :=
        ⟨lexicalEntry.withReadiness
          (transition.source lexicalEntry.ready)
          (transition.cNames lexicalEntry.cNamesReady)
          (transition.joinResolution
            lexicalEntry.joinResolutionReady)
          (transition.jumpTypes lexicalEntry.jumpTypesReady)
          (transition.selfCalls lexicalEntry.selfCallsReady)
          (transition.partialApplications
            lexicalEntry.partialApplicationsReady)
          (transition.objectRepresentations
            lexicalEntry.objectRepresentationsReady)⟩
      storesAvailable := entry.1.storesAvailable
      localEntry := entry.1.localEntry
      currentParameterLocals := entry.1.currentParameterLocals
      partialApplicationLocalsReady :=
        entry.1.partialApplicationLocalsReady.mapCurrent
          transition.partialApplicationLocals
    }, entry.2.1.persistentDecrement,
      DeclaredLocals.decrementNext entry.declaredLocals⟩

end RuntimeRefinement

end EmitC.Simulation

end LeanCodegen

/-!
### Semantic assembly of generated code

This module layers semantic simulation and recursive-entry transport over the
compiler-only `EmittedCodeLowering` certificate defined in
`CodeDecomposition`.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

namespace EmittedCodeLowering

/--
Attach the exact declaration and nested-join fragments to a recursively
verified basic block.
-/
def generated
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {bodyInitialState bodyFinalState : ToClight.State}
    {clightBody : Clight.Statement}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceResult : ExecResult rt}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        bodyInitialState bodyFinalState clightBody)
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        lowering.basicInitialState functionEntry function continuation
        targetLocals targetTemps targetMemory sourceJoins sourceState
        code sourceResult lowering.clightJoins} :
    GeneratedCodeBodySimulation simulation := by
  have simulationEmission := simulation.emission
  rw [lowering.basicEmission] at simulationEmission
  have surfaceStatementsEqual :
      lowering.surfaceBasic = simulation.surfaceStatements :=
    Except.ok.inj simulationEmission
  have simulationLowering := simulation.lowering
  rw [← surfaceStatementsEqual, lowering.basicLowering] at simulationLowering
  have loweringResultEqual :=
    Except.ok.inj simulationLowering
  have finalStateEqual :
      lowering.basicFinalState = simulation.finalLoweringState :=
    congrArg Prod.snd loweringResultEqual
  have joinsLowering :
      (ToClight.lowerStatements clightContext
        lowering.surfaceJoins).run simulation.finalLoweringState =
        .ok (lowering.clightJoins, lowering.joinsFinalState) := by
    rw [← finalStateEqual]
    exact lowering.joinsLowering
  exact
    GeneratedCodeBodySimulation.ofComponents simulation
      lowering.surfaceDeclarations lowering.surfaceJoins
      lowering.clightDeclarations lowering.declarationsEmission
      lowering.declarationsLowering lowering.joinsEmission
      joinsLowering

/--
Attach an exact emitted-code decomposition to the recursive simulation selected
at its basic-block state.
-/
def assembly
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {bodyInitialState bodyFinalState : ToClight.State}
    {clightBody : Clight.Statement}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceResult : ExecResult rt}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        bodyInitialState bodyFinalState clightBody)
    (recursive :
      RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext clightContext lowering.basicInitialState functionEntry
        lowered.function continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult lowering.clightJoins)
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (bodyInitialState_eq :
      bodyInitialState = emitted.bodyInitialLoweringState) :
    BodyAssembly resultRelation directContext clightContext functionEntry
      lowered continuation targetLocals targetTemps targetMemory sourceJoins
      sourceState code sourceResult lowering.basicInitialState
      lowering.clightJoins recursive emitted := by
  let generated :=
    lowering.generated (simulation := recursive.simulation)
  exact {
    bodyInitialLoweringState := generated.bodyInitialLoweringState
    joinsFinalLoweringState := generated.joinsFinalLoweringState
    surfaceDeclarations := generated.surfaceDeclarations
    surfaceJoins := generated.surfaceJoins
    clightDeclarations := generated.clightDeclarations
    declarationsEmission := generated.declarationsEmission
    declarationsLowering := generated.declarationsLowering
    joinsEmission := generated.joinsEmission
    joinsLowering := generated.joinsLowering
    bodyInitialLoweringState_eq := bodyInitialState_eq
  }

/--
Transport the recursive entry through the exact generated
declaration prefix to the beginning of the selected basic block.
-/
theorem childEntry
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {bodyInitialState bodyFinalState : ToClight.State}
    {clightBody : Clight.Statement}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        bodyInitialState bodyFinalState clightBody)
    (entry :
      RuntimeRefinement.EntryInvariant
        refinement directContext function
        bodyInitialState targetLocals targetTemps targetMemory sourceJoins
        sourceState code) :
    refinement.EntryRelation directContext function
      lowering.basicInitialState continuation targetLocals targetTemps
      targetMemory sourceJoins sourceState code sourceResult
      lowering.clightJoins := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  exact
    ⟨RuntimeRefinement.EntryInvariant.afterLowering entry
        (fun {name binding} initialLookup =>
          ToClight.lowerStatements_preservesLocal clightContext
            lowering.surfaceDeclarations bodyInitialState
            lowering.clightDeclarations lowering.basicInitialState
            name binding lowering.declarationsLowering initialLookup)
        (ToClight.lowerStatements_preservesSourceIdentifiers clightContext
          lowering.surfaceDeclarations bodyInitialState
          lowering.clightDeclarations lowering.basicInitialState
          entry.localEntry.loweringIdentifiers
          lowering.declarationsLowering)
        ⟨lexicalEntry.afterLowering
          (fun {name binding} initialLookup =>
            ToClight.lowerStatements_preservesLocal clightContext
              lowering.surfaceDeclarations bodyInitialState
              lowering.clightDeclarations lowering.basicInitialState
              name binding lowering.declarationsLowering initialLookup)⟩
        entry.partialApplicationLocalsReady,
      lowering.checkedBasic,
      DeclaredLocals.ofLowering lowering⟩

end EmittedCodeLowering

end LeanCodegen.EmitC.Simulation

/-!
### Entries located in the generated C function

The runtime relation records the source/target state invariant and
checked lowering of the current basic block. This module strengthens that
relation with a compositional occurrence of the exact lowered block inside the
complete generated Clight function.

The lookup continuation is existential because it describes the statement's
syntactic location for CompCert label search. It need not equal the execution
continuation carried by `RecursiveEntryRelation`.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

end LeanCodegen.EmitC.Simulation
/-!
### Dynamic source typing for generated-C execution

The explicit-boxing proof relates each live source local to its checked source
type. Case dispatch uses that relation for one discriminant. Constructor and
reuse execution use the same relation structurally over every evaluated
object argument.

Keeping this certificate independent of either operation makes the source
typing boundary explicit and prevents runtime allocation laws from assuming
facts already established by the checked compiler pipeline.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

/--
Dynamic compatibility between a source local's value and its checked type.

The explicit-boxing correctness theorem supplies this provider for the
generated function state. The shared value relation remains broad
enough to contain both object and unboxed scalar locals.
-/
structure SourceTypingProvider
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (directContext : Direct.Context)
    (refinement :
      RuntimeRefinement primitives model clightContext) : Prop where
  compatible :
    ∀ {sourceState : Runtime.State}
      {targetMemory : model.Memory}
      {localId : FVarId}
      {sourceValue : Runtime.Value}
      {sourceType : Expr},
      refinement.StateRelation sourceState targetMemory →
      (Runtime.model primitives).read sourceState localId =
        some sourceValue →
      directContext.localType localId = some sourceType →
      sourceValue.CaseTypeCompatible sourceType

namespace SourceTypingProvider

/-- An object-classified source local contains an object runtime value. -/
theorem objectValue
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    (provider :
      SourceTypingProvider directContext refinement)
    {sourceState : Runtime.State}
    {targetMemory : model.Memory}
    {localId : FVarId}
    {sourceValue : Runtime.Value}
    {sourceType : Expr}
    (state :
      refinement.StateRelation sourceState targetMemory)
    (read :
      (Runtime.model primitives).read sourceState localId =
        some sourceValue)
    (directType :
      directContext.localType localId = some sourceType)
    (objectType :
      Direct.isObjectType sourceType = true) :
    sourceValue.IsObject :=
  (provider.compatible state read directType).isObject_of_nonScalar
    (ExplicitBoxingObjectReadiness.notScalar_of_objectType objectType)

/--
Evaluating a checked object-argument list produces only object runtime values.

Erased arguments evaluate to the tagged erased value. Captured arguments use
the exact source read and type lookup carried by the two input certificates.
-/
theorem allObjectValues_of_evalArgs
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {refinement :
      RuntimeRefinement primitives model clightContext}
    (provider :
      SourceTypingProvider directContext refinement)
    {sourceState : Runtime.State}
    {targetMemory : model.Memory}
    {arguments : List (Arg .impure)}
    {sourceArguments : List Runtime.Value}
    (state :
      refinement.StateRelation sourceState targetMemory)
    (ready :
      ObjectRepresentationReadiness.ObjectArgumentsReady
        directContext arguments)
    (evaluation :
      EvalArgs (Runtime.model primitives) sourceState arguments
        sourceArguments) :
    Runtime.allObjectValues sourceArguments :=
  match ready, evaluation with
  | .nil, .nil => by
      intro value membership
      nomatch membership
  | .erased readyTail, .cons .erased evaluationTail => by
      intro value membership
      rcases List.mem_cons.mp membership with rfl | membership
      · change Runtime.Value.IsObject Runtime.Value.erased
        trivial
      · exact
          provider.allObjectValues_of_evalArgs state readyTail
            evaluationTail value membership
  | .fvar typeLookup objectType readyTail,
      .cons (.fvar read) evaluationTail => by
      intro value membership
      rcases List.mem_cons.mp membership with rfl | membership
      · exact provider.objectValue state read typeLookup objectType
      · exact
          provider.allObjectValues_of_evalArgs state readyTail
            evaluationTail value membership

end SourceTypingProvider

end LeanCodegen.EmitC.Simulation
