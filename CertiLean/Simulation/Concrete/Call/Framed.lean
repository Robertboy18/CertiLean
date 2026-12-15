/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Cases.Switch
import CertiLean.Simulation.Concrete.Data.Box
import CertiLean.Simulation.Concrete.Data.Ctor

/-!
# Callee bodies that preserve the caller's blocks

A callee that allocates or calls runtime helpers does not write only its locals, so the frame of
its call cannot be read off the Clight body (`returnsPreservingBlocks_of_writesOnlyLocals`). Here
the frame is carried by the body simulation itself.

`FramedLocatedRecursive … reserved rootMemory … code` and `FramedLocatedRecursiveOn` are
`LocatedRecursiveWith` (`Simulation.Concrete.Recursive`) at the root frame
`⟨reserved, rootMemory, returnType⟩`. `FramedLocatedRecursive` is `LocatedRecursive` with more
premises and one more conclusion: when the `reserved` blocks are valid in `rootMemory`, avoided
by the root world (whose target frontier is at least that of `rootMemory`) and are not blocks of
the callee's locals, and the entry memory preserves the `reserved` blocks of `rootMemory`, then
so does the memory of every return state the simulation reaches, and every returned value has the
generated type `returnType` (`FramedResultRelation`). Every
world extending the root world avoids the `reserved` blocks (`BlockAllocation.Extends.avoids`).
The steps proved once for every frame are in the modules of the unframed steps, such as
`LocatedRecursiveWith.returnLocal` and `LocatedRecursiveWith.scalarLet` (StraightLine.lean).

* `boxLetFramedRecursive`: `let x := box y; next` calls the selected `lean_box*` helper, which
  preserves every block valid before the call, and assigns the destination local, on the states
  of an invariant that the `let` preserves.
* `referenceConstructorLetFramedRecursive`: `let x := ctor info arguments; next` allocates with
  `lean_alloc_ctor`, which preserves every block valid before the call, assigns the destination
  local and stores the fields into the new object block, which lies at the target frontier
  (`ConstructorClight1ReferenceConstructorPrefixOutcome.preservation`), on the states of an
  invariant that the `let` preserves.
* `framedScalarSwitchRecursive`: a `cases` on a `uint8_t` local by `switch` changes no memory
  before the selected arm.

The exact body certificate of a framed simulation at a located root is
`LocatedRoot.body_of_located` (Data/Root.lean) applied to the simulation.

`FramedLocatedRecursiveOn invariant` is `FramedLocatedRecursive` restricted to the source states
that satisfy `invariant` (one more premise, `invariant sourceState`); every framed simulation is
one (`FramedLocatedRecursive.on`), and one on the trivial invariant is a framed simulation
(`FramedLocatedRecursive.of_onTrue`). `LetPreserves invariant primitives
declaration` (Recursive.lean) states that a `let` keeps `invariant`; every `let` keeps the
trivial invariant (`letPreserves_true`).

The call step `LocatedRecursiveWith.callLet` (Call/Let.lean) runs the callee's `ClightCallRun` with
the caller's locals and the `reserved` blocks. `ClightCallRun.of_framedLocatedRecursive`
(Call/Callee.lean) consumes the framed simulation of a callee body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`FramedLocatedRecursive … reserved rootMemory returnType … code` holds when, if the `reserved`
blocks are valid in `rootMemory`, `rootAllocation` avoids them, the frontier of `rootMemory` is at most
the target frontier of `rootAllocation`, and no local of `targetLocals` has a `reserved` block, then
from every located world-indexed entry of `code` with a typed source state, a world that
`rootAllocation` extends and a memory that preserves the `reserved` blocks of `rootMemory`, every
source execution of `code` with result `sourceResult` has a recursive generated-body simulation
under `executionContinuation`. The result relation is the world-indexed result relation rooted at
`rootAllocation`, with every return memory preserving the `reserved` blocks of `rootMemory` and every
returned value of type `returnType` (`FramedResultRelation`), pinned to `sourceResult`. It is
`LocatedRecursiveWith` (`Simulation.Concrete.Recursive`) at the root frame
`⟨reserved, rootMemory, returnType⟩` with no invariant.
-/
abbrev FramedLocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (code : Code .impure) : Prop :=
  LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime primitives
    projectionIds directContext lowered functionContinuation executionContinuation targetLocals
    rootAllocation sourceJoins sourceResult
    (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
      (ResultRelation program runtime primitives
        projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
    code

/--
`FramedLocatedRecursiveOn invariant … code clightTail root` is `FramedLocatedRecursive … code` for
the source states that satisfy `invariant`, from located entries of `code` followed by the Clight
statements `clightTail` with lexical entries anchored at `root`: from the same premises and
`invariant sourceState`, every source execution of `code` with result `sourceResult` has the
recursive generated-body simulation followed by `clightTail`. The tail defaults to `[]` and the
root to `none` (unanchored entries). With `invariant := HeapInvariant shapes`
(`Simulation.Concrete.Heap`) the steps that read the heap shape of a local, such as the object
`cases` of `Body/ObjTag.lean`, take their premise from the invariant. It is
`LocatedRecursiveWith` (`Simulation.Concrete.Recursive`) at the root frame
`⟨reserved, rootMemory, returnType⟩` and the invariant `invariant`.
-/
abbrev FramedLocatedRecursiveOn
    (invariant : Runtime.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (code : Code .impure)
    (clightTail : List Clight.Statement := [])
    (root : Option LexicalRoot := none) : Prop :=
  LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program runtime
    primitives projectionIds directContext lowered functionContinuation executionContinuation
    targetLocals rootAllocation sourceJoins sourceResult
    (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
      (ResultRelation program runtime primitives
        projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
    code clightTail root

/-- A framed recursive simulation holds on the states of every invariant. -/
theorem FramedLocatedRecursive.on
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (invariant : Runtime.State → Prop)
    (recursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins sourceResult code) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult code :=
  fun reservedValid rootAvoids rootBelow localsUnreserved =>
    fun located typed _ extension frame execution =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located typed extension frame
        execution

/-- A framed recursive simulation on the states of the trivial invariant is a framed recursive
simulation. -/
theorem FramedLocatedRecursive.of_onTrue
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (recursive :
      FramedLocatedRecursiveOn (fun _ => True) program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult code) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult code :=
  fun reservedValid rootAvoids rootBelow localsUnreserved =>
    fun located typed extension frame execution =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located typed trivial
        extension frame execution

namespace LocatedEntryRelation

/--
A `let` of `box y`, for each of the seven scalar types the emitter boxes, extends a framed
recursive simulation of its continuation code on the states of `invariant`, which the `let`
preserves (`preserves`), to the `let`, under the same execution continuation, Clight tail
`clightTail` and lexical root `root`, for any runtime that includes the specialized-boxing layer. The step calls the selected `lean_box*` helper, which
preserves every block valid before the call, and assigns its result to the destination local,
whose block is not reserved. `scalarBoxHeader` gives the header certificate of the helper of
each boxed type, `checkedProgramInput` the checked program and `functionNames` the function's
emitted names; `boxingRefinement` states that every box step of the primitive set is a concrete
box step.
-/
theorem boxLetFramedRecursive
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult next
        clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.let declaration next) clightTail root := by
  have runtime_eq := ScalarBoxingRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals functionNames
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    allocation targetMemory sourceState located sourceTyped holds rootExtension rootFrame
    sourceExecution
  exact
    boxLetSimulation (certified := certified) scalarBoxHeader checkedProgramInput
      functionNames boxingRefinement littleEndian valueShape located sourceTyped
      sourceExecution fun execution _ childLocated childTyped nextExecution =>
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          childTyped (preserves _ _ _ holds execution.sourceEvaluation)
          (rootExtension.trans execution.targetExecution.allocationExtension)
          ((rootFrame.trans
              (execution.targetExecution.runtimeOutcome.preservation.preservesReservedBlocks
                fun block member => rootFrame.validBlock (reservedValid block member))).assignLocation
            (localsUnreserved execution.targetExecution.destinationLookup)
            execution.targetExecution.assignment)
          nextExecution

/-- The framed constructor step at the fixed runtime of the constructor edge, on the states of an
invariant that the `let` preserves. -/
private theorem referenceConstructorLetFramedRecursive_extend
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation reserved rootMemory returnType sourceJoins
        sourceResult next clightTail root) :
    FramedLocatedRecursiveOn invariant program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation reserved rootMemory returnType sourceJoins
        sourceResult
      (.let declaration next) clightTail root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped holds rootExtension rootFrame sourceExecution
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_constructor valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have childHolds := preserves _ _ _ holds valueStep
  obtain ⟨edge⟩ :=
    environment.referenceConstructorEdge setterHeader sourceTyped located
      valueShape reference valueStep notTail
  have constructorStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.ctor info arguments) evaluatedState value := by
    simpa only [valueShape] using valueStep
  rcases
      (EvalLet.constructor_iff
        (Runtime.model primitives) sourceState evaluatedState declaration.type
        info arguments value).mp constructorStep with
    ⟨sourceArguments, argumentsEvaluated, sourceAllocation⟩
  change
    Runtime.ConstructorAllocation info sourceArguments sourceState
      evaluatedState value at sourceAllocation
  replace sourceAllocation :=
    Runtime.ConstructorAllocation.allocate_of_reference reference sourceAllocation
  have arguments_eq : sourceArguments = edge.sourceArguments :=
    EvalArgs.values_eq argumentsEvaluated edge.argumentsEvaluated
  subst arguments_eq
  have evaluatedState_eq :
      evaluatedState =
        (sourceState.allocateConstructor info edge.sourceArguments).1 := by
    exact (congrArg Prod.fst sourceAllocation).symm
  have value_eq :
      value = (sourceState.allocateConstructor info edge.sourceArguments).2 := by
    exact (congrArg Prod.snd sourceAllocation).symm
  subst evaluatedState
  subst value
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectType : Direct.isObjectType declaration.type = true :=
    lexicalEntry.objectRepresentationsReady.letDecl_value
      |>.referenceConstructorResult valueShape reference
  have allocatedTyped :
      SourceStateTyped directContext
        (sourceState.allocateConstructor info edge.sourceArguments).1 :=
    sourceTyped.ofReads fun fvarId =>
      CertiLean.Runtime.State.read_allocateConstructor sourceState info
        edge.sourceArguments fvarId
  have childTyped :
      SourceStateTyped directContext
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2) :=
    allocatedTyped.writeEmitted edge.destination.localEmission
      edge.destination.typeEmission
      (GeneratedValueType.heap sourceState.next declaration.type
        (Direct.ofImpureType_of_isObjectType declaration.type objectType))
  have targetNext_eq : targetMemory.nextBlock = allocation.targetNext :=
    located.entry.invariant.state.runtime.targetNext_eq
  have older :
      ∀ block, reserved block →
        targetMemory.validBlock block ∧ block ≠ allocation.targetNext := by
    intro block member
    have valid := rootFrame.validBlock (reservedValid block member)
    refine ⟨valid, fun equal => ?_⟩
    unfold Memory.State.validBlock at valid
    rw [equal, ← targetNext_eq] at valid
    exact Nat.lt_irrefl _ valid
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved edge.outcome.finalCursor.memory :=
    rootFrame.trans (edge.outcome.preservation older localsUnreserved)
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child childTyped
      childHolds (rootExtension.trans edge.outcome.allocationExtension) childFrame nextExecution
  obtain ⟨statementPrefix⟩ :=
    edge.outcome.statementPrefix lowered.function executionContinuation
      (child.simulation.clightStatements ++ clightTail)
      (fun statements =>
        Clight.Statement.sourceSeq_append_ne_skip_of_right statements _
          (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child))
  have targetPrefix := statementPrefix.execution
  rw [← List.append_assoc] at targetPrefix
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      edge.outcome.emission statementPrefix.lowering valueStep
      child.simulation targetPrefix
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
A `let x := ctor info arguments` of a constructor with at least one field extends a framed
recursive simulation of its continuation code on the states of `invariant`, which the `let`
preserves (`preserves`), to the `let`, under the same execution continuation, Clight tail
`clightTail` and lexical root `root`, for any runtime that includes the constructor layer. The
step allocates the object with `lean_alloc_ctor`, which preserves every block valid before the
call, assigns it to the destination local, whose block is not reserved, and stores every object
argument with `lean_ctor_set` into the new object block, which lies at the target frontier and
so is not reserved. `checkedProgramInput`, `directContext_eq` and `functionNames` identify the
checked program, the function's compiler context and its emitted names, as in
`ReferenceConstructorProgramEnvironment`.
-/
theorem referenceConstructorLetFramedRecursive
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
          returnType
        sourceJoins sourceResult next clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType
      sourceJoins sourceResult (.let declaration next) clightTail root := by
  have runtime_eq := ConstructorRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  exact
    referenceConstructorLetFramedRecursive_extend
      (certified := certified)
      ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader
      valueShape reference preserves nextRecursive

/--
A `cases` on a `uint8_t` local that takes the general switch route has a framed
recursive simulation when every alternative emits no join points and has a framed recursive
simulation under every execution continuation with the same call continuation. The switch
evaluates the local and selects an arm without changing memory.
-/
theorem framedScalarSwitchRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (route : caseAlternativesUseSwitch alternatives = true)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (joinPoints :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints directContext alternative.getCode = .ok [])
    (arms :
      ∀ alternative ∈ alternatives,
        ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          FramedLocatedRecursive program runtime primitives projectionIds directContext
            lowered functionContinuation armContinuation targetLocals rootAllocation
            reserved rootMemory returnType sourceJoins sourceResult alternative.getCode) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType
      sourceJoins sourceResult (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped rootExtension rootFrame sourceExecution
  exact
    scalarSwitchSimulation
      (functionEntry := Clight1FunctionEntry program runtime)
      (executionContinuation := executionContinuation)
      located route discriminantLookup uint8 sourceTyped sourceExecution
      (by
        intro armLoweringState armContinuation armTail tag armCode selection
          armJoins armLocated armExecution armReturn
        obtain ⟨alternative, membership, code_eq⟩ := selectAlt?_mem selection
        subst code_eq
        have armTail_eq : armTail = [] := by
          obtain ⟨surfaceJoins, initialState, finalState, emission, lowering⟩ := armJoins
          have surfaceJoins_eq : surfaceJoins = [] :=
            Except.ok.inj (emission.symm.trans (joinPoints alternative membership))
          subst surfaceJoins_eq
          rw [ToClight.lowerStatements] at lowering
          exact
            (congrArg Prod.fst
              (Except.ok.inj
                (show Except.ok ([], initialState) = _ from lowering))).symm
        subst armTail_eq
        rw [← armReturn]
        exact
          arms alternative membership armContinuation armReturn reservedValid rootAvoids
            rootBelow localsUnreserved armLocated sourceTyped rootExtension rootFrame
            armExecution)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
