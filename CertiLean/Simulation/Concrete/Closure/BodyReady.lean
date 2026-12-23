/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ApplicationLet
import CertiLean.Simulation.Concrete.Closure.OwnedSteps
import CertiLean.Simulation.Concrete.Closure.Projection
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Simulation.Concrete.Closure.Unbox
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Runtime.Contract.RouteLine

/-!
# Certified bodies that apply closures

The body validator `CalleeBodyReadyAt` (`Body/Ready.lean`) has no node for a closure application
`let x := f y₁ … yₙ`, and its counted simulation (`CalleeBodyReadyWith.countedReturnRecursive`) does
not relate the closure blocks that the C rules of `lean_apply_n` read. This module extends the
validator by such applications in front of a certified body, with the closure blocks in the entry
premises (`ClosureCountedRecursive`, `Closure/ApplicationLet.lean`):

* `ClosureApplicationFunctionNames.fixedGeneratedNameSeparation`: every fixed `lean_apply_N` is
  separated from the generated local-name families, so no emitted function declares it;
* `ClosureCallsRefine program runtime projectionIds P closures code calls`: `CallsRefineWith` at
  the counted call runs from the callers whose memory holds the closure blocks of the source heap
  (at `code`) to the counts after the return, for the functions that `closures` maps, and
  `ClosureCallsRefine.of_none` for the map that maps no name; `ClosureCallsRefineTo … after calls`:
  the same runs to the states of `after` after the return (at `after := True`, `ClosureCallsRefine`);
* `ClosureBodyReadyOn … callee paps closures code`: `code` is a sequence of saturating closure
  applications `let x := f y₁ … yₙ` at the fixed arities `1 ≤ n ≤ 16` of the header (`apply`), with
  a `lean_object*` result and arguments of `lean_object*` type, variable or erased, and of `let`s of
  natural literals below `UInt32.size` with an object-represented destination (`natural`), of boxes
  `let x := box y` of the seven scalar types the emitter boxes (`box`), of constructors with at
  least one field (`constructor`), of scalar stores `sset` (`scalarSet`) and of nonpersistent
  increments `inc x n c false` (`increment`) and of field projections `let y := x.i` with an
  object-represented destination at the projection identifiers of the generated-main inline header
  (`projection`) and of `let`s of an erased value or a constructor without fields, which lower to
  `lean_box(index)` (`boxedScalar`), followed by a body certified by
  `CalleeBodyReadyAt … counted []`, for either value of `counted` (`counted`), or by a `cases` block
  on a `UInt8` discriminant that the emitter lowers to a C `if`, whose arms emit no join point and
  are certified by `ClosureBodyReadyOn` (`scalarIf`), or by a partial application
  `let x := pap f ys` of a function `f` in `paps` (`pap`), and of scalar unboxes
  `let y := unbox x` at `UInt8`, `UInt16` or `UInt32` (`unbox`), which read the boxed `Bool` an
  application returns before a branch on it, and of `let`s of unboxed scalar literals
  (`scalarLiteral`), or by a call `let y := g ys` of a function `g` that `closures` maps followed
  by a body certified by `CalleeBodyReadyAt … counted []` (`call`);
* `ClosureLeafReady primitives code`: `code` passes the setter check at `calls = false`
  (`Runtime.setsGuarded false [] [] code`) and the steps of `primitives` other than calls and
  closure applications keep counted objects counted; `ClosureBodyReady … code` is
  `ClosureBodyReadyOn … code` with `ClosureLeafReady primitives code`, and
  `Source.Model.closurePrims_keepsCountedSteps` gives the second part at the primitives of every
  closure claim;
* `EmbeddedClosureHeapRelation.transportAssign`: the closure blocks stay related across a call
  that preserves every existing block and an assignment to a local block;
* `LocatedEntryRelation.closureNaturalLetRecursiveWith`: the step of such a natural literal at
  further entry premises `extra` (`ClosureCountedRecursiveWith`) that survive a block-preserving
  call and a local assignment (`KeepsLetAssign`), with the closure blocks carried across the call
  of `lean_unsigned_to_nat` and the assignment; `closureNaturalLetRecursive` is its case at
  `extra := []`;
* the step of such a `lean_box(index)` is `LocatedEntryRelation.countedBoxedScalarLetRecursiveWith`
  (`Heap/CountedLetSteps.lean`) at the closure heap relation, carried across the call of `lean_box`
  and the assignment by `EmbeddedClosureHeapRelation.transportAssign`;
* `Runtime.BoxEvaluation.closure_lookup`: a box adds no closure object;
* `LocatedEntryRelation.closureBoxLetRecursive`: the step of such a box, with the closure blocks
  carried across the call of the `lean_box*` helper and the assignment;
* `Runtime.State.allocateConstructor_closure_lookup`: a constructor allocation adds no closure
  object; `ClosureBlockRelation.transportAt`: a closure block stays related through a world
  extension and a memory transition that keeps the block and does not lower the frontier;
* `LocatedEntryRelation.closureConstructorLetRecursive`: the step of a constructor with at least
  one field, with the closure blocks carried across the constructor step;
* `LocatedEntryRelation.closureScalarLiteralLetRecursiveWith`: the step of an unboxed scalar
  literal at further entry premises `extra` with the same law, with the closure blocks carried
  across the assignment; `closureScalarLiteralLetRecursive` is its case at `extra := []`;
* the step of such a store is `ScalarSetters.countedScalarSetRecursiveWith`
  (`Heap/CountedLetSteps.lean`) at the closure heap relation, which every such store keeps
  (`EmbeddedClosureHeapRelation.keepsReplaceStore`, `.keepsPreserveTarget`);
* the step of such an increment is `LocatedEntryRelation.countedIncRecursiveWith_zero`
  (`Heap/Run.lean`) at the closure heap relation, which every increment keeps
  (`EmbeddedClosureHeapRelation.keepsIncrementZero`);
* `EmbeddedClosureHeapRelation.replaceObject`: the closure blocks stay related across the
  replacement of a heap object by a constructor object at a memory that keeps every other block,
  the effect of a tag update or an object store;
* the step of such a projection is `LocatedEntryRelation.closureProjectionLetRecursive`
  (`Closure/Projection.lean`);
* the step of such a `cases` block is `LocatedEntryRelation.scalarIfSimulation`
  (`Cases/If.lean`): the dispatch keeps the world, the memory and the source state, so the counts
  and the closure blocks carry over into the selected arm;
* the step of such a partial application is `LocatedEntryRelation.countedPapLetRecursiveWith`
  (`Heap/CountedPap.lean`) at the closure heap relation, which the closure allocation keeps
  (`PapLetRun.closureRelation`) when `code f` points to the block of the emitted function of `f`;
* the step of such a call is `LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering`
  (`Heap/CallLet.lean`) with the closure heap relation before the call and no premise after it,
  the run of the callee from `ClosureCallsRefine`;
* `ClosureBodyReady.closureCountedRecursive`: such a body has a `ClosureCountedRecursive`
  simulation at headroom 0 and the fact `True`, to the counted result relation framed by the
  `reserved` blocks, when the closed calls are counted runs at headroom 0
  (`CountedCallsRefine … 0 R`), the calls of the functions of `closures` are such call runs from
  the callers that hold the closure blocks (`ClosureCallsRefine … closures code R`; vacuous at the
  map that maps no name), every source application refines the external call of `lean_apply_n`
  (`CountedApplicationsRefine … 0`) with an object result, and `code f` points to the block of
  the emitted function of every `f` in `paps` (`codePointers`; vacuous at `paps = []`);
* `ClosureBodyReady.closureCountedRecursiveOn`: the same simulation to every result relation that
  the tails reach, a counted tail from the closure blocks (`tail`) and the body after a call from
  a predicate `after` with the laws of `TieKeeps` (`callTail`), when the calls of the functions of
  `closures` return to `after` (`ClosureCallsRefineTo … closures code after R`);
  `closureCountedRecursive` is its instance at `after := True`; both follow from
  `ClosureBodyReadyOn.guardedRecursive` at the leaf `ClosureLeafReady` of `ClosureBodyReady`;
* `ClosureBodyReady.closureCountedCallRunTo`: the body of a generated callee certified by
  `ClosureBodyReady` is a `CountedClightCallRunAboveTo` of the callee's Clight function from
  headroom 0 to headroom 0 from the callers that hold the closure blocks (the run that
  `ClosureCallsRefine` asks), and `ClosureCountedCallRun.of_aboveTo` makes it a
  `ClosureCountedCallRun` at headroom 0.

The applications are the steps `LocatedEntryRelation.countedClosureApplicationLetRecursive`, whose
target and argument setups are resolved from the function entry
(`Closure.applicationTarget_of_function_entry`; the setup is empty for variable arguments and boxes
the zero object for erased ones, `AllocationRemainingFVarReads.callArgumentsSetups`); the tail is
`CalleeBodyReadyWith.countedReturnRecursive` at headroom 0, weakened by
`CountedLocatedRecursiveWith.closureCountedRecursive`. All results hold for every program, runtime
and callee and are operational refinement statements (claim level (1)).
-/

namespace CertiLean.EmitC.ClosureApplicationFunctionNames

open CertiLean.CompCert.V318
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeFunctionNames

/-- Every fixed `lean_apply_N` is separated from every generated local-name family. -/
theorem fixedGeneratedNameSeparation (context : ToClight.Context)
    (arity : ClosureApplicationHeaderClight.FixedArity) :
    GeneratedFunctionNameSeparation
      (ClosureApplicationHeaderClight.fixedSpec context arity).name :=
  generatedNameSeparation _ (by
    simp [ClosureApplicationHeaderClight.fixedSpec, RuntimeHeaderClight.closureApplySmallSpec])

end CertiLean.EmitC.ClosureApplicationFunctionNames

namespace CertiLean.Runtime.BoxEvaluation

/--
A box adds no closure object: every closure object of the heap after a box evaluation is in the
heap before it. A tagged box keeps the state; an allocating box adds one object whose payload is a
constructor (`HeapObject.initialBoxedScalar`).
-/
theorem closure_lookup {byteOrder type input state state' result address object function arity
    fixedArgs}
    (box : CertiLean.Runtime.BoxEvaluation byteOrder type input state state' result)
    (lookup : state'.heap address = some object)
    (payload : object.payload = .closure function arity fixedArgs) :
    state.heap address = some object := by
  cases box with
  | uint8 | uint16 | uint32 => exact lookup
  | uint64 | usize | float | float32 =>
      by_cases same : address = state.next
      · subst same
        rw [CertiLean.Runtime.State.allocate_lookup] at lookup
        cases lookup
        simp [CertiLean.Runtime.HeapObject.initialBoxedScalar] at payload
      · rwa [CertiLean.Runtime.State.allocate_preserves_lookup state _ address same] at lookup

end CertiLean.Runtime.BoxEvaluation

namespace CertiLean.Runtime.State

/--
A constructor allocation adds no closure object: every closure object of the heap after
`state.allocateConstructor info objectFields` is in `state.heap` (the new object's payload is a
constructor, `HeapObject.initialConstructor`).
-/
theorem allocateConstructor_closure_lookup {state : State} {info objectFields address object
    function arity fixedArgs}
    (lookup : (state.allocateConstructor info objectFields).1.heap address = some object)
    (payload : object.payload = .closure function arity fixedArgs) :
    state.heap address = some object := by
  by_cases same : address = state.next
  · subst same
    rw [allocateConstructor_lookup] at lookup
    cases lookup
    simp [HeapObject.initialConstructor] at payload
  · rwa [allocateConstructor, allocate_preserves_lookup state _ address same] at lookup

end CertiLean.Runtime.State

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
The closure heap relation survives a world extension and a memory transition that preserves every
existing block, for a heap whose objects lie below the earlier source frontier, followed by an
assignment to the block of a local (`destinationLookup`) of a generated frame whose final state
relation (`finalRelation`) embeds no heap object into a local block.
-/
theorem EmbeddedClosureHeapRelation.transportAssign
    {sourceNext : SourceAddress} {earlierTargetNext : Block}
    {earlier : BlockEmbedding sourceNext earlierTargetNext} {later : BlockAllocation}
    {code : Name → Value} {source : CertiLean.Runtime.State} {fvarId : FVarId}
    {written : CertiLean.Runtime.Value} {ids : ProjectionHeaderClight.Identifiers}
    {stateComposites composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {identifier : Clight.Ident}
    {earlierMemory callMemory finalMemory : Memory.State}
    {type localType block offset bitfield value}
    (relation : EmbeddedClosureHeapRelation earlier code source.heap earlierMemory)
    (heapBelow :
      ∀ address object, source.heap address = some object → address < sourceNext)
    (extension : earlier.Extends later.embedding)
    (preservation : earlierMemory.PreservesExistingBlocks callMemory)
    (assignment :
      Memory.assignLocation composites type callMemory block offset bitfield value =
        some finalMemory)
    (destinationLookup : locals identifier = some (block, localType))
    (finalRelation :
      GeneratedFunctionStateRelation ids stateComposites locals later
        (source.write fvarId written) finalMemory) :
    EmbeddedClosureHeapRelation later.embedding code source.heap finalMemory :=
  (relation.transport heapBelow extension preservation).ofAgreesAt
    (Memory.nextBlock_assignLocation assignment)
    (fun address object lookup =>
      Memory.assignLocation_agreesAt_of_ne
        (fun same =>
          finalRelation.runtime.avoidsReserved address
            (finalRelation.runtime.heapAddressBelow (object := object)
              (by rw [CertiLean.Runtime.State.write_heap]; exact lookup))
            ⟨_, _, by rw [same]; exact destinationLookup⟩)
        assignment)

namespace ClosureBlockRelation

/--
A closure block stays related through a world extension and a memory transition that keeps the
block and does not lower the frontier (`PreservesReservedBlocks` at the block).
-/
theorem transportAt
    {sourceNext laterSourceNext : SourceAddress} {earlierTargetNext laterTargetNext : Block}
    {earlier : BlockEmbedding sourceNext earlierTargetNext}
    {later : BlockEmbedding laterSourceNext laterTargetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {earlierMemory laterMemory : Memory.State} {block : Block}
    (relation :
      ClosureBlockRelation earlier code header function arity fixedArgs earlierMemory block)
    (extension : earlier.Extends later)
    (frame :
      earlierMemory.PreservesReservedBlocks (fun candidate => candidate = block) laterMemory) :
    ClosureBlockRelation later code header function arity fixedArgs laterMemory block where
  validBlock := Nat.lt_of_lt_of_le relation.validBlock frame.frontierMonotone
  rcRead := by
    obtain ⟨rc, read, encodes⟩ := relation.rcRead
    exact ⟨rc, ((frame.agrees block rfl).load .int32 0).symm.trans read, encodes⟩
  headerWordRead := ((frame.agrees block rfl).load .int32 4).symm.trans relation.headerWordRead
  functionRead := ((frame.agrees block rfl).load .int64 8).symm.trans relation.functionRead
  arityRead := ((frame.agrees block rfl).load .int16Unsigned 16).symm.trans relation.arityRead
  fixedCountRead :=
    ((frame.agrees block rfl).load .int16Unsigned 18).symm.trans relation.fixedCountRead
  fixedArgumentRead := by
    intro index sourceValue field
    obtain ⟨targetValue, represented, read⟩ :=
      relation.fixedArgumentRead index sourceValue field
    exact ⟨targetValue, represented.transport extension,
      ((frame.agrees block rfl).load .int64 (closureArgumentOffset index)).symm.trans read⟩
  sizeWord := ((frame.agrees block rfl).load .int64 (-8)).symm.trans relation.sizeWord
  freeable :=
    ((frame.agrees block rfl).rangePermission .current (-8) _ .freeable).symm.trans
      relation.freeable

end ClosureBlockRelation

namespace LocatedEntryRelation

section ClosureLetEdges

open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.GeneratedMain

variable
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
  {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (Runtime.model primitives)}
  {resultRelation :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}

section ClosureNaturalLetRecursiveWith

variable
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
    {code : Name → Value}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}

include environment literalHeader literalRefinement declaration next literal valueShape range
    objectType code headroom fact nextFact

/--
**A natural literal in front of closure applications, at further entry premises.**
`countedNaturalLetRecursiveWith` (`Heap/CountedLetSteps.lean`) at the bundle
`ClosureHeapAnd code extra` (`ClosureCountedRecursiveWith.iff_bundled`): a `let` of a natural
literal below `UInt32.size` with an object-represented destination, followed by a body with a
closure simulation at the fact `nextFact` and the further entry premises `extra`
(`ClosureCountedRecursiveWith`), has one at every fact `fact` whose every evaluation of the `let`,
followed by the write of `x`, reaches a state with `nextFact` (`transport`), and at the same
premises, when every member of `extra` survives a `let` run as a call that preserves every existing
block and the assignment of a local block (`letAssigns`, `KeepsLetAssign`). The closure blocks
carry over: the call of `lean_unsigned_to_nat` preserves every existing block
(`EmbeddedClosureHeapRelation.transport`) and the assignment to the destination local changes no
block of a source object, since the embedding avoids the local blocks
(`EmbeddedClosureHeapRelation.transportAssign`).
-/
theorem closureNaturalLetRecursiveWith
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact extra next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra (.let declaration next) :=
  ClosureCountedRecursiveWith.iff_bundled.mpr <|
    countedNaturalLetRecursiveWith environment literalHeader literalRefinement valueShape range
      objectType (extra := ClosureHeapAnd code extra) transport
      (fun located edge held =>
        ⟨by
          show EmbeddedClosureHeapRelation _ code _ _
          rw [CertiLean.Runtime.State.write_heap]
          exact
            held.1.transportAssign
              (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.assignment.assignResult
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.finalRelation,
          fun premise member =>
            letAssigns premise member located.entry.invariant.state.runtime
              edge.execution.targetExecution.finalRelation.runtime
              (CertiLean.Runtime.State.write_heap _ _ _)
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult (held.2 premise member)⟩)
      (ClosureCountedRecursiveWith.iff_bundled.mp nextRecursive)

/--
**A natural literal in front of closure applications.** `countedNaturalLetRecursiveWith`
(`Heap/CountedLetSteps.lean`) at the further entry premise of `ClosureCountedRecursive`: a `let` of a
natural literal below `UInt32.size` with an object-represented destination, followed by a body
with a `ClosureCountedRecursive` simulation at the fact `nextFact`, has one at every fact `fact`
whose every evaluation of the `let`, followed by the write of `x`, reaches a state with
`nextFact` (`transport`). The closure blocks carry over: the call of `lean_unsigned_to_nat`
preserves every existing block (`EmbeddedClosureHeapRelation.transport`) and the assignment to
the destination local changes no block of a source object, since the embedding avoids the local
blocks (`EmbeddedClosureHeapRelation.transportAssign`). It is `closureNaturalLetRecursiveWith` at
`extra := []`.
-/
theorem closureNaturalLetRecursive
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact (.let declaration next) :=
  closureNaturalLetRecursiveWith environment literalHeader literalRefinement valueShape range
    objectType transport (fun _ => nofun) nextRecursive

end ClosureNaturalLetRecursiveWith

section ClosureBoxLetRecursive

variable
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

include includes scalarBoxHeader checkedProgramInput functionNames boxingRefinement littleEndian
    declaration next sourceType valueId valueShape

/--
**A box in front of closure applications.** `countedBoxLetRecursiveWith` (`Heap/CountedSet.lean`)
at the further entry premise of `ClosureCountedRecursive`: a `let x := box y`, for each of the
seven scalar types the emitter boxes, followed by a body with a `ClosureCountedRecursive`
simulation at the fact `nextFact`, has one at every fact `fact` whose every evaluation of the
`let`, followed by the write of `x`, reaches a state with `nextFact` (`transport`), for any runtime
that includes the specialized-boxing layer, when the boxed object has room for increments by
`headroom` (`room`). The closure blocks carry over: a box adds no closure object
(`Runtime.BoxEvaluation.closure_lookup`), the call of the `lean_box*` helper preserves every
existing block (`EmbeddedClosureHeapRelation.transport`) and the assignment to the destination
local changes no block of a source object (`EmbeddedClosureHeapRelation.ofAgreesAt`).
-/
theorem closureBoxLetRecursive
    {code : Name → Value}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (room : 1 + headroom < 2 ^ 31)
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact (.let declaration next) :=
  countedBoxLetRecursiveWith (certified := certified) includes scalarBoxHeader
    checkedProgramInput functionNames boxingRefinement littleEndian valueShape room transport
    (extra := fun allocation sourceState targetMemory =>
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
    (fun located execution (closures : EmbeddedClosureHeapRelation _ code _ _) => by
      show EmbeddedClosureHeapRelation _ code _ _
      intro address object function arity fixedArgs lookup payload
      have old := CertiLean.Runtime.BoxEvaluation.closure_lookup execution.concreteEvaluation
        (by rw [← CertiLean.Runtime.State.write_heap]; exact lookup) payload
      exact
        ((closures.transport
            (fun _ _ found => located.entry.invariant.state.runtime.heapAddressBelow found)
            execution.targetExecution.runtimeOutcome.allocationExtension
            execution.targetExecution.runtimeOutcome.preservation)
          address object function arity fixedArgs old payload).ofAgreesAt
          (Memory.nextBlock_assignLocation execution.targetExecution.assignment)
          (Memory.assignLocation_agreesAt_of_ne
            (fun same =>
              execution.targetExecution.finalRelation.runtime.avoidsReserved address
                (execution.targetExecution.finalRelation.runtime.heapAddressBelow
                  (object := object) lookup)
                ⟨_, _, by
                  rw [same]
                  exact execution.targetExecution.destinationLookup⟩)
            execution.targetExecution.assignment))
    nextRecursive

/--
**A tagged box in front of closure applications, at further entry premises.**
`countedBoxLetRecursiveWith` (`Heap/CountedSet.lean`) at the bundle `ClosureHeapAnd code extra`
(`ClosureCountedRecursiveWith.iff_bundled`): a `let x := box y` of a `UInt8`, `UInt16` or `UInt32`
(`taggedBoxType?`, `tagged`), which keeps the source state and gives a tagged word
(`Runtime.taggedBoxLet_unnamed`), followed by a body with a closure simulation at the fact
`nextFact` and the further entry premises `extra` (`ClosureCountedRecursiveWith`), has one at every
fact `fact` whose every evaluation of the `let`, followed by the write of `x`, reaches a state with
`nextFact` (`transport`), and at the same premises, for any runtime that includes the
specialized-boxing layer, when the boxed object has room for increments by `headroom` (`room`) and
every member of `extra` survives a `let` run as a call that preserves every existing block and the
assignment of a local block (`letAssigns`, `KeepsLetAssign`). The closure blocks carry over the
helper call and the assignment at the unchanged heap
(`EmbeddedClosureHeapRelation.transportAssign`).
-/
theorem closureTaggedBoxLetRecursiveWith
    (tagged : taggedBoxType? sourceType = true)
    {code : Name → Value}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (room : 1 + headroom < 2 ^ 31)
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact extra next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra (.let declaration next) :=
  ClosureCountedRecursiveWith.iff_bundled.mpr <|
    countedBoxLetRecursiveWith (certified := certified) includes scalarBoxHeader
      checkedProgramInput functionNames boxingRefinement littleEndian valueShape room transport
      (extra := ClosureHeapAnd code extra)
      (fun located execution held => by
        have evaluation := execution.sourceEvaluation
        rw [valueShape] at evaluation
        obtain ⟨same, -⟩ :=
          CertiLean.Runtime.taggedBoxLet_unnamed boxingRefinement tagged evaluation
        subst same
        refine ⟨?_, fun premise member =>
          letAssigns premise member located.entry.invariant.state.runtime
            execution.targetExecution.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _)
            execution.targetExecution.runtimeOutcome.allocationExtension
            execution.targetExecution.runtimeOutcome.preservation
            execution.targetExecution.destinationLookup execution.targetExecution.assignment
            (held.2 premise member)⟩
        show EmbeddedClosureHeapRelation _ code _ _
        rw [CertiLean.Runtime.State.write_heap]
        exact
          held.1.transportAssign
            (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
            execution.targetExecution.runtimeOutcome.allocationExtension
            execution.targetExecution.runtimeOutcome.preservation
            execution.targetExecution.assignment execution.targetExecution.destinationLookup
            execution.targetExecution.finalRelation)
      (ClosureCountedRecursiveWith.iff_bundled.mp nextRecursive)

end ClosureBoxLetRecursive

/--
**A constructor in front of closure applications.**
`countedReferenceConstructorLetRecursiveWith` (`Heap/CountedSet.lean`) at the further entry premise
of `ClosureCountedRecursive`: a `let x := ctor info arguments` of a constructor with at least one
field, followed by a body with a `ClosureCountedRecursive` simulation at the fact `nextFact`, has
one at every fact `fact` whose every evaluation of the `let`, followed by the write of `x`, reaches
a state with `nextFact` (`transport`), for any runtime that includes the constructor layer, when
the new object has room for increments by `headroom` (`room`). The closure blocks carry over: a
constructor allocation adds no closure object
(`Runtime.State.allocateConstructor_closure_lookup`), and the constructor step keeps the block of
every earlier source object and does not lower the frontier (`ClosureBlockRelation.transportAt`).
-/
theorem closureConstructorLetRecursive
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
    {code : Name → Value}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (room : 1 + headroom < 2 ^ 31)
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact (.let declaration next) :=
  countedReferenceConstructorLetRecursiveWith (certified := certified) includes
    checkedProgramInput directContext_eq functionNames setterHeader valueShape reference room
    (fun holds _ evaluation => transport holds evaluation)
    (extra := fun allocation sourceState targetMemory =>
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
    (fun allocated extension frames _ (closures : EmbeddedClosureHeapRelation _ code _ _) => by
      show EmbeddedClosureHeapRelation _ code _ _
      intro address object function arity fixedArgs lookup payload
      have old := CertiLean.Runtime.State.allocateConstructor_closure_lookup
        (by rw [allocated]; exact lookup) payload
      obtain ⟨below, frame⟩ := frames address object old
      rw [BlockEmbedding.Extends.toBlock_eq extension below]
      exact (closures address object function arity fixedArgs old payload).transportAt extension
        frame)
    nextRecursive

/--
**A scalar literal in front of closure applications, at further entry premises.**
`scalarLiteralLetSimulation` (`StraightLine.lean`) at the entry premises of
`ClosureCountedRecursiveWith`: a `let` of an unboxed scalar literal (`UInt8`, `UInt16`, `UInt32`,
`UInt64` or `USize`), followed by a body with a closure simulation at the fact `nextFact` and the
further entry premises `extra`, has one at every fact `fact` whose every evaluation of the `let`,
followed by the write of `x`, reaches a state with `nextFact` (`transport`), and at the same
premises, when every member of `extra` survives a `let` run as a call that preserves every existing
block and the assignment of a local block (`letAssigns`, `KeepsLetAssign`, here at the call that
changes nothing). The source step keeps the heap and the target step assigns the literal to the
destination local, whose block holds no heap object, in the same world: the counts carry over
(`CountsReady.assignLocation`) and so do the closure blocks
(`EmbeddedClosureHeapRelation.transportAssign` at the identity extension and transition).
-/
theorem closureScalarLiteralLetRecursiveWith
    (environment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    {code : Name → Value}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact extra next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  have counts : CountsReady headroom allocation sourceState targetMemory :=
    held _ (List.mem_cons.mpr (.inl rfl))
  have holds : fact sourceState :=
    held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  have closures :
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory :=
    held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))
  intro sourceTyped rootExtension rootFrame sourceExecution
  exact scalarLiteralLetSimulation environment literalRefinement valueShape scalarLiteral located
    sourceTyped sourceExecution
    fun edge valueStep childTyped nextExecution =>
      withEntryPremises_iff.mp
        (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child)
        (fun premise member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact counts.assignLocation (by rw [CertiLean.Runtime.State.write_heap])
              edge.execution.targetExecution.finalRelation.runtime
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment
          rcases List.mem_cons.mp member with rfl | member
          · exact transport holds valueStep
          rcases List.mem_cons.mp member with rfl | member
          · show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact closures.transportAssign
              (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
              (BlockAllocation.Extends.refl allocation)
              (Memory.State.PreservesExistingBlocks.refl targetMemory)
              edge.execution.targetExecution.assignment
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.finalRelation
          · exact letAssigns premise member located.entry.invariant.state.runtime
              edge.execution.targetExecution.finalRelation.runtime
              (CertiLean.Runtime.State.write_heap _ _ _)
              (BlockAllocation.Extends.refl allocation)
              (Memory.State.PreservesExistingBlocks.refl targetMemory)
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment
              (held premise (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
                (List.mem_cons.mpr (.inr member))))))))
        childTyped rootExtension
        (rootFrame.assignLocation
          (localsUnreserved edge.execution.targetExecution.destinationLookup)
          edge.execution.targetExecution.assignment)
        nextExecution

/--
**A scalar literal in front of closure applications.** `scalarLiteralLetSimulation`
(`StraightLine.lean`) at the entry premises of `ClosureCountedRecursive`: a `let` of an unboxed
scalar literal (`UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`), followed by a body with a
`ClosureCountedRecursive` simulation at the fact `nextFact`, has one at every fact `fact` whose
every evaluation of the `let`, followed by the write of `x`, reaches a state with `nextFact`
(`transport`). The source step keeps the heap and the target step assigns the literal to the
destination local, whose block holds no heap object, in the same world: the counts carry over
(`CountsReady.assignLocation`) and so do the closure blocks
(`EmbeddedClosureHeapRelation.transportAssign` at the identity extension and transition). It is
`closureScalarLiteralLetRecursiveWith` at `extra := []`.
-/
theorem closureScalarLiteralLetRecursive
    (environment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    {code : Name → Value}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact (.let declaration next) :=
  closureScalarLiteralLetRecursiveWith environment literalRefinement valueShape scalarLiteral
    transport (fun _ => nofun) nextRecursive

end ClosureLetEdges

end LocatedEntryRelation

/--
The closure heap relation survives the replacement of a heap object by a constructor object at a
memory that keeps every block but the object's own (`PreservesReservedBlocks`), for every code map:
the replacement is no closure, and the block of every other object differs from the object's.
A tag update and an object store make such replacements, through their external calls
(`GeneratedFunctionStateRelation.exists_setTagCall`, `.exists_objectSetCall`).
-/
theorem EmbeddedClosureHeapRelation.replaceObject
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {code : Name → Value} {source : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (constructor :
      ∃ objectFields usizeFields scalarBytes,
        replacement.payload = .constructor objectFields usizeFields scalarBytes)
    (others :
      memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
        laterMemory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    EmbeddedClosureHeapRelation allocation.embedding code
      (source.replaceObject address replacement).heap laterMemory := by
  obtain ⟨_, _, _, replacementPayload⟩ := constructor
  intro candidate candidateObject function arity fixedArgs candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    rw [replacementPayload] at payload
    cases payload
  · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
      ↓reduceIte] at candidateLookup
    exact (closures candidate candidateObject function arity fixedArgs candidateLookup
      payload).transportAt (BlockEmbedding.Extends.refl _)
        (others.mono fun _ isCandidate equal =>
          same (allocation.embedding.injective_below (relation.heapAddressBelow candidateLookup)
            (relation.heapAddressBelow lookup) (isCandidate.symm.trans equal)))

/--
`ClosureCallsRefine program runtime projectionIds P closures code calls`: `CallsRefineWith` at the
counted call run from headroom 0 to headroom 0 (`CountedClightCallRunAboveTo`) whose entry premise
relates the closure objects of the source heap to their blocks by `code`
(`EmbeddedClosureHeapRelation`) and whose final premise is true. Every typed call for the module
`P` of the call relation `calls` (`typedCalls P calls`) of a name that `closures` maps to the
Clight function `function` keeps every local read of the caller and is such a run of `function`
whose result has the type of a declaration of `P` of that name (`ModuleResultTyped`): the calls of
callees whose bodies apply closures. Names that `closures` does not map impose nothing.
-/
def ClosureCallsRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (closures : Name → Option Clight.Function)
    (code : Name → Value)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  CallsRefineWith
    (fun _ function resultTyped =>
      CountedClightCallRunAboveTo (fun _ _ _ => True)
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        (fun _ _ _ => True) program runtime projectionIds function resultTyped 0 0)
    P closures calls

/-- Every call relation is `ClosureCallsRefine` over the function map that maps no name. -/
theorem ClosureCallsRefine.of_none {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {code : Name → Value}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop} :
    ClosureCallsRefine program runtime projectionIds P (fun _ => none) code calls :=
  fun _ _ _ _ _ _ _ mapped => nomatch mapped

/--
`ClosureCallsRefineTo program runtime projectionIds P closures code after calls`: the call runs of
`ClosureCallsRefine` with the final premise `after` of the world, the source state and the memory
in place of the one that always holds. At `after := fun _ _ _ => True` it unfolds to
`ClosureCallsRefine`; at the closure heap relation at `code`, the calls give the closure blocks
back to the caller.
-/
def ClosureCallsRefineTo
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (closures : Name → Option Clight.Function)
    (code : Name → Value)
    (after : BlockAllocation → Runtime.State → Memory.State → Prop)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  CallsRefineWith
    (fun _ function resultTyped =>
      CountedClightCallRunAboveTo (fun _ _ _ => True)
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        after program runtime projectionIds function resultTyped 0 0)
    P closures calls

/--
`ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
paps closures code`: the body `code` of `callee` is a sequence of saturating closure applications
followed by a body certified by `CalleeBodyReadyAt … counted []`, for either value of `counted`
(`counted`). An application `let x := f y₁ … yₙ` (`apply`) is at a fixed arity `n` of the header
(`header`, `size_eq`) within the closure arity bound of the body's context (`bounded`), with a
`lean_object*` destination (`objectType`) and the closure and the arguments of type `lean_object*`
(`argumentTypes`); when an argument is erased, the header declares `lean_box` (`erasedBox`), whose
call of `0` is the erased argument. A `let` of a natural literal below `UInt32.size` with an
object-represented destination may come before an application (`natural`), at the header of the
natural-literal helpers (`literalHeader`) and primitives whose literal steps are the concrete
literal relation (`literalRefinement`). So may a `let x := box y` of one of the seven scalar types
the emitter boxes (`box`), for a runtime with the specialized-boxing layer (`includes`), the headers
of the `lean_box*` helpers (`scalarBoxHeader`) and little-endian primitives whose box and unbox
steps are the concrete ones (`boxingRefinement`, `littleEndian`). So may a
`let x := ctor info arguments` of a constructor with at least one field (`constructor`,
`reference`), for a runtime with the constructor layer (`includes`) and the header of
`lean_ctor_set` (`setterHeader`). So may a scalar store `sset x[i, offset] : type := y` whose
offset fits and is aligned (`scalarSet`, `offsetFit`, `aligned`), along the setter routes of the
header (`setters`), for a runtime with the scalar-setter layer (`includes`) and little-endian
primitives (`littleEndian`). So may a nonpersistent increment `inc x n c false` by any
`n ≤ LEAN_RC_INC_MAX` (`increment`, `small`), for a runtime with the reference-count layer
(`includes`) and the increment declarations of the header (`header`). So may a field projection
`let y := x.i` (`oproj`) with an object-represented destination (`projection`, `objectType`), at the
projection identifiers of the generated-main inline header (`projectionIds_eq`), in a program with
the transparent helpers of that header (`certificate`) and its composite environment
(`composites_eq`). So may a `let` of a value that lowers to `lean_box(index)` for an index below
`2 ^ 31`, an erased value or a constructor without fields (`boxedScalar`, `valueShape`, `fit`),
with an object-represented destination (`objectType`), at the header of `lean_box` (`boxHeader`)
and primitives whose literal steps are the concrete literal relation (`literalRefinement`).
A `cases` block on a `UInt8` discriminant that the emitter lowers to a C `if`, whose arms emit no
join point and are certified, may end the body (`scalarIf`). So may a partial application
`let x := pap f ys` at an object type come before an application (`pap`), of a function `f` in the
list `paps` (`member`) whose emitted C function is `source` with an arity below `2 ^ 16`
(`arityFit`), in the setting of `PapLetSetting` (`setting`, with the `lean_box` header of
`PapLetBoxSetting` when an argument is erased, `boxSetting`) and primitives whose partial
applications of `f` allocate the closure at its arity (`partialApply`). So may a scalar unbox
`let y := unbox x` at a `ScalarUnbox` type (`scalar`, `declarationType`, `valueShape`), at the
projection identifiers of the generated-main inline header (`projectionIds_eq`), in a program with
the transparent helpers of that header (`certificate`) and primitives whose unbox steps are the
concrete unbox relation (`boxingRefinement`). So may a `let` of an unboxed scalar literal
(`scalarLiteral`, `valueShape`), for primitives whose literal steps are the concrete literal
relation (`literalRefinement`). A call `let y := g ys` of a function `g` that `closures` maps
(`call`, a `CallLet` over `closures`) that is not a self tail call (`notTail`), with variable
arguments (`variables`) of the parameter types of `g` in `P` (`parameterTypes`) and a destination
of the result type of `g` (`resultType`), may end the closure part: it is followed by a body
certified by `CalleeBodyReadyAt … counted []` (`nextReady`), since the callee, whose body applies
closures, gives back the counts but not the closure blocks.
-/
inductive ClosureBodyReadyOn
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name)
    (closures : Name → Option Clight.Function) :
    Code .impure → Prop where
  | counted {counted : Bool} {code : Code .impure}
      (ready :
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
          counted [] code) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures code
  | apply
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {closure : FVarId}
      {arguments : Array (Arg .impure)}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : declaration.value = .fvar closure arguments)
      (size_eq : arguments.size = arity.value)
      (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
      (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
      (argumentTypes :
        CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | natural
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | box
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {sourceType : Expr}
      {valueId : FVarId}
      (includes : ScalarBoxingRuntimeLayer.Includes runtime)
      (scalarBoxHeader :
        ∀ type : Correspondence.ScalarBoxingType,
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .box sourceType valueId)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | constructor
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | scalarSet
      {objectId valueId : FVarId}
      {wordIndex offset : Nat}
      {type : Expr}
      {next : Code .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (setters : ScalarSetters program runtimeHeader)
      (littleEndian : primitives.byteOrder = .little)
      (offsetFit : 8 * wordIndex + offset < UInt32.size)
      (aligned :
        Int.ofNat (8 + 8 * wordIndex + offset) %
            ScalarSetRuntimeLayer.storeAlignment type =
          0)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.sset objectId wordIndex offset valueId type next)
  | increment
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.inc objectId count check false next)
  | projection
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | boxedScalar
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      (boxHeader :
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | scalarIf
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
            paps closures alternative.getCode) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | pap
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {functionName : Name}
      {info : Direct.FunctionInfo}
      {arguments : Array (Arg .impure)}
      (setting :
        PapLetSetting certified program runtime callee.directContext callee.lowered.function)
      (source :
        PartialApplicationSourceFunction callee.directContext LP64ClightContext.context
          functionName info)
      (member : functionName ∈ paps)
      (arityFit : info.signature.params.size < 2 ^ 16)
      (partialApply :
        ∀ {values : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value},
          primitives.partialApply functionName values state state' result →
            Runtime.PartialApplication functionName info.signature.params.size values state
              state' result)
      (valueShape : declaration.value = .pap functionName arguments)
      (objectResult : Direct.isObjectType declaration.type = true)
      (boxSetting :
        Arg.erased ∈ arguments.toList →
          Nonempty (PapLetBoxSetting runtimeHeader callee.lowered.function))
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | unbox
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      {type : Expr}
      {surface : Surface.CType}
      {destinationClightType : Clight.CType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (scalar : ScalarUnbox type surface destinationClightType)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = type)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | scalarLiteral
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady :
        ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
          paps closures next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)
  | call
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {counted : Bool}
      (call : CallLet program callee.directContext callee.lowered.function closures declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (nextReady :
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
          counted [] next) :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures (.let declaration next)


/--
The premises of a closure body that its counted simulation asks at the start, beside its steps: the
body passes the setter check at `calls = false` from no contract and no fact
(`Runtime.setsGuarded false [] [] code`: every field store or tag update acts on an object that the
body allocated or checked since its last call or closure application), and the steps of
`primitives` other than calls and closure applications keep counted objects counted
(`Primitives.KeepsCountedSteps`).
-/
abbrev ClosureLeafReady (primitives : Runtime.Primitives) (code : Code .impure) : Prop :=
  Runtime.setsGuarded false [] [] code = true ∧ primitives.KeepsCountedSteps

/--
`ClosureBodyReady certified program runtime projectionIds P primitives functions callee paps
closures code`: the steps of `code` are certified (`ClosureBodyReadyOn`) and `code` has the
premises of its counted simulation (`ClosureLeafReady primitives code`).
-/
abbrev ClosureBodyReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name)
    (closures : Name → Option Clight.Function) (code : Code .impure) : Prop :=
  ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee paps
      closures code ∧
    ClosureLeafReady primitives code

/--
**The closure primitives of certify keep counted objects counted at their steps.** For every
closure application relation `applyClosure` and arities `globals`, the steps of
`(Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals` other than calls and
closure applications keep counted objects counted: those of `Source.Model.prims` with the concrete
partial application (`Source.Model.prims_keepsCounted`, `Primitives.KeepsCounted.withPartialApply`)
at its calls and the closure applications `applyClosure` (`Primitives.KeepsCountedSteps.withCalls`).
This is the second part of `ClosureLeafReady` at the primitives of every closure claim.
-/
theorem _root_.CertiLean.Source.Model.closurePrims_keepsCountedSteps
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (globals : GlobalInfo) :
    ((CertiLean.Source.Model.prims.withApplyClosure applyClosure).withPartialApply
      globals).KeepsCountedSteps :=
  (CertiLean.Source.Model.prims_keepsCounted.withPartialApply
    globals).toKeepsCountedSteps.withCalls CertiLean.Source.Model.prims.call applyClosure

/--
The arguments `closure :: arguments` of a fixed closure application of a generated callee, with
the types `types`, have `CallArgumentsSetups`: through the declared `lean_box` when an argument is
erased (`erasedBox`), and with the empty setup when every argument is a variable.
-/
theorem closureApplicationArgumentsSetups
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {callee : GeneratedCallee program runtime}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {closure : FVarId} {arguments : Array (Arg .impure)} {types : List Clight.CType}
    (checkedProgramInput : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (functionAllocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList) types)
    (erasedBox :
      Arg.erased ∈ arguments.toList →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) :
    CallArgumentsSetups primitives program runtime projectionIds callee.directContext targetLocals
      (.fvar closure :: arguments.toList) types := by
  by_cases erased : Arg.erased ∈ arguments.toList
  · obtain ⟨boxHeader⟩ := erasedBox erased
    exact AllocationRemainingFVarReads.callArgumentsSetups boxHeader compatibility
      (fun temps memory =>
        Clight1.BoxCallExecution.resolvedTarget (temps := temps)
          certified boxHeader
          (checkedProgramInput ▸ Laws.globalEnvironment program runtime memory)
          (Laws.functionClassification program runtime)
          (functionAllocation.elim (·.localAbsent
            (callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
              boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
              boxHeader.runtime.initialization.boxIdentifier_eq))))
      argumentTypes
  · refine AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes ?_
    intro argument member same
    subst same
    rcases List.mem_cons.mp member with head | tail
    · cases head
    · exact erased tail

namespace ClosureBodyReadyOn

/--
**The simulation of a certified body that applies closures, to every result relation of its
tails.**

Under the premises of `closureCountedRecursive` on the program, the callee, the source
applications and `code`, when the steps of the primitives other than calls and closure
applications keep counted objects counted (`keeps`), every body certified by
`ClosureBodyReadyOn … paps closures` whose returns have the representation of `returnType` has a
`ClosureCountedRecursive` simulation in `callee.lowered` over the primitives with calls `R`, at
`code`, headroom 0 and the fact `GuardedAt false sourceJoins state body` (the facts of the setter
check at `calls = false`, which a call or closure application drops), to every result relation
`resultRelation` that its tails reach: every body certified by `CalleeBodyReadyAt … counted []`
has such a simulation to `resultRelation` at its facts (`tail`), and also one under the entry
premises `CountsReady 0`, `True → GuardedAt false sourceJoins state next` and `after` (`callTail`,
the body after a call),
where the calls of the functions that `closures` maps are call runs from the callers that hold the
closure blocks to the states of `after` (`ClosureCallsRefineTo … closures code after R`) and
`after` has the laws of `TieKeeps` (`afterKeeps`). Each step carries the facts: a `let` by
`GuardedAt.letStep`, a projection by `GuardedAt.write`, an increment by `GuardedAt.increment`, a
scalar store by `GuardedAt.scalarSet` (which gives the store's object counted) and a scalar `if`
by `GuardedAt.cases` at the arm that the byte selects. From the facts at the entry
(`ClosureLeafReady`) it gives `ClosureBodyReady.closureCountedRecursiveOn` and
`ClosureBodyReady.closureCountedRecursive`. -/
theorem guardedRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {paps : List Name}
    {closures : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    {code : Name → Value}
    {after : BlockAllocation → Runtime.State → Memory.State → Prop}
    (afterKeeps : TieKeeps projectionIds after)
    (closureRefined :
      ClosureCallsRefineTo program runtime projectionIds P closures code after R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCountedSteps)
    {returnType : Expr}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {resultRelation :
      ExecResult (Runtime.model { primitives with call := R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (tail :
      ∀ {counted : Bool} {next : Code .impure},
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] next →
          ReturnTypeReadiness.CodeReady callee.directContext returnType next →
          ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState) resultRelation code 0
            (fun state => Runtime.GuardedAt false sourceJoins state next) next)
    (callTail :
      ∀ {counted : Bool} {next : Code .impure},
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] next →
          ReturnTypeReadiness.CodeReady callee.directContext returnType next →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            { primitives with call := R } projectionIds callee.directContext callee.lowered
            functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
            (.returned result bodyState) resultRelation next
            (entryPremises := [CountsReady 0,
              fun _ sourceState _ => True → Runtime.GuardedAt false sourceJoins sourceState next,
              after]))
    {body : Code .impure}
    (ready :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures body)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body) :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState) resultRelation
      code 0 (fun state => Runtime.GuardedAt false sourceJoins state body) body := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction ready with
  | counted ready => exact tail ready returnsReady
  | @apply declaration next closure arguments arity header value_eq size_eq objectType bounded
      argumentTypes erasedBox _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program runtime projectionIds
            callee.directContext targetLocals (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
        closureApplicationArgumentsSetups checkedProgramInput compatibility
          functionAllocation argumentTypes erasedBox
      exact
        LocatedEntryRelation.countedClosureApplicationLetRecursive header value_eq size_eq
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          objectType (by cases next <;> simp [Direct.isTailCall, value_eq])
          (fun temps memory =>
            Closure.applicationTarget_of_function_entry certified program checkedProgramInput
              runtime arity header (temps := temps) (memory := memory) functionAllocation
              (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                header.identifier_eq))
          argumentsSetup bounded argumentTypes applications resultsObjects
          (fun holds _ evaluation => holds.letStep keeps evaluation)
          (nextRecursive returnsReady.letDecl_next) reservedValid rootAvoids rootBelow
          localsUnreserved located
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.closureNaturalLetRecursive (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType
          (fun holds evaluation => holds.letStep keeps evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape _ nextRecursive =>
      exact
        LocatedEntryRelation.closureBoxLetRecursive (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape (by decide)
          (fun holds evaluation => holds.letStep keeps evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.closureConstructorLetRecursive (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes checkedProgramInput
          directContext_eq callee.functionNames setterHeader valueShape reference (by decide)
          (fun holds evaluation => holds.letStep keeps evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | scalarSet includes setters littleEndian offsetFit aligned _ nextRecursive =>
      exact
        setters.countedScalarSetRecursiveWith (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ littleEndian offsetFit
          aligned
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          (fun holds set => (holds.scalarSet set).2)
          (fun holds =>
            holds.counted fun _ _ checked => by simpa [Runtime.setsGuarded] using checked)
          (EmbeddedClosureHeapRelation.keepsReplaceStore code)
          (EmbeddedClosureHeapRelation.keepsPreserveTarget code)
          (nextRecursive returnsReady.scalarSet_next)
  | increment includes header small _ nextRecursive =>
      exact
        LocatedEntryRelation.countedIncRecursiveWith_zero (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R }) includes checkedProgramInput header
          directTarget callee.functionNames
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          small (fun holds _ step => holds.increment step)
          (EmbeddedClosureHeapRelation.keepsIncrementZero code)
          (nextRecursive returnsReady.increment_next)
  | projection projectionIds_eq certificate composites_eq valueShape objectType _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.closureProjectionLetRecursive certificate composites_eq
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          callee.functionNames compatibility valueShape objectType
          (fun holds _ _ =>
            holds.write _ (fun _ shared => nomatch valueShape.symm.trans shared)
              (fun _ _ constructed => nomatch valueShape.symm.trans constructed) (.refl _))
          (nextRecursive returnsReady.letDecl_next)
  | boxedScalar boxHeader literalRefinement valueShape fit objectType _ nextRecursive =>
      obtain ⟨boxHeader⟩ := boxHeader
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement valueShape fit objectType
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          (fun holds evaluation => holds.letStep keeps evaluation)
          (fun located edge (closures : EmbeddedClosureHeapRelation _ code _ _) => by
            show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact
              closures.transportAssign
                (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation
                edge.execution.targetExecution.assignment.assignResult
                edge.execution.targetExecution.destinationLookup
                edge.execution.targetExecution.finalRelation)
          (nextRecursive returnsReady.letDecl_next)
  | scalarIf discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds closures sourceTyped
        rootExtension rootFrame execution
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      refine
        LocatedEntryRelation.scalarIfJoinsSimulationSelected shape compatibility discriminantType
          located sourceTyped execution
          fun alternative member ⟨_, read, selection⟩ _ _ _ _ _ lowering armLocated armExecution =>
            ?_
      rw [lowering.clightJoins_eq_nil (armsJoins alternative member)] at armLocated ⊢
      exact
        armsRecursive alternative member (returnsReady.alternative member) reservedValid
          rootAvoids rootBelow localsUnreserved armLocated counts (holds.cases read rfl selection)
          closures sourceTyped rootExtension rootFrame armExecution
  | pap setting source member arityFit partialApply valueShape objectResult boxSetting _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedPapLetRecursiveWith
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R }) setting
          ⟨source, arityFit, codePointers member source⟩
          partialApply valueShape objectResult boxSetting
          (by decide)
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          (fun holds evaluation => holds.letStep keeps evaluation)
          (fun _ run (closures : EmbeddedClosureHeapRelation _ code _ _) => by
            show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact run.closureRelation closures)
          (nextRecursive returnsReady.letDecl_next)
  | unbox projectionIds_eq certificate boxingRefinement scalar valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.closureUnboxLetRecursive (primitives := { primitives with call := R })
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          certificate callee.functionNames ⟨boxingRefinement.box, boxingRefinement.unbox⟩ scalar
          valueShape declarationType (fun holds evaluation => holds.letStep keeps evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      exact
        LocatedEntryRelation.closureScalarLiteralLetRecursive (certified := certified)
          (nextFact := fun state => Runtime.GuardedAt false sourceJoins state _)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral (fun holds evaluation => holds.letStep keeps evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | call call notTail parameterTypes variables resultType nextReady =>
      exact
        LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
          (primitives := { primitives with call := R })
          (nextFact := fun state => True → Runtime.GuardedAt false sourceJoins state _)
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          (nextExtra := after) (above := fun _ _ _ => True)
          (EmbeddedClosureHeapRelation.keepsPreserveTarget code)
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact afterKeeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          (fun _ _ => trivial) call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              closureRefined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                CountedClightCallRunAboveTo.mono (CallResultType.of_checkModule resultType _)
                  (Nat.le_refl _) (Nat.le_refl _) run⟩)
          (fun holds _ evaluation _ => holds.letStep keeps evaluation)
          (callTail nextReady returnsReady.letDecl_next)

end ClosureBodyReadyOn

namespace ClosureBodyReady

section ClosureCountedRecursiveOn

variable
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {paps : List Name}
    {closures : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    program runtime projectionIds P primitives functions callee paps closures checkedProgramInput
    baseContext_eq R

/--
**The simulation of a certified body that applies closures, to every result relation of its
tails.**

Under the premises of `closureCountedRecursive` on the program, the callee, the source
applications and `code`, every body certified by `ClosureBodyReady … paps closures` whose returns
have the representation of `returnType` has a `ClosureCountedRecursive` simulation in
`callee.lowered` over the primitives with calls `R`, at `code`, headroom 0 and the fact `True`, to
every result relation `resultRelation` that its tails reach: every body certified by
`CalleeBodyReadyAt … counted []` has such a simulation to `resultRelation` (`tail`), and also one
under the entry premises `CountsReady 0`, `True` and `after` (`callTail`, the body after a call),
where the calls of the functions that `closures` maps are call runs from the callers that hold the
closure blocks to the states of `after` (`ClosureCallsRefineTo … closures code after R`) and
`after` has the laws of `TieKeeps` (`afterKeeps`). It is `ClosureBodyReadyOn.guardedRecursive`
from the facts of the setter check at the entry and the primitives' steps
(`ClosureLeafReady`), whose tails are those of the fact `True`.
-/
theorem closureCountedRecursiveOn
    {code : Name → Value}
    {after : BlockAllocation → Runtime.State → Memory.State → Prop}
    (afterKeeps : TieKeeps projectionIds after)
    (closureRefined :
      ClosureCallsRefineTo program runtime projectionIds P closures code after R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {returnType : Expr}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {resultRelation :
      ExecResult (Runtime.model { primitives with call := R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (tail :
      ∀ {counted : Bool} {next : Code .impure},
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] next →
          ReturnTypeReadiness.CodeReady callee.directContext returnType next →
          ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState) resultRelation code 0 (fun _ => True) next)
    (callTail :
      ∀ {counted : Bool} {next : Code .impure},
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] next →
          ReturnTypeReadiness.CodeReady callee.directContext returnType next →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            { primitives with call := R } projectionIds callee.directContext callee.lowered
            functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
            (.returned result bodyState) resultRelation next
            (entryPremises := [CountsReady 0, fun _ _ _ => True, after]))
    {body : Code .impure}
    (ready :
      ClosureBodyReady certified program runtime projectionIds P primitives functions callee
        paps closures body)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body) :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState) resultRelation
      code 0 (fun _ => True) body :=
  have keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCountedSteps :=
    ready.2.2.withCalls R primitives.applyClosure
  LocatedEntryRelation.ClosureCountedRecursive.strengthen
    (ClosureBodyReadyOn.guardedRecursive checkedProgramInput baseContext_eq afterKeeps
      closureRefined applications resultsObjects codePointers keeps
      (fun nextReady nextReturns =>
        LocatedEntryRelation.ClosureCountedRecursive.strengthen (tail nextReady nextReturns)
          fun _ _ => trivial)
      (fun nextReady nextReturns =>
        LocatedRecursiveWith.of_entryPremises_imp
          (fun _ _ _ held premise member => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl
            · exact held _ (by simp)
            · trivial
            · exact held _ (by simp))
          (callTail nextReady nextReturns))
      ready.1 returnsReady)
    fun _ _ => ⟨[], [], trivial, ready.2.1, fun _ absent => nomatch absent⟩

/--
**The simulation of a certified body that applies closures.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`), `R` a call relation contained in the closed calls of `P` over
`primitives` whose typed calls are counted runs at headroom 0 (`CountedCallsRefine … 0 R`), and
`code` a code map at which the typed calls of `R` of the functions that `closures` maps are call
runs from the callers that hold the closure blocks (`ClosureCallsRefine … closures code R`), every
source closure application of `primitives` refines the external call of `lean_apply_n` at
headroom 0 (`applications`) and returns an object (`resultsObjects`), and that maps every function
of `paps` to the block of its emitted C function (`codePointers`).
Then every body certified by `ClosureBodyReady … paps closures` whose returns have the
representation of `returnType` has a `ClosureCountedRecursive` simulation in `callee.lowered` over
the primitives with calls `R`, at `code`, headroom 0 and the fact `True`, to the counted result
relation at headroom 0 framed by the `reserved` blocks of the root memory and `returnType`, for
every returned source result, at every function and execution continuation, entry locals, root
world, `reserved` blocks, root memory and join environment. It is `closureCountedRecursiveOn` at
`after := True` from the facts of the check at the entry (`GuardedAt` at no contract and no
fact), with both tails through `CalleeBodyReadyWith.countedReturnRecursiveGuarded` at
`calls = false`.
-/
theorem closureCountedRecursive
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    {code : Name → Value}
    (closureRefined : ClosureCallsRefine program runtime projectionIds P closures code R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {body : Code .impure}
    (ready :
      ClosureBodyReady certified program runtime projectionIds P primitives functions callee
        paps closures body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0 (fun _ => True) body :=
  have keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCountedSteps :=
    ready.2.2.withCalls R primitives.applyClosure
  LocatedEntryRelation.ClosureCountedRecursive.strengthen
    (ClosureBodyReadyOn.guardedRecursive checkedProgramInput baseContext_eq
      (after := fun _ _ _ => True)
      (by constructor <;> intros <;> trivial) closureRefined applications resultsObjects
      codePointers keeps
      (fun ready returnsReady =>
        LocatedEntryRelation.ClosureCountedRecursive.strengthen
          (CountedLocatedRecursiveWith.closureCountedRecursive
            (CalleeBodyReadyWith.countedReturnRecursiveGuarded (Q := True) (calls := false)
              (above := fun _ _ _ => True) checkedProgramInput baseContext_eq closed
              (fun _ => keeps) refined.above (fun _ _ => entries.above) (by decide)
              (Nat.le_refl 0) (fun _ => rfl) (fun _ => trivial) ready returnsReady
              (statics := ⟨[], fun _ => .tagged 0⟩) (value := fun _ => .tagged 0)
              (fun _ member => nomatch member) (fun member => nomatch member)
              (fun _ member => nomatch member) (fun _ member => nomatch member)
              (fun _ member => nomatch member) (fun _ _ => trivial))
            code)
          fun _ holds _ => holds)
      (fun ready returnsReady =>
        (CalleeBodyReadyWith.countedReturnRecursiveGuarded (Q := True) (calls := false)
            (above := fun _ _ _ => True) checkedProgramInput baseContext_eq closed
            (fun _ => keeps) refined.above (fun _ _ => entries.above) (by decide)
            (Nat.le_refl 0) (fun _ => rfl) (fun _ => trivial) ready returnsReady
            (statics := ⟨[], fun _ => .tagged 0⟩) (value := fun _ => .tagged 0)
            (fun _ member => nomatch member) (fun member => nomatch member)
            (fun _ member => nomatch member) (fun _ member => nomatch member)
            (fun _ member => nomatch member) (fun _ _ => trivial)).append_entryPremises
          [fun _ _ _ => True])
      ready.1 returnsReady)
    fun _ _ => ⟨[], [], trivial, ready.2.1, fun _ absent => nomatch absent⟩

end ClosureCountedRecursiveOn

/--
**The counted call of a generated function whose body applies closures (claim level (1)).**

Under the premises of `closureCountedRecursive`, every terminating run of the body `callee.code`
certified by `ClosureBodyReady`, in the model of `primitives` with the calls `R`, entered with
arguments of the parameter types bound in the frame `Source.Model.enter state`, to `result` in
`bodyState`, is a `CountedClightCallRunAboveTo` of `callee.lowered.function` from headroom 0 to
headroom 0, from the caller worlds of every `above`, from the entries of `arguments` at the
parameters that are not void (`nonvoidEntries`), from `state` to `Source.Model.leave state
bodyState` with `result`, which has the generated type of the declaration's result type: from every
caller whose memory has the counts of `state`, stuck counts accepted (`CountsReady 0`), and relates
its closure objects to their blocks by `code` (`EmbeddedClosureHeapRelation`), the call returns
with `CountsReady 0` of the final state and no closure facts. It is
`CountedClightCallRunAboveTo.of_closureCountedRecursive` at `closureCountedRecursive`: the run that
`ClosureCallsRefine` asks of a callee whose body applies closures.
-/
theorem closureCountedCallRunTo
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name} {closures : Name → Option Clight.Function}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (closureRefined : ClosureCallsRefine program runtime projectionIds P closures code R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (ready :
      ClosureBodyReady certified program runtime projectionIds P primitives functions callee
        paps closures callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallRunAboveTo.of_closureCountedRecursive callee above
    (primitives := { primitives with call := R }) (fact := fun _ => True)
    (fun _ _ _ _ _ =>
      ready.closureCountedRecursive checkedProgramInput baseContext_eq closed refined entries
        closureRefined applications resultsObjects codePointers callee.returnTypesReady)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    trivial execution

end ClosureBodyReady

namespace ClosureBodyReadyOn

/--
The membership premise of `ofCheckPap` from the value of the `let`: when it is the partial
application `.pap functionName arguments` of a function of `paps`, every partial application that
the value equals is of a function of `paps`.
-/
theorem papMember_of_value {declaration : LetDecl .impure} {functionName : Name}
    {arguments : Array (Arg .impure)} {paps : List Name}
    (value : declaration.value = .pap functionName arguments) (member : functionName ∈ paps) :
    ∀ {name : Name} {values : Array (Arg .impure)},
      declaration.value = .pap name values → name ∈ paps := fun other => by
  rw [value] at other
  cases other
  exact member

/--
`BodyProfile.checkPap` certifies a partial-application `let` before a closure body: a `let x := pap
f ys` that passes the check of the body profile `profile` (`checked`), of a function `f` in `paps`
(`member`), in a program assembled from `certified` (`input`) whose natural-number literals lower
to their LP64 literals in the callee's context (`compatibility`), followed by a body certified by
`ClosureBodyReadyOn … paps`, is certified (`ClosureBodyReadyOn.pap`).
-/
theorem ofCheckPap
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {paps : List Name}
    {closures : Name → Option Clight.Function}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (input : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (checked : profile.checkPap callee declaration = true)
    (member :
      ∀ {functionName : Name} {arguments : Array (Arg .impure)},
        declaration.value = .pap functionName arguments → functionName ∈ paps)
    (nextReady :
      ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
        paps closures next) :
    ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
      paps closures (.let declaration next) := by
  unfold BodyProfile.checkPap at checked
  split at checked
  · rename_i functionName arguments valueShape
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨⟨closure, objectResult⟩, variables⟩, allocationAbsent⟩, setterAbsent⟩, target⟩ :=
      checked
    obtain ⟨⟨includes, ⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp closure
    have boxSetting :
        Arg.erased ∈ arguments.toList →
          Nonempty (PapLetBoxSetting runtimeHeader callee.lowered.function) := fun erased => by
      rcases Bool.or_eq_true _ _ ▸ variables with variables | boxed
      · have isVariable := List.all_eq_true.mp variables _ erased
        simp [isVariableArgument] at isVariable
      · obtain ⟨⟨boxHeader⟩, _⟩ := Option.isSome_iff_exists.mp boxed
        obtain ⟨boxHeader⟩ := boxHeader
        exact ⟨boxHeader,
          callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
            boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
            boxHeader.runtime.initialization.boxIdentifier_eq⟩
    split at target
    · rename_i info require
      simp only [Bool.and_eq_true, decide_eq_true_eq] at target
      obtain ⟨⟨⟨source, arityFit⟩, _⟩, arities⟩ := target
      split at arities
      · rename_i arity partialApplications _
        have arity_eq : arity functionName = some info.signature.params.size := by
          simpa only [beq_iff_eq] using arities
        obtain ⟨_, ⟨papCallee⟩⟩ :=
          PapLetCallee.exists_of_check (program := program) (runtime := runtime) require source
            arityFit
        exact .pap
          ⟨input, includes, header, compatibility,
            not_mem_of_localAbsent allocationAbsent header.allocationIdentifier_eq,
            not_mem_of_localAbsent setterAbsent header.setterIdentifier_eq⟩
          papCallee.source (member valueShape) arityFit
          (fun application => partialApplications.down functionName _ arity_eq application)
          valueShape objectResult boxSetting nextReady
      · cases arities
    · cases target
  · cases checked

end ClosureBodyReadyOn

end CertiLean.CompCert.V318.Concrete.Runtime
