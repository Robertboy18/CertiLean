/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Framed
import LeanCodegen.Simulation.Concrete.Heap.Counted
import LeanCodegen.Simulation.Concrete.Heap.Run

/-!
# Exact body certificates at a located root through `body_of_located`

Each of the retired wrappers `LocatedRoot.body_of_framedLocatedRecursive`,
`body_of_framedLocatedRecursiveOn`, `body_of_countedFramedLocatedRecursive` and
`body_of_countedLocatedRecursiveWith` is one application of `LocatedRoot.body_of_located`
(Data/Root.lean) to its simulation. Each `example` below is the statement of one of them, proved
by that one application: the simulation of the plain, invariant, counted framed or counted (any
result relation) form receives the located entry after `localsUnreserved`. The retired
`LocatedRoot.body_of_locatedRecursive` and `body_of_scalarLocatedRecursive` are restated in the
same way: the last two examples apply the `LocatedRecursive` simulation, and the
`ScalarLocatedRecursive` one after the scalar heap relation, at the located entry.
-/

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.ScalarBoxing
open LeanCodegen.EmitC.Clight1.ScalarBoxingExecution
open LeanCodegen.EmitC.OwnershipIncrement
open LeanCodegen.EmitC.OwnershipIncrementExecution
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace LeanCodegenTest.Body.LocatedRoot

/-- The exact statement of the retired `LocatedRoot.body_of_framedLocatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located sourceTyped rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_framedLocatedRecursiveOn`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceInvariant : invariant sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located sourceTyped sourceInvariant rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_countedFramedLocatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult headroom fact code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (counts : CountsReady headroom allocation sourceState outerMemory)
    (holds : fact sourceState)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located counts holds sourceTyped rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_countedLocatedRecursiveWith`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (counts : CountsReady headroom allocation sourceState outerMemory)
    (holds : fact sourceState)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate resultRelation directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located counts holds sourceTyped rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_locatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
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
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {lexicalRoot : Option LexicalRoot}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted lexicalRoot)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      LocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation sourceJoins
        sourceResult code [] lexicalRoot)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located =>
    recursive located sourceTyped rootExtension sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_scalarLocatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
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
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      ScalarLocatedRecursive program runtime primitives projectionIds
        directContext lowered continuation continuation entryLocals rootAllocation
        sourceJoins sourceResult code)
    (scalars :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        outerMemory)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ScalarResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located =>
    recursive located scalars sourceTyped rootExtension sourceExecution

end LeanCodegenTest.Body.LocatedRoot
