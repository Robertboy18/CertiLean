/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ApplicationLet
import CertiLean.Simulation.Concrete.Heap.CountedCascade

/-!
# Decrements in front of closure applications

* `LocatedEntryRelation.closureDecRecursive`: a non-final decrement `dec x 1 false false none` on
  an object whose count is above 1 at every state with the fact, in front of a body with a
  `ClosureCountedRecursive` simulation, at every code map: `countedDecRecursiveWith`
  (`Heap/CountedCascade.lean`) at the closure heap relation, which the count write and the rest of
  the call keep (`EmbeddedClosureHeapRelation.keepsDecrement`, `.keepsPreserveTarget`).
* `LocatedEntryRelation.closureDecCascadeRecursive`: the final decrement of an object of count 1
  whose worklist is `ReleaseReady`, with the cascade of `lean_del_core`, in front of such a body:
  `countedDecCascadeRecursiveWith` (`Heap/CountedCascade.lean`) at the closure heap relation,
  which the cascade keeps (`EmbeddedClosureHeapRelation.keepsDecrement`, `.keepsRelease`,
  `.keepsPreserveTarget`).
* `LocatedEntryRelation.closureDecLocalsRecursive`: the decrement on `LocalsReady` owned locals,
  split at run time into those two (`countedDecLocalsRecursiveWith`), in front of such a body.

The results hold for every program, runtime, primitives, continuation and code map and are
operational refinement statements (claim level (1)). `lean_dec_ref_cold` is the external contract
`RefCountRuntimeLayer.ColdRelease`, not a verified C++ implementation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

/--
**A non-final decrement in front of closure applications.** `countedDecRecursiveWith` at the
further entry premise of `ClosureCountedRecursive`, for every code map `code`: a nonpersistent
single decrement `dec x 1 false false none` on an object whose count is above 1 at every state with
`fact` (`positive`, `above`), followed by a body with a `ClosureCountedRecursive` simulation at the
fact `nextFact`, has one at `fact` when `transport` gives `nextFact` after the source decrement. The
closure blocks carry over: the count write keeps the closure heap relation
(`EmbeddedClosureHeapRelation.keepsDecrement`) and so does the rest of the call, which preserves
every existing block (`EmbeddedClosureHeapRelation.keepsPreserveTarget`).
-/
theorem closureDecRecursive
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
    {ids : CtorReleaseHeaderClight.Identifiers}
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
    {code : Name → Value}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fact nextFact : Runtime.State → Prop}
    (positive : 0 < floor objectId)
    (above : ∀ source, fact source → CountsAbove floor source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.DecrementNonfinal value false false none source later →
            nextFact later)
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact
      (.dec objectId 1 false false none next) :=
  countedDecRecursiveWith (certified := certified) decrementRefinement checkedProgramInput release
    objectLayout namesNodup functionNames positive above transport
    (EmbeddedClosureHeapRelation.keepsDecrement code)
    (EmbeddedClosureHeapRelation.keepsPreserveTarget code) nextRecursive

/--
**A final decrement in front of closure applications.** `countedDecCascadeRecursiveWith` at the
further entry premise of `ClosureCountedRecursive`, for every code map `code`: a nonpersistent
single decrement `dec x 1 false false none` where at every state with `fact` the value of `x` is an
object of single-threaded count 1 whose worklist is `ReleaseReady` (`ready`), followed by a body
with a `ClosureCountedRecursive` simulation at the fact `nextFact`, has one at `fact` when every
source release of that object from a state with `fact` reaches `nextFact` (`transport`). The
closure blocks carry over the cascade of `lean_del_core`, which writes counts and frees blocks of
erased objects (`EmbeddedClosureHeapRelation.keepsDecrement`, `.keepsRelease`), and the rest of
the call, which preserves every existing block (`.keepsPreserveTarget`).
-/
theorem closureDecCascadeRecursive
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
    {ids : CtorReleaseHeaderClight.Identifiers}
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
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {code : Name → Value}
    (ready :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object,
            source.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              CertiLean.Runtime.ReleaseReady source [.heap address])
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later)
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact
      (.dec objectId 1 false false none next) :=
  countedDecCascadeRecursiveWith (certified := certified) decrementRefinement
    checkedProgramInput release objectLayout namesNodup functionNames ready includes transport
    (EmbeddedClosureHeapRelation.keepsDecrement code)
    (EmbeddedClosureHeapRelation.keepsRelease code)
    (EmbeddedClosureHeapRelation.keepsPreserveTarget code) nextRecursive

/--
**A decrement of an owned local in front of closure applications.**
`countedDecLocalsRecursiveWith` at the further entry premise of `ClosureCountedRecursive`, for
every code map `code`: a nonpersistent single decrement `dec x 1 false false none` where every
state with `fact` has the owned locals `x :: owned` `LocalsReady` on a heap below its frontier
(`ready`) and binds `x`, if to a heap object, to a single-threaded one (`single`), followed by a
body with a `ClosureCountedRecursive` simulation at `nextFact`, has one at `fact`. The count
decides the branch at run time (the store of `rc - 1` above 1, the cascade at 1); the closure
blocks carry over both (`EmbeddedClosureHeapRelation.keepsDecrement`, `.keepsRelease`,
`.keepsPreserveTarget`). The other premises are those of `countedDecLocalsRecursive`.
-/
theorem closureDecLocalsRecursive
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
    {ids : CtorReleaseHeaderClight.Identifiers}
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
    {objectId : FVarId}
    {owned : List FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {code : Name → Value}
    (ready :
      ∀ {source : Runtime.State}, fact source →
        CertiLean.Runtime.LocalsReady source (objectId :: owned) ∧ source.HeapBelowNext)
    (single :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object references,
            source.heap address = some object ∧
              object.header.references = .singleThreaded references)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            CertiLean.Runtime.LocalsReady later owned → later.HeapBelowNext →
              nextFact later)
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact
      (.dec objectId 1 false false none next) :=
  countedDecLocalsRecursiveWith (certified := certified) decrementRefinement
    checkedProgramInput release objectLayout namesNodup functionNames ready single includes
    transport
    (EmbeddedClosureHeapRelation.keepsDecrement code)
    (EmbeddedClosureHeapRelation.keepsRelease code)
    (EmbeddedClosureHeapRelation.keepsPreserveTarget code) nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
