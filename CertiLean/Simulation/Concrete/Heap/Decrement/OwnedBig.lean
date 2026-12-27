/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Decrement.Mpz
public import CertiLean.Simulation.Contract.OwnedBig

/-!
# The counted `lean_dec` of owned locals beside big numbers

The counted steps of the external decrement `dec x 1 c false none` (`lean_dec(x)` when `c`,
`lean_dec_ref(x)` otherwise) at the source fact that a list of owned locals is
`OwnedLocalsReady owned borrowed` and a list of locals `bigs` holds big numbers
(`State.DropsBig bigs`), the fact of a body that drops both owned objects and big numbers:

* `LocatedEntryRelation.countedDecOwnedRecursiveWith`: the decrement of the owned local `x`
  heading the owned locals, whose continuation has the other owned locals and no borrowed one
  (`DecrementReady.of_ownedLocalsReady`, `OwnedLocalsReady.decrementOwned`,
  `State.DropsBig.decrement`).
* `LocatedEntryRelation.countedDecBigRecursiveWith`: the decrement of a local `x` of `bigs`, whose
  continuation has the same fact, when the entry premise `extra` ties the heap to a headed ghost
  of big numbers (`DecrementReadyAt.of_dropsBig`, `OwnedLocalsReady.decrementBig`,
  `State.DropsBig.decrement`).

Both are `LocatedEntryRelation.countedDecCallAtRecursiveWith` at these facts and hold for every
program, function, continuation, result relation, list of locals and check flag.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

section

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
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {headroom : Nat}
    {closures : Bool}
    {owned borrowed bigs : List FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)

include includes decrementRefinement checkedProgramInput header functionNames extraDecrement
  extraRelease extraPreserve closureHeap

/--
**The counted `lean_dec` of an owned local beside big numbers.**
The decrement `dec x 1 c false none` of the owned local `x` heading the owned locals, emitted as
`lean_dec(x)` or `lean_dec_ref(x)` and lowered to the external declarations of the runtime header,
extends a simulation of its continuation `next` under the entry premises `CountsReady headroom`,
the fact that `owned` is `OwnedLocalsReady` with no borrowed local and `bigs` holds big numbers
(`State.DropsBig bigs`), and `extra`, to one of the `dec` under `CountsReady headroom`, the same
fact at `x :: owned` and `borrowed`, and `extra`. The object of `x` is single-threaded, so its
final count is `1` with a ready worklist (`DecrementReady.of_ownedLocalsReady`); the release
leaves the other owned locals ready (`OwnedLocalsReady.decrementOwned`) and keeps the big numbers
(`State.DropsBig.decrement`). The other premises are those of `countedDecCallAtRecursiveWith`. It
holds for every program, function, continuation, result relation, list of locals and check flag.
-/
theorem countedDecOwnedRecursiveWith
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.OwnedLocalsReady owned [] sourceState closures ∧
              sourceState.DropsBig bigs, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.OwnedLocalsReady (objectId :: owned) borrowed sourceState closures ∧
            sourceState.DropsBig bigs, extra]) :=
  countedDecCallAtRecursiveWith (bigs := false) (scalars := false)
    (fact := fun sourceState =>
      CertiLean.Runtime.OwnedLocalsReady (objectId :: owned) borrowed sourceState closures ∧
        sourceState.DropsBig bigs)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.OwnedLocalsReady owned [] sourceState closures ∧
        sourceState.DropsBig bigs)
    (fun holds _ =>
      DecrementReadyAt.frees <|
        DecrementReady.readyAt (DecrementReady.of_ownedLocalsReady holds.1 (List.mem_cons_self ..))
          _ _)
    includes decrementRefinement checkedProgramInput header functionNames
    (fun holds read decrement =>
      ⟨holds.1.decrementOwned read decrement, holds.2.decrement decrement⟩)
    extraDecrement extraRelease extraPreserve closureHeap nextRecursive

/--
**The counted `lean_dec` of a big number beside owned locals.**
The decrement `dec x 1 c false none` of a local `x` of `bigs`, emitted as `lean_dec(x)` or
`lean_dec_ref(x)` and lowered to the external declarations of the runtime header, extends a
simulation of its continuation `next` under the entry premises `CountsReady headroom`, the fact
that `owned` and `borrowed` are `OwnedLocalsReady` and `bigs` holds big numbers
(`State.DropsBig bigs`), and `extra`, to one of the `dec` under the same entry premises, when every
entry with `extra` ties its heap to the headed ghost `ghost.headed` (`ties`, the second half of
`MpzTied`). At its final count the object of `x` is a big number with the header of a big number
(`DecrementReadyAt.of_dropsBig`); the decrement keeps the owned locals
(`OwnedLocalsReady.decrementBig`) and the big numbers (`State.DropsBig.decrement`). The other
premises are those of `countedDecCallAtRecursiveWith`. It holds for every program, function,
continuation, result relation, list of locals and check flag.
-/
theorem countedDecBigRecursiveWith
    {ghost : MpzGhost}
    (member : objectId ∈ bigs)
    (ties :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState closures ∧
              sourceState.DropsBig bigs, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState closures ∧
            sourceState.DropsBig bigs, extra]) :=
  countedDecCallAtRecursiveWith (bigs := false) (scalars := false)
    (fact := fun sourceState =>
      CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState closures ∧
        sourceState.DropsBig bigs)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState closures ∧
        sourceState.DropsBig bigs)
    (fun holds extraHolds =>
      DecrementReadyAt.frees (DecrementReadyAt.of_dropsBig (cells := []) (ties extraHolds) holds.2
        member))
    includes decrementRefinement checkedProgramInput header functionNames
    (fun holds read decrement =>
      ⟨holds.1.decrementBig holds.2 member read decrement, holds.2.decrement decrement⟩)
    extraDecrement extraRelease extraPreserve closureHeap nextRecursive

end

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
