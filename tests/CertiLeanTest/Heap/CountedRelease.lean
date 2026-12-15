/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.Counted
import CertiLean.Runtime.Contract.Drops
import CertiLean.Runtime.Contract.Increment
import CertiLean.Simulation.Concrete.Data.ReleaseMpz
import CertiLean.Simulation.Concrete.Heap.CountedRelease
import CertiLean.Simulation.Concrete.Heap.CountedSet

/-!
# Counted bodies with a final or non-final `lean_dec_ref` or `lean_dec`

`releaseReturnBody x y` is `dec x; return y`, the tail of `roundTrip (x : UInt32) : UInt32 :=
field (mkPair x)` as Lean 4.35 emits it (`lean_dec_ref(x_9); return x_10;`, checked with
`certilean_record` in `CertiLeanTest.Heap.RoundTrip`).

* `releaseReturnBody_counted`: at every state where `x` reads a constructor of single-threaded
  count 1 whose object fields are tagged (`TaggedCell x`, the pair of two `lean_box_uint32`
  results on a 64-bit target), the body returns with `CountsReady` at the entry headroom, with
  no floor on the count of `x` (`countedDecReleaseRecursive`, `countedReturnRecursive`).
* `checkedReleaseReturnBody_counted`: the same for `lean_dec(x); return y`
  (`countedCheckedDecReleaseRecursive`).
* `checkedBigReleaseReturnBody_counted`: `lean_dec(x); return y` at every state where every heap
  object that `x` reads is a big number, of any count (`BigCell x`), under the tie of a headed
  framed ghost (`MpzTied ghost.headed entry`, the invariant of the contract route): the count
  decides at run time between the store of `rc - 1`, the store of a thread-shared count word
  raised by one, the free of the big number, whose header the headed ghost gives, and, at count 0
  or on a stuck count, no write (`countedCheckedDecMpzRecursiveWith`).
* `checkedBigReleaseTwiceReturnBody_counted`: `lean_dec(x); lean_dec(y); return r`, the drops of
  two owned `Nat` arguments, at every state with `BigCell x` and `BigCell y` under the same tie:
  the first drop keeps `BigCell y` (`ReferenceDecrement.payloads`, `MpzKept.of_payloads`,
  `MpzKept.bigAt`), whether or not `x` and `y` read the same object.
* `checkedDropsTwiceReturnBody_counted`: the same body at every state with `State.DropsBig [x, y]`
  (every heap object that `x` or `y` reads is a big number, at an address below the frontier),
  at the one fact `State.DropsBig [x, y]` before and after the first drop
  (`State.DropsBig.decrement`), whether the first drop frees the object of `y` or not.
* `pairReleaseBody_counted`: two `UInt32` boxes, a constructor of the two boxes, `lean_dec_ref`
  of the constructor and the return, from every entry with `CountsReady`, with no other fact and
  no floor: the final `dec` frees the constructor the body allocated (`countedBoxLetRecursive`,
  `countedReferenceConstructorLetRecursive`, `countedDecReleaseRecursive`).
* `releaseReturnBody_shared`, `checkedReleaseReturnBody_shared`: the same two bodies from every
  state where `x` reads, if a heap object, one of single-threaded count above 1 (`SharedCell x`),
  with no floor (`countedDecSharedRecursive`, `countedCheckedDecSharedRecursive`).
* `not_cascade_of_closureCell`: a final `dec x` of a closure has no counted step, since the
  release premise of both steps asks for a constructor.
* `fieldsCell_scalarSet_mpzKept`, `fieldsCell_usizeSet_mpzKept`, `fieldsCell_increment_mpzKept`:
  a scalar field write and a machine-word field write into a constructor, next to a big number,
  and an increment of the big number keep the big numbers (`ScalarSet.mpzKept`,
  `USizeSet.mpzKept`, `Increment.payloads` with `MpzKept.of_payloads`).
* `fieldsCell_setIncrement_mpzKept`: the two steps one after the other keep the big numbers
  (`MpzKept.trans`), and so does no step (`MpzKept.refl`).
* `fieldsCell_write_mpzKept`: a local write keeps the big numbers (`State.write_mpzKept`), and
  the big number stays at its address (`MpzKept.bigAt`).
* `fieldsCell_allocate_lookup`: an allocation keeps the big number of `fieldsCell`
  (`State.allocate_lookup_of_below`), whose heap is below its frontier
  (`fieldsCell_heapBelowNext`).
* `fieldsCell_allocate_bigAt`: the least big natural, allocated after the objects of
  `fieldsCell`, is `State.BigAt` its address (`Source.Model.NatRep.bigAt`).
* `fieldsCell_write_dropsBig`: the write of the big number of `fieldsCell` to `x` gives
  `State.DropsBig [x]` (`State.DropsBig.write`), and an allocation keeps it
  (`State.DropsBig.allocate`).
* `closedPrims_keepsBig`: the closed calls over the source primitives with the `Array` calls of
  a module without `del` (here the empty module), the calls of the source claim, keep the heap
  below its frontier, the big numbers below the frontier and the locals
  (`Primitives.KeepsBig.closedCall`, `Primitives.KeepsBig.withArrayCalls`,
  `Source.Model.prims_keepsBig`): the premise of `CertiLean.Exec.keepsBig` holds.
* `let_dropsBig`: every `let` of a local `y` over the same primitives keeps the heap below its
  frontier and `State.DropsBig [x]` (`State.DropsBig.letPreserves`): the premise of the step
  lemmas at the invariant `State.HeapBelowNext ∧ State.DropsBig drops`.
* `dropsInvariant_premises`: the premises `incKeeps`, `scalarKeeps`, `usizeKeeps` and `lets` of
  `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` hold at the invariant
  `State.HeapBelowNext ∧ State.DropsBig drops` (`dropsInvariant drops`) over primitives that keep
  the big numbers, for every body whose `let` destinations have names that no local of `drops`
  has; `fieldsCell_dropsInvariant`: the invariant holds at a state with a big number at `x`, and
  the premises hold for a body without `let` over the primitives of `closedPrims_keepsBig`.
* `fieldsCell_enter_dropsInvariant`: the entry of a callee whose parameter `x` is bound to the
  big number of `fieldsCell` in its fresh frame has that invariant at `[x]`
  (`State.DropsBig.of_enter_bindParams`); `fieldsCell_enter_cell_dropsInvariant`: so does the
  entry of a callee whose second parameter `p`, which it does not drop, is bound to the
  constructor cell of `fieldsCell`, not a big number (`State.BigParams` at `[x]`);
  `dropsInvariant_entryInvariant`: for every caller
  state whose arguments are big numbers, the premise `entryInvariant` of
  `ClightCallRunAt.of_locatedRecursiveOn_warm` holds at that invariant for every `good`.
* `dropsInvariant_decs`: at that invariant and the tie `MpzTied ghost.headed entry` of the
  headed ghost of a framed ghost, every local of `drops` has what the step of a checked drop
  `lean_dec(x)` of `x` takes (`LocatedEntryRelation.countedCheckedDecMpzRecursiveWith`): the
  tie, its laws of a count write and of a release, the big number at every heap address that
  `x` reads, and the invariant after every reference decrement.

The counted results are level (1) operational refinements.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Heap.CountedRelease

/-- `dec x 1 false false none; return y`. -/
def releaseReturnBody (objectId resultId : FVarId) : Code .impure :=
  .dec objectId 1 false false none (.return resultId)

/-- `x` reads, if a heap object, a constructor of single-threaded count 1 whose object fields
are tagged. -/
def TaggedCell (objectId : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∀ address, source.read objectId = some (.heap address) →
    ∃ object objectFields usizeFields scalarBytes,
      source.heap address = some object ∧
        object.header.references = .singleThreaded 1 ∧
        object.payload = .constructor objectFields usizeFields scalarBytes ∧
        ∀ field ∈ objectFields, ∃ payload, field = .tagged payload

/--
`releaseReturnBody x y` returns with `CountsReady headroom` from every state with
`TaggedCell x` (`countedDecReleaseRecursive`, `countedReturnRecursive`), when `y` has the
representation of `returnType`, on a runtime that includes the reference-count layer.
-/
theorem releaseReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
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
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (TaggedCell objectId)
      (releaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedDecReleaseRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release includes
    objectLayout namesNodup functionNames
    (fun holds read => by
      obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, tagged⟩ :=
        holds _ read
      exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
        CertiLean.Runtime.KeptFields.of_tagged tagged⟩)
    (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- `dec x 1 true false none; return y`, emitted as `lean_dec(x); return y;`. -/
def checkedReleaseReturnBody (objectId resultId : FVarId) : Code .impure :=
  .dec objectId 1 true false none (.return resultId)

/--
`checkedReleaseReturnBody x y` returns with `CountsReady headroom` from every state with
`TaggedCell x`, where `x` may also be tagged (`countedCheckedDecReleaseRecursive`,
`countedReturnRecursive`), when `y` has the representation of `returnType`, on a runtime that
includes the adapted `lean_is_scalar` and the reference-count layer.
-/
theorem checkedReleaseReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom headroom
      (TaggedCell objectId) (checkedReleaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedCheckedDecReleaseRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release includes
    objectLayout namesNodup functionNames
    (fun holds read => by
      obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, _, payload, tagged⟩ :=
        holds _ read
      exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, payload,
        CertiLean.Runtime.KeptFields.of_tagged tagged⟩)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- Every heap object that `x` reads is a big number, of any count. -/
def BigCell (objectId : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∀ address object, source.read objectId = some (.heap address) →
    source.heap address = some object → ∃ value, object.payload = .mpz value

/--
`checkedReleaseReturnBody x y` returns with `CountsReady headroom` from every state with
`BigCell x` and the tie `MpzTied ghost.headed entry` of the headed ghost of a framed ghost
(`countedCheckedDecMpzRecursiveWith`, `countedReturnRecursive`), when `y` has the
representation of `returnType`: a tagged `x` takes the scalar path of `lean_dec`, a big number of
single-threaded count above 1 the store of `rc - 1`, one of thread-shared count above 1 the store
of the count word raised by one in `lean_dec_ref_cold`, one of count 1 (single-threaded or
thread-shared) the free of its block, whose header the headed ghost gives
(`MpzGhost.Ties.mpzHeader`), an uncounted one the zero-count path of `lean_dec_ref` and a stuck
one the return of `lean_dec_ref_cold` on the drop band, which both write nothing.
-/
theorem checkedBigReleaseReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program (IsScalarRuntimeLayer.extend base) primitives
          ids.projection executionContinuation.callContinuation targetLocals rootAllocation
          headroom))
      (checkedReleaseReturnBody objectId resultId)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => BigCell objectId sourceState,
          MpzTied ghost.headed entry]) :=
  LocatedEntryRelation.countedCheckedDecMpzRecursiveWith (certified := certified)
    (nextFact := fun _ => True) (ghost := ghost) decrementRefinement checkedProgramInput release
    includes objectLayout namesNodup functionNames (fun tied => tied.2)
    (fun holds read lookup => holds _ _ read lookup)
    (fun _ _ _ => trivial) (framed.headed.keepsDecrement entry)
    (framed.headed.keepsRelease entry) (framed.headed.keepsPreserveTarget entry)
    (by
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      exact withEntryPremises_append [_]
        (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom)
          reservedValid rootAvoids rootBelow localsUnreserved located))

/-- `dec x; dec y; return r`, the two checked drops of owned `Nat` arguments before a return. -/
def checkedReleaseTwiceReturnBody (firstId objectId resultId : FVarId) : Code .impure :=
  .dec firstId 1 true false none (checkedReleaseReturnBody objectId resultId)

/--
`checkedReleaseTwiceReturnBody x y r` returns with `CountsReady headroom` from every state with
`BigCell x`, `BigCell y` and the tie `MpzTied ghost.headed entry` of the headed ghost of a framed
ghost (`countedCheckedDecMpzRecursiveWith` twice): the first drop keeps the payload of every
object it leaves (`ReferenceDecrement.payloads`) and the reading of `y`, so `BigCell y` holds
after it, whatever `x` and `y` read, the same object or two.
-/
theorem checkedBigReleaseTwiceReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {firstId objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program (IsScalarRuntimeLayer.extend base) primitives
          ids.projection executionContinuation.callContinuation targetLocals rootAllocation
          headroom))
      (checkedReleaseTwiceReturnBody firstId objectId resultId)
      (entryPremises :=
        [CountsReady headroom,
          fun _ sourceState _ => BigCell firstId sourceState ∧ BigCell objectId sourceState,
          MpzTied ghost.headed entry]) :=
  LocatedEntryRelation.countedCheckedDecMpzRecursiveWith (certified := certified)
    (nextFact := fun sourceState => BigCell objectId sourceState) (ghost := ghost)
    decrementRefinement checkedProgramInput release includes objectLayout namesNodup
    functionNames (fun tied => tied.2) (fun holds read lookup => holds.1 _ _ read lookup)
    (fun holds _ decrement address _ read lookup =>
      (CertiLean.Runtime.MpzKept.of_payloads decrement.payloads).bigAt
        (fun before beforeLookup =>
          holds.2 address before ((decrement.preserves_read objectId).symm.trans read)
            beforeLookup)
        lookup)
    (framed.headed.keepsDecrement entry) (framed.headed.keepsRelease entry)
    (framed.headed.keepsPreserveTarget entry)
    (checkedBigReleaseReturnBody_counted decrementRefinement checkedProgramInput release includes
      objectLayout namesNodup functionNames ready framed entry)

/--
`checkedReleaseTwiceReturnBody x y r` returns with `CountsReady headroom` from every state with
`State.DropsBig [x, y]` and the tie `MpzTied ghost.headed entry` of the headed ghost of a framed
ghost (`countedCheckedDecMpzRecursiveWith` twice): the fact gives the big number of every heap
object that `x` or `y` reads, and the first drop keeps the fact (`State.DropsBig.decrement`),
whatever `x` and `y` read, the same object or two, and whether the first drop frees it or not.
-/
theorem checkedDropsTwiceReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {firstId objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program (IsScalarRuntimeLayer.extend base) primitives
          ids.projection executionContinuation.callContinuation targetLocals rootAllocation
          headroom))
      (checkedReleaseTwiceReturnBody firstId objectId resultId)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => sourceState.DropsBig [firstId, objectId],
          MpzTied ghost.headed entry]) :=
  LocatedEntryRelation.countedCheckedDecMpzRecursiveWith (certified := certified)
    (nextFact := fun sourceState => sourceState.DropsBig [firstId, objectId]) (ghost := ghost)
    decrementRefinement checkedProgramInput release includes objectLayout namesNodup
    functionNames (fun tied => tied.2) (fun big read lookup => (big (.head _) read).2 lookup)
    (fun big _ decrement => big.decrement decrement)
    (framed.headed.keepsDecrement entry) (framed.headed.keepsRelease entry)
    (framed.headed.keepsPreserveTarget entry)
    (LocatedEntryRelation.countedCheckedDecMpzRecursiveWith (certified := certified)
      (nextFact := fun _ => True) (ghost := ghost) decrementRefinement checkedProgramInput
      release includes objectLayout namesNodup functionNames (fun tied => tied.2)
      (fun big read lookup => (big (.tail _ (.head _)) read).2 lookup)
      (fun _ _ _ => trivial) (framed.headed.keepsDecrement entry)
      (framed.headed.keepsRelease entry) (framed.headed.keepsPreserveTarget entry)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom)
            reservedValid rootAvoids rootBelow localsUnreserved located)))

/-- `x` reads, if a heap object, one of single-threaded count above 1. -/
def SharedCell (objectId : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∀ address, source.read objectId = some (.heap address) →
    ∃ object references,
      source.heap address = some object ∧
        object.header.references = .singleThreaded references ∧ 1 < references

/--
`releaseReturnBody x y` returns with `CountsReady headroom` from every state with
`SharedCell x`, with no floor (`countedDecSharedRecursive`, `countedReturnRecursive`), when `y`
has the representation of `returnType`: the `lean_dec_ref` takes its non-final path.
-/
theorem releaseReturnBody_shared
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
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
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (SharedCell objectId)
      (releaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedDecSharedRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release objectLayout
    namesNodup functionNames (fun holds read => holds _ read) (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/--
`checkedReleaseReturnBody x y` returns with `CountsReady headroom` from every state with
`SharedCell x`, where `x` may also be tagged, with no floor (`countedCheckedDecSharedRecursive`,
`countedReturnRecursive`), when `y` has the representation of `returnType`, on a runtime that
includes the adapted `lean_is_scalar`.
-/
theorem checkedReleaseReturnBody_shared
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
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
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom headroom
      (SharedCell objectId) (checkedReleaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedCheckedDecSharedRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release objectLayout
    namesNodup functionNames (fun holds read => holds _ read) (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- `x` reads a closure object. -/
def ClosureCell (objectId : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∃ address object function arity fixedArgs,
    source.read objectId = some (.heap address) ∧ source.heap address = some object ∧
      object.payload = .closure function arity fixedArgs

/--
At every fact that admits a state where `x` reads a closure, the `cascade` premise of
`countedDecReleaseRecursive` and `countedCheckedDecReleaseRecursive` fails: the final `dec x` of a
closure has no counted step. The same holds for every object kind other than a constructor, since
the premise asks for the payload `.constructor`.
-/
theorem not_cascade_of_closureCell {objectId : FVarId}
    {fact : CertiLean.Runtime.State → Prop} {source : CertiLean.Runtime.State}
    (holds : fact source) (closure : ClosureCell objectId source) :
    ¬ ∀ {source : CertiLean.Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object objectFields usizeFields scalarBytes,
            source.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              CertiLean.Runtime.KeptFields source objectFields := by
  intro cascade
  obtain ⟨address, object, function, arity, fixedArgs, read, lookup, payload⟩ := closure
  obtain ⟨found, objectFields, usizeFields, scalarBytes, foundLookup, _, foundPayload, _⟩ :=
    cascade holds read
  rw [lookup] at foundLookup
  cases foundLookup
  rw [payload] at foundPayload
  cases foundPayload

/-- `let a := box x; let b := box y; let p := ctor info [a, b]; dec p; return z`: the boxes and
the constructor of `mkPairBody` followed by the final `lean_dec_ref` and the return of
`releaseReturnBody`, in one body. -/
def pairReleaseBody (firstBox secondBox pairDeclaration : LetDecl .impure) (resultId : FVarId) :
    Code .impure :=
  .let firstBox (.let secondBox (.let pairDeclaration
    (.dec pairDeclaration.fvarId 1 false false none (.return resultId))))

/-- `x` reads a tagged value. -/
def TaggedLocal (fvarId : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∃ payload, source.read fvarId = some (.tagged payload)

/-- A `UInt32` box keeps the state and returns a tagged value. -/
theorem box_uint32_tagged {primitives : CertiLean.Runtime.Primitives}
    (boxing : CertiLean.Runtime.BoxingRefinement primitives) {declaration : LetDecl .impure}
    {valueId : FVarId} (valueShape : declaration.value = .box ImpureType.uint32 valueId)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∃ payload, value = .tagged payload := by
  rw [valueShape] at evaluation
  obtain ⟨_, -, boxed⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp evaluation
  generalize typeEq : ImpureType.uint32 = type at boxed
  cases boxing.box _ _ _ _ _ boxed <;>
    first
    | exact ⟨rfl, _, rfl⟩
    | simp [ImpureType.uint32, ImpureType.uint64, ImpureType.usize, ImpureType.float,
        ImpureType.float32] at typeEq

/-- After `let p := ctor info [a, b]` of a constructor with an object, `usize` or scalar field from
a state where `a` and `b` read tagged values, `p` reads a constructor of single-threaded count 1
whose object fields are tagged. -/
theorem taggedCell_of_constructor {primitives : CertiLean.Runtime.Primitives}
    {declaration : LetDecl .impure} {info : CtorInfo} {firstId secondId : FVarId}
    (valueShape : declaration.value = .ctor info #[.fvar firstId, .fvar secondId])
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (first : TaggedLocal firstId state) (second : TaggedLocal secondId state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    TaggedCell declaration.fvarId
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rw [valueShape] at evaluation
  obtain ⟨values, arguments, allocation⟩ :=
    (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  obtain ⟨firstPayload, firstRead⟩ := first
  obtain ⟨secondPayload, secondRead⟩ := second
  change EvalArgs _ _ [.fvar firstId, .fvar secondId] values at arguments
  rcases arguments with _ | ⟨(_ | firstValue), _ | ⟨(_ | secondValue), _ | _⟩⟩
  change CertiLean.Runtime.State.read state firstId = _ at firstValue
  change CertiLean.Runtime.State.read state secondId = _ at secondValue
  rw [firstRead] at firstValue
  rw [secondRead] at secondValue
  cases firstValue
  cases secondValue
  replace allocation :=
    CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  simp only [CertiLean.Runtime.State.allocateConstructor, CertiLean.Runtime.State.allocate,
    Prod.mk.injEq] at allocation
  obtain ⟨rfl, rfl⟩ := allocation
  intro address read
  simp only [Runtime.model, CertiLean.Runtime.State.write, CertiLean.Runtime.State.read,
    ↓reduceIte, Option.some.injEq, CertiLean.Runtime.Value.heap.injEq] at read
  subst read
  refine ⟨_, _, _, _, CertiLean.Runtime.Heap.insert_self _ _ _, rfl, rfl, ?_⟩
  intro field member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, rfl⟩
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, rfl⟩
  cases member

/--
**A pair built and released in one body.** For every runtime that includes the
specialized-boxing, constructor and reference-count layers, `pairReleaseBody` (two `UInt32`
boxes, a constructor of the two boxes, `lean_dec_ref` of the constructor and the return) has a
counted simulation that returns (`CountedReturnRecursive`) from every entry with `CountsReady
headroom`, with no other fact and no floor, to `CountsReady headroom` after the return
(`countedBoxLetRecursive` twice, `countedReferenceConstructorLetRecursive`,
`countedDecReleaseRecursive`, `countedReturnRecursive`). The final `dec` frees the new
constructor, whose count is `1` and whose fields are tagged (`taggedCell_of_constructor`); the
boxes have distinct names, a count `1` has room for `headroom`, and `z` has the representation of
`returnType`.
-/
theorem pairReleaseBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (boxingLayer : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorLayer : ConstructorRuntimeLayer.Includes runtime program ids.projection)
    (referenceLayer : RefCountRuntimeLayer.Includes runtime)
    (environment :
      ErasedLetProgramEnvironment certified program runtime
        functionDeclaration directContext lowered.function)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {firstBox secondBox pairDeclaration : LetDecl .impure} {firstId secondId resultId : FVarId}
    (firstShape : firstBox.value = .box ImpureType.uint32 firstId)
    (secondShape : secondBox.value = .box ImpureType.uint32 secondId)
    (distinct : firstBox.fvarId.name ≠ secondBox.fvarId.name)
    {info : CtorInfo}
    (pairShape :
      pairDeclaration.value = .ctor info #[.fvar firstBox.fvarId, .fvar secondBox.fvarId])
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (fun _ => True)
      (pairReleaseBody firstBox secondBox pairDeclaration resultId) :=
  LocatedEntryRelation.countedBoxLetRecursive (certified := certified)
    (nextFact := TaggedLocal firstBox.fvarId) boxingLayer scalarBoxHeader
    environment.checkedProgramInput environment.functionNames boxing littleEndian firstShape room
    (fun _ evaluation => by
      obtain ⟨_, payload, rfl⟩ := box_uint32_tagged boxing firstShape evaluation
      exact ⟨payload, by simp [Runtime.model, CertiLean.Runtime.State.write,
        CertiLean.Runtime.State.read]⟩)
    (LocatedEntryRelation.countedBoxLetRecursive (certified := certified)
      (nextFact := fun state =>
        TaggedLocal firstBox.fvarId state ∧ TaggedLocal secondBox.fvarId state)
      boxingLayer scalarBoxHeader environment.checkedProgramInput environment.functionNames
      boxing littleEndian secondShape room
      (fun first evaluation => by
        obtain ⟨rfl, payload, rfl⟩ := box_uint32_tagged boxing secondShape evaluation
        obtain ⟨firstPayload, firstRead⟩ := first
        exact ⟨⟨firstPayload, by
            rw [← firstRead]
            exact CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ distinct⟩,
          payload, by simp [Runtime.model, CertiLean.Runtime.State.write,
            CertiLean.Runtime.State.read]⟩)
      (LocatedEntryRelation.countedReferenceConstructorLetRecursive (certified := certified)
        (nextFact := TaggedCell pairDeclaration.fvarId)
        constructorLayer environment.checkedProgramInput environment.directContext_eq
        environment.functionNames objectSetHeader pairShape reference room
        (fun tagged evaluation =>
          taggedCell_of_constructor pairShape reference tagged.1 tagged.2 evaluation)
        (LocatedEntryRelation.countedDecReleaseRecursive (certified := certified)
          (nextFact := fun _ => True) decrementRefinement environment.checkedProgramInput
          release referenceLayer objectLayout namesNodup environment.functionNames
          (fun holds read => by
            obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
              tagged⟩ := holds _ read
            exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
              CertiLean.Runtime.KeptFields.of_tagged tagged⟩)
          (fun _ _ _ => trivial)
          (LocatedEntryRelation.countedReturnRecursive resultId ready
            (Nat.le_refl headroom)))))

/-- A state whose heap holds, at address 0, a constructor of count 1 with no object field, one
machine-word field and one scalar byte, and a big number of count 1 at address 1. -/
def fieldsCell : CertiLean.Runtime.State where
  locals := fun _ => none
  heap := (CertiLean.Runtime.Heap.empty.insert 0
      { header := { references := .singleThreaded 1, tag := 0, other := 0 }
        payload := .constructor [] [0] [0] }).insert 1
      { header := { references := .singleThreaded 1, tag := 0, other := 0 }
        payload := .mpz 5 }
  next := 2

/-- The write of the `UInt8` 5 into the scalar byte of the constructor of `fieldsCell` keeps the
big numbers (`ScalarSet.mpzKept`); the premise of `ScalarSet.mpzKept` holds at this step. -/
theorem fieldsCell_scalarSet_mpzKept :
    ∃ later, CertiLean.Runtime.ScalarSet .little (.heap 0) 1 0 (.scalar (.uint8 5))
        (.const ``UInt8 []) fieldsCell later ∧ CertiLean.Runtime.MpzKept fieldsCell later :=
  let set : CertiLean.Runtime.ScalarSet .little (.heap 0) 1 0 (.scalar (.uint8 5))
      (.const ``UInt8 []) fieldsCell _ :=
    .constructor rfl rfl rfl rfl rfl (by decide)
  ⟨_, set, set.mpzKept⟩

/-- The write of the machine word 7 into the machine-word field of the constructor of
`fieldsCell` keeps the big numbers (`USizeSet.mpzKept`); the premise of `USizeSet.mpzKept` holds
at this step. -/
theorem fieldsCell_usizeSet_mpzKept :
    ∃ later, CertiLean.Runtime.USizeSet (.heap 0) 0 (.scalar (.usize 7)) fieldsCell later ∧
      CertiLean.Runtime.MpzKept fieldsCell later :=
  let set : CertiLean.Runtime.USizeSet (.heap 0) 0 (.scalar (.usize 7)) fieldsCell _ :=
    .constructor rfl rfl (by decide) (by decide)
  ⟨_, set, set.mpzKept⟩

/-- The increment by 1 of the big number of `fieldsCell` keeps the big numbers
(`Increment.payloads`, `MpzKept.of_payloads`); the premise of `Increment.payloads` holds at this
step. -/
theorem fieldsCell_increment_mpzKept :
    ∃ later, CertiLean.Runtime.Increment (.heap 1) 1 true false fieldsCell later ∧
      CertiLean.Runtime.MpzKept fieldsCell later :=
  let increment : CertiLean.Runtime.Increment (.heap 1) 1 true false fieldsCell _ := .heap rfl
  ⟨_, increment, .of_payloads increment.payloads⟩

/-- The scalar field write of `fieldsCell_scalarSet_mpzKept` followed by the increment of the big
number keeps the big numbers (`MpzKept.trans`; the premises of `MpzKept.trans` hold at these two
steps), as does the empty run (`MpzKept.refl`). -/
theorem fieldsCell_setIncrement_mpzKept :
    ∃ middle later,
      CertiLean.Runtime.ScalarSet .little (.heap 0) 1 0 (.scalar (.uint8 5))
          (.const ``UInt8 []) fieldsCell middle ∧
        CertiLean.Runtime.Increment (.heap 1) 1 true false middle later ∧
          CertiLean.Runtime.MpzKept fieldsCell later ∧
            CertiLean.Runtime.MpzKept fieldsCell fieldsCell :=
  let set : CertiLean.Runtime.ScalarSet .little (.heap 0) 1 0 (.scalar (.uint8 5))
      (.const ``UInt8 []) fieldsCell _ :=
    .constructor rfl rfl rfl rfl rfl (by decide)
  let increment : CertiLean.Runtime.Increment (.heap 1) 1 true false _ _ := .heap rfl
  ⟨_, _, set, increment, set.mpzKept.trans (.of_payloads increment.payloads),
    .refl fieldsCell⟩

/-- The write of the big number at address 1 to the local `x` of `fieldsCell` keeps the big
numbers (`State.write_mpzKept`), and the big number is still at address 1 after it
(`MpzKept.bigAt`). -/
theorem fieldsCell_write_mpzKept :
    CertiLean.Runtime.MpzKept fieldsCell (fieldsCell.write ⟨`x⟩ (.heap 1)) ∧
      ∀ ⦃object⦄, (fieldsCell.write ⟨`x⟩ (.heap 1)).heap 1 = some object →
        ∃ number, object.payload = .mpz number :=
  let kept := CertiLean.Runtime.State.write_mpzKept fieldsCell ⟨`x⟩ (.heap 1)
  ⟨kept, kept.bigAt fun _ lookup => by cases lookup; exact ⟨5, rfl⟩⟩

/-- Every object of `fieldsCell` lies below its `next` (2). -/
theorem fieldsCell_heapBelowNext : fieldsCell.HeapBelowNext := fun address _ lookup => by
  show address < 2
  simp only [fieldsCell, CertiLean.Runtime.Heap.insert, CertiLean.Runtime.Heap.empty]
    at lookup
  split at lookup
  · subst_vars; decide
  · split at lookup
    · subst_vars; decide
    · cases lookup

/-- The allocation of a big number 7 keeps the big number 5 at address 1 of `fieldsCell`
(`State.allocate_lookup_of_below`). -/
theorem fieldsCell_allocate_lookup :
    ∃ found, (fieldsCell.allocate
        { header := { references := .singleThreaded 1, tag := 0, other := 0 }
          payload := .mpz 7 }).1.heap 1 = some found ∧ found.payload = .mpz 5 :=
  ⟨_, CertiLean.Runtime.State.allocate_lookup_of_below fieldsCell_heapBelowNext _ rfl, rfl⟩

/-- The least big natural `Source.Model.bound`, allocated after the objects of `fieldsCell`, is
`State.BigAt` its address 2 (`Source.Model.NatRep.bigAt`): the state is below its frontier
(`State.allocate_heapBelowNext`) and the object at address 2 represents the natural. -/
theorem fieldsCell_allocate_bigAt :
    (fieldsCell.allocate
        { header := { references := .singleThreaded 1, tag := 0, other := 0 }
          payload := .mpz (Int.ofNat CertiLean.Source.Model.bound) }).1.BigAt 2 :=
  CertiLean.Source.Model.NatRep.bigAt
    (fieldsCell.allocate_heapBelowNext _ fieldsCell_heapBelowNext)
    (.inr ⟨Nat.le_refl _, 2, _, rfl, rfl, rfl⟩)

/-- The write of the big number at address 1 to the local `x` of `fieldsCell`, which binds no
local, gives `State.DropsBig [x]` (`State.DropsBig.write`; its premise holds since address 1 is
below the frontier 2 and holds the big number 5), and the allocation of a big number 7 keeps it
(`State.DropsBig.allocate`). -/
theorem fieldsCell_write_dropsBig :
    ((fieldsCell.write ⟨`x⟩ (.heap 1)).allocate
        { header := { references := .singleThreaded 1, tag := 0, other := 0 }
          payload := .mpz 7 }).1.DropsBig [⟨`x⟩] :=
  have unbound : fieldsCell.DropsBig [⟨`x⟩] := fun _ _ _ read => by
    simp [fieldsCell, CertiLean.Runtime.State.read] at read
  have written := unbound.write fun _ _ _ _ value => by
    cases value
    exact ⟨by decide, fun _ lookup => by cases lookup; exact ⟨5, rfl⟩⟩
  written.allocate _

/-- The closed calls of the empty module over the source primitives with the `Array` calls keep
the big numbers below the frontier and the locals (`Primitives.KeepsBig.closedCall` at
`Source.Model.prims_keepsBig` and `Primitives.KeepsBig.withArrayCalls`; every body of the empty
module is `del`-free). -/
theorem closedPrims_keepsBig :
    ({ CertiLean.Source.Model.prims with
        call :=
          CertiLean.Source.closedCall
            (rt := CertiLean.Runtime.model CertiLean.Source.Model.prims) []
            CertiLean.Source.Model.prims.withArrayCalls.call CertiLean.Source.Model.enter
            CertiLean.Source.Model.leave } : CertiLean.Runtime.Primitives).KeepsBig :=
  CertiLean.Source.Model.prims_keepsBig.closedCall (P := [])
    CertiLean.Source.Model.prims_keepsBig.withArrayCalls.call (fun _ member => nomatch member)
    fun _ _ _ _ _ called => called

/-- Every `let` of a local `y` over the source primitives with the `Array` calls keeps the heap
below its frontier and the big numbers at the local `x` (`State.DropsBig.letPreserves`): no local
of `[x]` has the name `y`. -/
theorem let_dropsBig {declaration : LetDecl .impure} (named : declaration.fvarId = ⟨`y⟩) :
    LetPreserves (fun state => state.HeapBelowNext ∧ state.DropsBig [⟨`x⟩])
      CertiLean.Source.Model.prims.withArrayCalls declaration :=
  CertiLean.Runtime.State.DropsBig.letPreserves
    CertiLean.Source.Model.prims_keepsBig.withArrayCalls fun _ member => by
      rw [List.mem_singleton.mp member, named]
      decide

/-- The invariant of the checked drops of the locals `drops` on the source states: the heap is
below its frontier and `State.DropsBig drops`. -/
abbrev dropsInvariant (drops : List FVarId) : Option (CertiLean.Runtime.State → Prop) :=
  some fun state => state.HeapBelowNext ∧ state.DropsBig drops

/-- The premises `incKeeps`, `scalarKeeps`, `usizeKeeps` and `lets` of
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` hold at the invariant of the checked drops
of `drops`: an increment (`Increment.keepsBigBelow`), a scalar store (`ScalarSet.keepsBigBelow`)
and a `size_t` store (`USizeSet.keepsBigBelow`) keep the heap below its frontier, the big numbers
and the locals (`State.KeepsBigBelow.dropsBig`), and over primitives that keep the big numbers
every `let` of a body whose destination has a name that no local of `drops` has keeps the
invariant (`State.DropsBig.letPreserves`). -/
theorem dropsInvariant_premises {primitives : CertiLean.Runtime.Primitives}
    (primitivesKeep : primitives.KeepsBig) {drops : List FVarId} {code : Code .impure}
    (fresh :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ objectId ∈ drops,
        objectId.name ≠ declaration.fvarId.name) :
    (∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds (dropsInvariant drops) source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds (dropsInvariant drops) later) ∧
      (∀ {source later : CertiLean.Runtime.State}
          {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
          {type : Expr},
          InvariantHolds (dropsInvariant drops) source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
                sourceValue type source later →
              InvariantHolds (dropsInvariant drops) later) ∧
      (∀ {source later : CertiLean.Runtime.State}
          {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
          InvariantHolds (dropsInvariant drops) source →
            CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
              InvariantHolds (dropsInvariant drops) later) ∧
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith (dropsInvariant drops) primitives declaration :=
  ⟨fun holds step => step.keepsBigBelow.dropsBig holds,
    fun holds set => set.keepsBigBelow.dropsBig holds,
    fun holds set => set.keepsBigBelow.dropsBig holds,
    fun declaration member =>
      CertiLean.Runtime.State.DropsBig.letPreserves primitivesKeep (fresh declaration member)⟩

/-- The invariant of the checked drops of `[x]` holds after the write of the big number of
`fieldsCell` to `x` and the allocation of a big number 7 (`fieldsCell_write_dropsBig`,
`fieldsCell_heapBelowNext`), and the `lets` premise of `dropsInvariant_premises` holds for the
body `releaseReturnBody x y`, which has no `let`, over the primitives of `closedPrims_keepsBig`. -/
theorem fieldsCell_dropsInvariant :
    InvariantHolds (dropsInvariant [⟨`x⟩])
        ((fieldsCell.write ⟨`x⟩ (.heap 1)).allocate
          { header := { references := .singleThreaded 1, tag := 0, other := 0 }
            payload := .mpz 7 }).1 ∧
      ∀ declaration ∈ ContractLine.countedLets (releaseReturnBody ⟨`x⟩ ⟨`y⟩),
        LetPreservesWith (dropsInvariant [⟨`x⟩])
          { CertiLean.Source.Model.prims with
            call :=
              CertiLean.Source.closedCall
                (rt := CertiLean.Runtime.model CertiLean.Source.Model.prims) []
                CertiLean.Source.Model.prims.withArrayCalls.call CertiLean.Source.Model.enter
                CertiLean.Source.Model.leave } declaration :=
  ⟨⟨(fieldsCell.write ⟨`x⟩ (.heap 1)).allocate_heapBelowNext _ fieldsCell_heapBelowNext,
      fieldsCell_write_dropsBig⟩,
    (dropsInvariant_premises closedPrims_keepsBig (drops := [⟨`x⟩])
      (code := releaseReturnBody ⟨`x⟩ ⟨`y⟩) fun _ member =>
        absurd member List.not_mem_nil).2.2.2⟩

/-- The parameter `x` of type `Nat`. -/
def natParameter : Param .impure :=
  { fvarId := ⟨`x⟩, binderName := `x, type := .const ``Nat [], borrow := false }

/-- The entry of a callee of the one parameter `x`, bound to the big number at address 1 of
`fieldsCell` in the fresh frame of `fieldsCell`, has the invariant of the checked drops of `[x]`
(`State.DropsBig.of_enter_bindParams`): `fieldsCell` is below its frontier, and address 1 is below
the frontier 2 and holds the big number 5. -/
theorem fieldsCell_enter_dropsInvariant :
    ∃ bound,
      CertiLean.bindParams (CertiLean.Runtime.model CertiLean.Source.Model.prims)
          [natParameter] [.heap 1] (CertiLean.Source.Model.enter fieldsCell) = some bound ∧
        InvariantHolds (dropsInvariant [⟨`x⟩]) bound :=
  ⟨_, rfl,
    CertiLean.Runtime.State.DropsBig.of_enter_bindParams (drops := [⟨`x⟩])
      (primitives := CertiLean.Source.Model.prims) (parameters := [natParameter])
      (arguments := [.heap 1]) (state := fieldsCell) rfl fieldsCell_heapBelowNext
      (CertiLean.Runtime.State.BigParams.of_all fun _ member _ value => by
        cases List.mem_singleton.mp member
        cases value
        exact ⟨by decide, fun _ lookup => by cases lookup; exact ⟨5, rfl⟩⟩)⟩

/-- The parameter `p`, of no particular type. -/
def cellParameter : Param .impure :=
  { fvarId := ⟨`p⟩, binderName := `p, type := default, borrow := false }

/-- The entry of a callee of the parameters `x` and `p`, bound to the big number at address 1 of
`fieldsCell` and to the constructor cell at its address 0 in the fresh frame of `fieldsCell`, has
the invariant of the checked drops of `[x]` (`State.DropsBig.of_enter_bindParams`): the arguments
are `State.BigParams` at `[x]`, since only the argument of `x` need be a big number, and the
constructor cell bound to `p` is none. -/
theorem fieldsCell_enter_cell_dropsInvariant :
    ∃ bound,
      CertiLean.bindParams (CertiLean.Runtime.model CertiLean.Source.Model.prims)
          [natParameter, cellParameter] [.heap 1, .heap 0]
          (CertiLean.Source.Model.enter fieldsCell) = some bound ∧
        InvariantHolds (dropsInvariant [⟨`x⟩]) bound :=
  ⟨_, rfl,
    CertiLean.Runtime.State.DropsBig.of_enter_bindParams (drops := [⟨`x⟩])
      (primitives := CertiLean.Source.Model.prims)
      (parameters := [natParameter, cellParameter]) (arguments := [.heap 1, .heap 0])
      (state := fieldsCell) rfl fieldsCell_heapBelowNext fun _ member named _ value => by
        rcases List.mem_cons.mp member with rfl | member
        · cases value
          exact ⟨by decide, fun _ lookup => by cases lookup; exact ⟨5, rfl⟩⟩
        rcases List.mem_cons.mp member with rfl | member
        · obtain ⟨_, dropped, same⟩ := named
          cases List.mem_singleton.mp dropped
          exact absurd same (by decide)
        exact absurd member List.not_mem_nil⟩

/-- The premise `entryInvariant` of `ClightCallRunAt.of_locatedRecursiveOn_warm` at the invariant
of the checked drops of `drops` holds for every `good`, every parameter list and every argument
list each heap address of which is `State.BigAt` in the caller state `state`: the relation of the
caller state with a world gives `State.HeapBelowNext` (`AllocationStateRelation.sourceWellFormed`),
and `State.DropsBig.of_enter_bindParams` gives the invariant at the entry. -/
theorem dropsInvariant_entryInvariant {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {drops : List FVarId} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (bound :
      CertiLean.bindParams (CertiLean.Runtime.model primitives) parameters arguments
        (CertiLean.Source.Model.enter state) = some entryState)
    (big :
      ∀ value ∈ arguments, ∀ ⦃address : CertiLean.Runtime.Address⦄, value = .heap address →
        state.BigAt address) :
    ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
      good allocation state memory → InvariantHolds (dropsInvariant drops) entryState :=
  fun _ _ _ relation _ =>
    CertiLean.Runtime.State.DropsBig.of_enter_bindParams bound
      relation.sourceWellFormed.heapBelowNext (CertiLean.Runtime.State.BigParams.of_all big)

/-- At the invariant of the checked drops of `drops` and the tie `MpzTied ghost.headed entry` of
the headed ghost of a framed ghost, every local `x` of `drops` has the facts of the step of the
checked drop `lean_dec(x)` (`LocatedEntryRelation.countedCheckedDecMpzRecursiveWith`): the tie
gives the headed ghost's tie (`ties`), it is kept by count writes and releases
(`MpzGhost.Framed.keepsDecrement`, `MpzGhost.Framed.keepsRelease` at `MpzGhost.Framed.headed`),
every heap object that `x` reads is a big number (`bigCells`, `State.DropsBig`), and every
reference decrement keeps the invariant (`transport`, `ReferenceDecrement.keepsBigBelow`). -/
theorem dropsInvariant_decs {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {drops : List FVarId} :
    ∀ objectId ∈ drops,
      (∃ tieGhost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          MpzTied ghost.headed entry allocation source memory →
            tieGhost.headed.Ties allocation source.heap memory) ∧
      KeepsDecrement (MpzTied ghost.headed entry) ∧ KeepsRelease (MpzTied ghost.headed entry) ∧
      (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
        {object : CertiLean.Runtime.HeapObject},
        InvariantHolds (dropsInvariant drops) source →
          source.read objectId = some (.heap address) →
            source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool},
        InvariantHolds (dropsInvariant drops) source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            InvariantHolds (dropsInvariant drops) later :=
  fun _ member =>
    ⟨⟨ghost, fun tied => tied.2⟩, framed.headed.keepsDecrement entry,
      framed.headed.keepsRelease entry,
      fun {source} _ _ holds read lookup =>
        ((holds : source.HeapBelowNext ∧ source.DropsBig drops).2 member read).2 lookup,
      fun holds _ decrement => decrement.keepsBigBelow.dropsBig holds⟩

end CertiLeanTest.Heap.CountedRelease

#print axioms CertiLeanTest.Heap.CountedRelease.releaseReturnBody_counted
#print axioms CertiLeanTest.Heap.CountedRelease.checkedReleaseReturnBody_counted
#print axioms CertiLeanTest.Heap.CountedRelease.checkedBigReleaseReturnBody_counted
#print axioms CertiLeanTest.Heap.CountedRelease.checkedBigReleaseTwiceReturnBody_counted
#print axioms CertiLeanTest.Heap.CountedRelease.checkedDropsTwiceReturnBody_counted
#print axioms CertiLeanTest.Heap.CountedRelease.not_cascade_of_closureCell
#print axioms CertiLeanTest.Heap.CountedRelease.dropsInvariant_decs
#print axioms CertiLeanTest.Heap.CountedRelease.box_uint32_tagged
#print axioms CertiLeanTest.Heap.CountedRelease.taggedCell_of_constructor
#print axioms CertiLeanTest.Heap.CountedRelease.pairReleaseBody_counted
#print axioms CertiLeanTest.Heap.CountedRelease.releaseReturnBody_shared
#print axioms CertiLeanTest.Heap.CountedRelease.checkedReleaseReturnBody_shared
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_scalarSet_mpzKept
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_usizeSet_mpzKept
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_increment_mpzKept
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_setIncrement_mpzKept
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_write_mpzKept
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_allocate_lookup
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_write_dropsBig
#print axioms CertiLeanTest.Heap.CountedRelease.closedPrims_keepsBig
#print axioms CertiLeanTest.Heap.CountedRelease.let_dropsBig
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_allocate_bigAt
#print axioms CertiLeanTest.Heap.CountedRelease.dropsInvariant_premises
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_dropsInvariant
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_enter_dropsInvariant
#print axioms CertiLeanTest.Heap.CountedRelease.fieldsCell_enter_cell_dropsInvariant
#print axioms CertiLeanTest.Heap.CountedRelease.dropsInvariant_entryInvariant
