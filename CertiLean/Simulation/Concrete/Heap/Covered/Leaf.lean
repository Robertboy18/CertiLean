/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Prim
public import CertiLean.Simulation.Contract.OwnedBigRun

/-!
# Covered steps with big-number leaves

The covered fact `CoveredFact` asks `State.CascadeHeap`: every counted object is a single-threaded
constructor. After a `Nat` or `Int` extern the heap may hold a fresh big number, so the covered
steps are needed at `LeafCovered`, whose heap condition `State.LeafCascade` also admits
single-threaded big numbers (`Heap/CoveredPrim.lean`). This module gives counted steps of the
covered route at `LeafCovered` for the values of the owned locals and the frame, with a further
entry premise `extra`, for every program, function, continuation, result relation, frame, list of
owned locals and following Clight code:

* `LocatedEntryRelation.coveredLeafDecCallRecursiveWith`: `dec x 1 c false none` of an owned
  local, when every entry with `extra` ties its heap to a headed ghost (`MpzGhost.Ties`): the
  object of `x`, and the objects that its release reaches, may be big numbers
  (`DecrementReadyAt.of_leafCascade`), and the decrement keeps `LeafCovered`
  (`LeafCovered.decrement`).
* `LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith`: `dec x 1 c false (some n)` of an
  owned local with `n < 2 ^ 32`, emitted as `lean_dec_ref_known(x, n)`, under the same tie and an
  `extra` that erasures and frees keep too: the release may reach big numbers
  (`ReleaseReady.of_leafCascade`) and frees them under their headers (`MpzGhost.Ties.mpzHeaders`),
  and the decrement keeps `LeafCovered` (`LeafCovered.decrementKnown`).
* `LocatedEntryRelation.coveredLeafIncRecursiveWith`: `inc x n c false` with `n ≤ LEAN_RC_INC_MAX`
  adds `n` owned copies of `x`.
* `LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith`: a projection `let y := x.i` with an
  object result type, `y` borrowed.
* `LocatedEntryRelation.coveredLeafNaturalLetRecursiveWith`,
  `LocatedEntryRelation.coveredLeafScalarLiteralLetRecursiveWith`,
  `LocatedEntryRelation.coveredLeafBoxedScalarLetRecursiveWith` and
  `LocatedEntryRelation.coveredLeafUnboxLetRecursiveWith`: a `let` of a `Nat` literal below
  `UInt32.size`, of an unboxed scalar literal, of a boxed scalar, or of an unboxed scalar; the new
  local holds no reference.

The facts of the stores and of the constructor `let` at `LeafCovered`, and the step of the latter:

* `LeafCovered.scalarSet` and `LeafCovered.usizeSet`: a scalar or machine-word store keeps
  `LeafCovered` for the values of the owned locals and the frame.
* `LeafCovered.constructorLet`: a constructor `let y := ctor info xs` with a runtime field, whose
  arguments are owned locals of object type, keeps `LeafCovered` with `y` in the place of its
  arguments; it is `CoveredFact.constructorLet_kindHeap` at big-number leaves.
* `LocatedEntryRelation.coveredLeafConstructorLetRecursiveWith`: the counted step of such a
  constructor `let` followed by the stores into the new object
  (`countedReferenceConstructorLetStripRecursiveWith` with these facts).

The scalar `if` and `switch` and the persistent `inc` and `dec` keep the state, so at
`LeafCovered` they are the steps of every fact:
`LocatedEntryRelation.countedScalarIfTailRecursiveWith` and
`LocatedEntryRelation.countedScalarSwitchSelectedRecursiveWith` at the arm fact of the block,
`LocatedEntryRelation.persistentIncRecursiveWith` and
`LocatedEntryRelation.persistentDecRecursiveWith`. A `return` asks no further premise: it is
`LocatedEntryRelation.countedReturnRecursive` with `extra` added
(`LocatedRecursiveWith.append_entryPremises`).

The call `let` at `LeafCovered` is `LocatedEntryRelation.coveredKindCallLetRecursiveWith` at
`Payload.Leaf` (`Heap/Covered/Fact.lean`): its entry premise at that kind is the one of
`LeafCovered`, by definition. Not proved here: the switch of `CoveredFact` to
`State.LeafCascade`.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A scalar store keeps `LeafCovered` for the values of the owned locals `owned` and the frame:
the cells keep their headers and synchronous children (`OwnedLocalsCovered.scalarSet`,
`ChildrenPresent.scalarSet`), and the kinds of their payloads (`State.KindHeap.scalarSet`). -/
theorem LeafCovered.scalarSet {frame : List Value} {owned : List Lean.FVarId}
    {state later : State} {byteOrder : ByteOrder} {object value : Value}
    {wordIndex offset : Nat} {type : Lean.Expr}
    (holds : LeafCovered (owned.filterMap state.read ++ frame) state)
    (step : ScalarSet byteOrder object wordIndex offset value type state later) :
    LeafCovered (owned.filterMap later.read ++ frame) later :=
  ⟨OwnedLocalsCovered.scalarSet holds.1 step, holds.2.1.scalarSet step,
    State.KindHeap.scalarSet (kind := Payload.Leaf) holds.2.2
      (fun _ _ _ => Or.inl ⟨_, _, _, rfl⟩) step⟩

/-- A machine-word store keeps `LeafCovered` for the values of the owned locals `owned` and the
frame: the cells keep their headers and synchronous children (`OwnedLocalsCovered.usizeSet`,
`ChildrenPresent.usizeSet`), and the kinds of their payloads (`State.KindHeap.usizeSet`). -/
theorem LeafCovered.usizeSet {frame : List Value} {owned : List Lean.FVarId}
    {state later : State} {object value : Value} {index : Nat}
    (holds : LeafCovered (owned.filterMap state.read ++ frame) state)
    (step : USizeSet object index value state later) :
    LeafCovered (owned.filterMap later.read ++ frame) later :=
  ⟨OwnedLocalsCovered.usizeSet holds.1 step, holds.2.1.usizeSet step,
    State.KindHeap.usizeSet (kind := Payload.Leaf) holds.2.2
      (fun _ _ _ => Or.inl ⟨_, _, _, rfl⟩) step⟩

/-- A nonpersistent single decrement with a known object count of the value of the first owned
local `objectId` keeps `LeafCovered` for the other owned locals `kept` and the frame, and is a
synchronous release of the value: the object of `objectId` and the objects that its release reaches
may be big numbers (`ReleaseReady.of_leafCascade`), the owned locals and the children are
`OwnedLocalsCovered.decrementKnownWith`, and the kinds `State.LeafCascade.release`. -/
theorem LeafCovered.decrementKnown {frame : List Value} {objectId : Lean.FVarId}
    {kept : List Lean.FVarId} {state later : State} {value : Value} {check : Bool} {objects : Nat}
    (holds : LeafCovered ((objectId :: kept).filterMap state.read ++ frame) state)
    (read : state.read objectId = some value)
    (step : ReferenceDecrement value 1 check false (some objects) state later) :
    LeafCovered (kept.filterMap later.read ++ frame) later ∧
      ∃ rest, SynchronousRelease [value] state rest later := by
  obtain ⟨kept', children, rest, release⟩ :=
    OwnedLocalsCovered.decrementKnownWith (frame := frame) (objectId := objectId) (kept := kept)
      holds.1 holds.2.1
      (fun _ heap => ReleaseReady.of_leafCascade (frame := frame) (owned := objectId :: kept)
        holds.1 List.mem_cons_self (heap ▸ read) holds.2.1 holds.2.2) read step
  exact ⟨⟨kept', children, State.LeafCascade.release release holds.2.2⟩, rest, release⟩

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {next : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat} {frame : List CertiLean.Runtime.Value}

/--
**The covered `lean_dec` with big-number leaves.**
A nonpersistent `dec x 1 check false none` of an owned local `x`, emitted as `lean_dec(x)` or
`lean_dec_ref(x)`, extends a simulation of its continuation `next` under the entry premises
`CountsReady headroom`, `LeafCovered` for the other owned locals `kept` and the frame, and `extra`
to one of the `dec` under `CountsReady headroom`, `LeafCovered` for the owned locals `owned` and
the frame, and `extra`, when every entry with `extra` ties its heap to the headed ghost
`ghost.headed` (`ties`) and `extra` is kept by count writes, releases and target-only activity.
Every such entry is `DecrementReadyAt x` with big numbers (`DecrementReadyAt.of_leafCascade`): the
object of `x` and the objects that its release reaches may be big numbers. The decrement keeps
`LeafCovered` (`LeafCovered.decrement`). The step is `countedDecCallAtRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafDecCallRecursiveWith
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
    {ghost : MpzGhost} {objectId : FVarId} {check : Bool} {owned kept : List FVarId}
    (reorder : owned.Perm (objectId :: kept))
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered (kept.filterMap sourceState.read ++ frame)
              sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) :=
  LocatedEntryRelation.countedDecCallAtRecursiveWith (certified := certified)
    (fact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (kept.filterMap sourceState.read ++ frame) sourceState)
    (fun holds extraHolds =>
      DecrementReadyAt.frees <| DecrementReadyAt.of_leafCascade (frame := frame)
        (owned := owned) holds.1
        (reorder.symm.mem_iff.mp List.mem_cons_self) holds.2.1 holds.2.2 (ties extraHolds))
    includes decrementRefinement checkedProgramInput header functionNames
    (fun holds read step =>
      CertiLean.Runtime.LeafCovered.decrement
        ⟨CertiLean.Runtime.OwnedLocalsCovered.perm (frame := frame) holds.1 reorder, holds.2.1,
          holds.2.2⟩
        read step)
    extraDecrement extraRelease extraPreserve (fun closures => nomatch closures) nextRecursive

/--
**The covered `lean_dec_ref_known` with big-number leaves.**
A nonpersistent single decrement `dec x 1 check false (some objects)` of an owned local `x` with
`objects < 2 ^ 32`, emitted as `lean_dec_ref_known(x, objects)`, extends a simulation of its
continuation `next` under the entry premises `CountsReady headroom`, `LeafCovered` for the other
owned locals `kept` and the frame, and `extra` to one of the `dec` under `CountsReady headroom`,
`LeafCovered` for the owned locals `owned` and the frame, and `extra`, when every entry with `extra`
ties its heap to the headed ghost `ghost.headed` (`ties`) and `extra` is kept by count writes,
releases, erasures, frees and target-only activity. The worklist of the object of `x` is
`ReleaseReady` with big numbers (`ReleaseReady.of_leafCascade`), the headers of the big numbers are
`MpzGhost.Ties.mpzHeaders`, and the decrement keeps `LeafCovered` (`LeafCovered.decrementKnown`).
The step is `countedDecKnownCallAtRecursiveWith` at `closures := false` and `bigs := true`.
-/
theorem LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {ghost : MpzGhost} {objectId : FVarId} {check : Bool} {objects : Nat}
    {owned kept : List FVarId} (fit : objects < 2 ^ 32) (reorder : owned.Perm (objectId :: kept))
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered (kept.filterMap sourceState.read ++ frame)
              sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false (some objects) next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) :=
  LocatedEntryRelation.countedDecKnownCallAtRecursiveWith (certified := certified)
    (closures := false) (bigs := true)
    (fact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (kept.filterMap sourceState.read ++ frame) sourceState)
    includes decrementRefinement checkedProgramInput header directTarget functionNames fit
    (fun holds read =>
      CertiLean.Runtime.ReleaseReady.of_leafCascade (frame := frame) (owned := owned) holds.1
        (reorder.symm.mem_iff.mp List.mem_cons_self) read holds.2.1 holds.2.2)
    (fun holds read step =>
      (CertiLean.Runtime.LeafCovered.decrementKnown
        ⟨CertiLean.Runtime.OwnedLocalsCovered.perm (frame := frame) holds.1 reorder, holds.2.1,
          holds.2.2⟩
        read step).1)
    extraDecrement extraRelease extraErase extraFree extraPreserve
    (fun closures => nomatch closures) (fun _ _ _ _ extraHolds => (ties extraHolds).mpzHeaders)
    nextRecursive

/--
**The covered `lean_inc` with big-number leaves.**
A nonpersistent `inc x n check false` with `n ≤ LEAN_RC_INC_MAX` of a local `x` extends a
simulation of its continuation `next` under the entry premises `CountsReady headroom`,
`LeafCovered` for `n` copies of `x` in front of the owned locals `owned` and the frame, and `extra`
to one of the `inc` under `CountsReady (headroom + n)`, `LeafCovered` for `owned` and the frame,
and `extra`, when the pair of an increment and its count write keeps `extra` (`extraKeeps`). The
step is `countedIncRecursiveWith`; its transport is `OwnedLocalsCovered.increment`,
`ChildrenPresent.increment` and `State.KindHeap.increment`, whose room is the `CountsFit n` that
the step supplies.
-/
theorem LocatedEntryRelation.coveredLeafIncRecursiveWith
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {count : Nat} {check : Bool} {owned : List FVarId}
    (small : count ≤ 0x10000)
    (extraKeeps : KeepsIncrementZero extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered
              ((List.replicate count objectId ++ owned).filterMap sourceState.read ++ frame)
              sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.inc objectId count check false next) clightTail root
      (entryPremises :=
        [CountsReady (headroom + count), fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) :=
  LocatedEntryRelation.countedIncRecursiveWith (certified := certified) includes
    checkedProgramInput header directTarget functionNames
    (fact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.LeafCovered
        ((List.replicate count objectId ++ owned).filterMap sourceState.read ++ frame)
        sourceState)
    small
    (fun holds read step fits =>
      ⟨CertiLean.Runtime.OwnedLocalsCovered.increment (frame := frame) holds.1 read step,
        holds.2.1.increment step,
        CertiLean.Runtime.State.KindHeap.increment (kind := CertiLean.Runtime.Payload.Leaf)
          holds.2.2 step fun address object references _ lookup single => by
            have room := fits address object lookup
            rw [single] at room
            exact room⟩)
    extraKeeps nextRecursive

/--
**The covered projection `let` with big-number leaves.**
A projection `let y := x.i` with an object result type, when no owned local has the name of `y`
(`fresh`), extends a simulation of its continuation `next` under the entry premises
`CountsReady headroom`, `LeafCovered` for the owned locals and the frame, and `extra` to one of
the `let` under the same entry premises, at the projection identifiers of the generated-main
inline header, when `extra` carries over the call of `lean_ctor_get` and the assignment of its
result (`extraTransport`). `y` is borrowed: the transport is `OwnedLocalsCovered.write`,
`ChildrenPresent.write` and `State.KindHeap.write`. The step is
`countedProjectionLetRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {owned : List FVarId} (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration},
        LocatedEntryRelation program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection directContext
            lowered.function lowered.stringTable functionContinuation loweringState targetLocals
            targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
            clightTail root →
          ∀ outcome : LetCallOutcome program runtime
              Program.GeneratedMainInlineHeader.identifiers.projection targetLocals allocation
              sourceState sourceState targetMemory destination value,
            targetMemory.PreservesExistingBlocks outcome.callMemory →
            extra allocation sourceState targetMemory →
              extra outcome.laterAllocation (sourceState.write declaration.fvarId value)
                outcome.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
              sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) :=
  LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq functionNames
    compatibility valueShape objectType
    (fact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState)
    (nextFact := fun sourceState =>
      CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState)
    (fun holds _ _ =>
      ⟨CertiLean.Runtime.OwnedLocalsCovered.write (frame := frame) holds.1 fresh,
        holds.2.1.write _ _,
        CertiLean.Runtime.State.KindHeap.write (kind := CertiLean.Runtime.Payload.Leaf)
          holds.2.2 _ _⟩)
    extraTransport nextRecursive

/-- A constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are the owned
locals `consumed` of object type, keeps `LeafCovered` for the values of the owned locals and the
frame, from a state with no unboxed scalar in an owned local of object type
(`ObjectLocalsBoxed`), with `y` an owned local in the place of `consumed` (the other owned locals
are `kept`): `CoveredFact.constructorLet_kindHeap` at big-number leaves (`Payload.Leaf`). -/
theorem _root_.CertiLean.Runtime.LeafCovered.constructorLet
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state)
    (boxed : ObjectLocalsBoxed directContext owned state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    CertiLean.Runtime.LeafCovered
      ((declaration.fvarId :: kept).filterMap
          (CertiLean.Runtime.State.read
            ((Runtime.model primitives).write evaluatedState declaration.fvarId value)) ++ frame)
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) :=
  CoveredFact.constructorLet_kindHeap (kind := CertiLean.Runtime.Payload.Leaf) valueShape
    arguments_eq reference objectTypes reorder fresh holds (fun _ _ _ => Or.inl ⟨_, _, _, rfl⟩)
    boxed evaluation

/--
**The covered constructor `let` with big-number leaves.**
A constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are the owned
locals `consumed` of object type, followed by the front chain of scalar and `size_t` stores into
the new object (`ScalarSetChain.strip`), extends a simulation of the rest under the entry premises
`CountsReady headroom`, `LeafCovered` for `y`, the other owned locals `kept` and the frame, and
`extra` to one of the `let` under `CountsReady headroom`, `LeafCovered` for the owned locals
`owned` and the frame, and `extra`, when `extra` is kept by the allocation (`extraTransport`), by
count writes (`keepsStore`) and by target-only activity (`keepsPreserve`). The constructor `let`
keeps `LeafCovered` (`LeafCovered.constructorLet`), and so do the stores (`LeafCovered.scalarSet`,
`LeafCovered.usizeSet`). The step is `countedReferenceConstructorLetStripRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafConstructorLetRecursiveWith
    {functionDeclaration : Decl .impure}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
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
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (room : 1 + headroom < 2 ^ 31)
    (extraTransport :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value)
              laterMemory)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (ScalarSetChain.strip declaration.fvarId next) [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered
              ((declaration.fvarId :: kept).filterMap sourceState.read ++ frame) sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState,
          extra]) :=
  LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveWith includes
    setterIncludes ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader setters
    littleEndian valueShape reference room
    (fun holds typed evaluation =>
      CertiLean.Runtime.LeafCovered.constructorLet valueShape arguments_eq reference
        objectTypes reorder fresh holds typed.objectLocalsBoxed evaluation)
    extraTransport keepsStore keepsPreserve CertiLean.Runtime.LeafCovered.scalarSet
    CertiLean.Runtime.LeafCovered.usizeSet nextRecursive

/--
**The covered `Nat` literal `let` with big-number leaves.**
A `let x := n` of a `Nat` literal below `UInt32.size` with an object type, where no owned local
has the name of `x`, extends a simulation of its continuation `next` under the entry premises
`CountsReady headroom`, `LeafCovered` for `x`, the owned locals `owned` and the frame, and `extra`
to one of the `let` under `CountsReady headroom`, `LeafCovered` for `owned` and the frame, and
`extra`, when `extra` carries over the target step of every such `let` (`extraTransport`): the
value of `x` is a tagged scalar, which owns no reference (`naturalLet_unheaped`). The step is
`countedNaturalLetRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafNaturalLetRecursiveWith
    {functionDeclaration : Decl .impure}
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal)) (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    {owned : List FVarId} (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
            root →
          ∀ edge : NaturalLetEdge program runtime primitives literalHeader projectionIds
              directContext lowered.function lowered.stringTable functionContinuation
              executionContinuation loweringState targetLocals targetTemps allocation
              targetMemory sourceJoins sourceState declaration next literal clightTail root,
            extra allocation sourceState targetMemory →
              extra edge.execution.targetExecution.laterAllocation
                (sourceState.write declaration.fvarId (.tagged literal))
                edge.execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail (root := root)
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered
              ((declaration.fvarId :: owned).filterMap sourceState.read ++ frame) sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      (root := root)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState,
          extra]) :=
  LocatedEntryRelation.countedNaturalLetRecursiveWith environment literalHeader literalRefinement
    valueShape range objectType
    (fun holds evaluation => by
      obtain ⟨rfl, unheaped⟩ := naturalLet_unheaped literalRefinement valueShape range evaluation
      exact
        ⟨CertiLean.Runtime.OwnedLocalsCovered.writeOwned (frame := frame) holds.1 fresh
            unheaped,
          holds.2.1.write _ _,
          CertiLean.Runtime.State.KindHeap.write (kind := CertiLean.Runtime.Payload.Leaf)
            holds.2.2 _ _⟩)
    extraTransport nextRecursive

/--
**The covered scalar literal `let` with big-number leaves.**
A `let x := l` of an unboxed scalar literal (`UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`),
where no owned local has the name of `x`, extends a simulation of its continuation `next` under
the entry premises `CountsReady headroom`, `LeafCovered` for `x`, the owned locals `owned` and the
frame, and `extra` to one of the `let` under `CountsReady headroom`, `LeafCovered` for `owned` and
the frame, and `extra`, when `extra` carries over the target step of every such `let`
(`extraTransport`): the `let` keeps the state and the value of `x` is a scalar, which owns no
reference (`scalarLiteralLet_unheaped`). The step is `countedScalarLiteralLetRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafScalarLiteralLetRecursiveWith
    {functionDeclaration : Decl .impure}
    (environment : ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    {owned : List FVarId} (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
            root →
          ∀ edge : ScalarLiteralEdge program runtime primitives projectionIds directContext
              lowered.function lowered.stringTable functionContinuation loweringState
              targetLocals targetTemps allocation targetMemory sourceJoins sourceState
              declaration next literal clightTail root,
            extra allocation sourceState targetMemory →
              extra allocation (sourceState.write declaration.fvarId
                  (scalarLiteralSourceValue literal))
                edge.execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail (root := root)
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered
              ((declaration.fvarId :: owned).filterMap sourceState.read ++ frame) sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      (root := root)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState,
          extra]) :=
  LocatedEntryRelation.countedScalarLiteralLetRecursiveWith (certified := certified) environment
    literalRefinement valueShape scalarLiteral
    (fun holds evaluation => by
      obtain ⟨rfl, unheaped⟩ :=
        scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
      exact
        ⟨CertiLean.Runtime.OwnedLocalsCovered.writeOwned (frame := frame) holds.1 fresh
            unheaped,
          holds.2.1.write _ _,
          CertiLean.Runtime.State.KindHeap.write (kind := CertiLean.Runtime.Payload.Leaf)
            holds.2.2 _ _⟩)
    extraTransport nextRecursive

/--
**The covered boxed-scalar `let` with big-number leaves.**
A `let x := v` of a value that lowers to `lean_box(index)` for an index below `2 ^ 31`, with an
object type, where no owned local has the name of `x`, extends a simulation of its continuation
`next` under the entry premises `CountsReady headroom`, `LeafCovered` for `copies + 1` copies of
`x`, the owned locals `owned` and the frame, and `extra` to one of the `let` under `CountsReady
headroom`, `LeafCovered` for `owned` and the frame, and `extra`, when `extra` carries over the
target step of every such `let` (`extraTransport`): the value of `x` is a tagged scalar, which may
be owned any number of times (`OwnedLocalsCovered.writeOwnedShared`). The step is
`countedBoxedScalarLetRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafBoxedScalarLetRecursiveWith
    {functionDeclaration : Decl .impure}
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value) (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    {owned : List FVarId} (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    {copies : Nat}
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
            root →
          ∀ edge : BoxedScalarLetEdge program runtime primitives boxHeader projectionIds
              directContext lowered.function lowered.stringTable functionContinuation
              executionContinuation loweringState targetLocals targetTemps allocation
              targetMemory sourceJoins sourceState declaration next clightTail index root,
            extra allocation sourceState targetMemory →
              extra edge.execution.targetExecution.laterAllocation
                (sourceState.write declaration.fvarId (.tagged index))
                edge.execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered
              ((List.replicate copies declaration.fvarId ++ declaration.fvarId :: owned).filterMap
                  sourceState.read ++ frame)
              sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState,
          extra]) :=
  LocatedEntryRelation.countedBoxedScalarLetRecursiveWith environment boxHeader literalRefinement
    valueShape fit objectType
    (fun holds evaluation => by
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact
        ⟨CertiLean.Runtime.OwnedLocalsCovered.writeOwnedShared (frame := frame) holds.1 fresh
            (by nofun) _,
          holds.2.1.write _ _,
          CertiLean.Runtime.State.KindHeap.write (kind := CertiLean.Runtime.Payload.Leaf)
            holds.2.2 _ _⟩)
    extraTransport nextRecursive

/--
**The covered unbox `let` with big-number leaves.**
A `let y := unbox x` at a scalar unbox type (`scalar`, `ScalarUnbox`), where no owned local has
the name of `y`, extends a simulation of its continuation `next` under the entry premises
`CountsReady headroom`, `LeafCovered` for `y`, the owned locals `owned` and the frame, and `extra`
to one of the `let` under `CountsReady headroom`, `LeafCovered` for `owned` and the frame, and
`extra`, at the projection identifiers of the generated-main inline header, when `extra` carries
over every call outcome of the `let` (`extraTransport`): the unbox keeps the state and gives a
scalar, which owns no reference (`unboxLet_unheaped`). The step is `countedUnboxLetRecursiveWith`.
-/
theorem LocatedEntryRelation.coveredLeafUnboxLetRecursiveWith
    {declaration : LetDecl .impure} {valueId : FVarId} {type : Expr} {surface : Surface.CType}
    {destinationClightType : Clight.CType}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (scalar : ScalarUnbox type surface destinationClightType)
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = type)
    {owned : List FVarId} (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration},
        LocatedEntryRelation program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection directContext
            lowered.function lowered.stringTable functionContinuation loweringState targetLocals
            targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
            clightTail root →
          ∀ outcome : LetCallOutcome program runtime
              Program.GeneratedMainInlineHeader.identifiers.projection targetLocals allocation
              sourceState sourceState targetMemory destination value,
            targetMemory.PreservesExistingBlocks outcome.callMemory →
              extra allocation sourceState targetMemory →
                extra outcome.laterAllocation (sourceState.write declaration.fvarId value)
                  outcome.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail (root := root)
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ =>
            CertiLean.Runtime.LeafCovered
              ((declaration.fvarId :: owned).filterMap sourceState.read ++ frame) sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail (root := root)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState,
          extra]) :=
  LocatedEntryRelation.countedUnboxLetRecursiveWith certificate functionNames boxing scalar
    valueShape declarationType
    (fun holds evaluation =>
      ⟨CertiLean.Runtime.OwnedLocalsCovered.writeOwned (frame := frame) holds.1 fresh
          (unboxLet_unheaped boxing valueShape evaluation).2,
        holds.2.1.write _ _,
        CertiLean.Runtime.State.KindHeap.write (kind := CertiLean.Runtime.Payload.Leaf)
          holds.2.2 _ _⟩)
    extraTransport nextRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
