/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Heap.Run
import LeanCodegen.Simulation.Concrete.Heap.ScalarSet

/-!
# Counted framed setters, constructor lets and box lets

`CountedFramedLocatedRecursive … headroom fact code` (`Heap/Counted.lean`) is a framed simulation
of `code` with the further entry premises `CountsReady headroom` and `fact`; the counted `inc` and
`dec` steps are proved in that form there. This module proves the constructor `let`, the box
`let` and the scalar and `size_t` setters in the same form, so one body can mix constructor
allocation, boxing, `sset`/`uset` and counted `inc`/`dec`.

* `CountsReady.allocate_of_relation`: `CountsReady` after a step that allocates one constructor
  object, from the state relation after the step (for the new object) and the agreement of the
  blocks of the earlier objects (`CountsReady.of_agreesAt`).
* `CountsReady.box`: `CountsReady` after a box step whose target side keeps every existing
  block: a tagged box keeps the heap, an allocating box adds one constructor object with count
  `1`.
* `LocalCount objectId references source`: the local `objectId` reads a heap object with the
  single-threaded count `references`. A constructor `let` with a field gives `LocalCount x 1`
  (`LocalCount.constructorLet`), the setters keep it (`LocalCount.scalarSet`,
  `LocalCount.usizeSet`), and an increment of `x` raises the floor of `x` in `CountsAbove`
  (`LocalCount.countsAbove_increment`, from `CountsAbove.increment_raise`), which the counted
  decrements of `Heap/Counted.lean` take.
* `LocatedEntryRelation.countedFramedScalarSetRecursive` and
  `countedFramedUSizeSetRecursive`: `sset` and `uset` through the external setters, from the
  steps `exists_scalarSetStep` and `exists_usizeSetStep`, which keep `CountsReady` (the store is
  past the count word); the scalar area is writable at every related memory
  (`AllocationStateRelation.scalarAreaWritable`).
* `LocatedEntryRelation.countedFramedScalarSetInternalRecursive` and
  `countedFramedUSizeSetInternalRecursive`: the same when the runtime header defines the setters
  as Clight1 functions (`exists_scalarSetInternalStep`, `exists_usizeSetInternalStep`).

  The four setters are stated at every result relation (`CountedLocatedRecursiveWith`,
  `Heap/Run.lean`); at the framed relation `FramedResultRelation … ResultRelation` this is
  `CountedFramedLocatedRecursive`.
* `LocatedEntryRelation.countedReferenceConstructorLetRecursive`:
  `let x := ctor info arguments` for a constructor with at least one field, from the step
  `exists_referenceConstructorStep`, when the new object's count `1` has room for `headroom`, at
  every result relation (`CountedLocatedRecursiveWith`, `Heap/Run.lean`), so it is a step of the
  counted bodies of `Heap/CountedCalls.lean` as well as of the framed form.
* `LocatedEntryRelation.countedBoxLetRecursive`: `let x := box y` for the seven boxed scalar
  types, through the selected `lean_box*` helper (`scalarBoxingExecution`), when an allocated box
  object's count `1` has room for `headroom`, at every result relation.

Every result is a level (1) operational refinement: a recursive basic-block simulation of the
source execution by the Clight execution.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Correspondence
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Simulation.Concrete.Heap

/-! ## Counts after an allocation -/

/--
`CountsReady` after a step that allocates one counted constructor object (`counted`): the later
heap is the earlier one with `object` at `source.next` (`heap_eq`). The new object's count word and
writable `m_rc` field come from the state relation after the step
(`ConstructorHeaderRelation.rcRead`, `AllocationStateRelation.countWritable`) and its room from
`fits`; every earlier object keeps its count
facts, since its block agrees between the two memories (`agrees`) and the world extends.
-/
theorem CountsReady.allocate_of_relation
    {ids laterIds : ProjectionHeaderClight.Identifiers}
    {reserved laterReserved : Block → Prop}
    {headroom : Nat}
    {blockAllocation laterAllocation : BlockAllocation}
    {source later : LeanCodegen.Runtime.State}
    {memory laterMemory : Memory.State}
    {object : LeanCodegen.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (counts : CountsReady headroom blockAllocation source memory)
    (relation : AllocationStateRelation ids reserved blockAllocation source memory)
    (extension : blockAllocation.Extends laterAllocation)
    (agrees :
      ∀ address found, source.heap address = some found →
        memory.AgreesAt laterMemory (blockAllocation.embedding address))
    (laterRelation : AllocationStateRelation laterIds laterReserved laterAllocation later laterMemory)
    (heap_eq : later.heap = (source.allocate object).1.heap)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (fits : object.header.references.IncrementFits headroom)
    (counted : object.header.references ≠ .uncounted) :
    CountsReady headroom laterAllocation later laterMemory := by
  intro address candidate lookup
  rw [heap_eq] at lookup
  by_cases fresh : address = source.next
  · subst fresh
    rw [LeanCodegen.Runtime.State.allocate_lookup] at lookup
    obtain rfl := Option.some.inj lookup
    have laterLookup : later.heap source.next = some object := by
      rw [heap_eq, LeanCodegen.Runtime.State.allocate_lookup]
    exact
      ⟨(laterRelation.constructors _ _ _ _ _ laterLookup payload).headerRead.rcRead, fits,
        laterRelation.countWritable laterLookup payload counted⟩
  · rw [LeanCodegen.Runtime.State.allocate_preserves_lookup _ _ _ fresh] at lookup
    exact counts.of_agreesAt relation extension agrees address candidate lookup

/--
`CountsReady` after a box step (`Runtime.BoxEvaluation`) whose target side keeps every existing
block (`preservation`), in a world that extends the earlier one, from the state relation after
the step (`laterRelation`): a tagged box (`UInt8`, `UInt16`, `UInt32`) keeps the heap
(`CountsReady.preserveTarget`); an allocating box (`UInt64`, `USize`, `Float`, `Float32`) adds
one tag-zero constructor object with count `1`, whose count word and writable `m_rc` field come
from `laterRelation` and whose room for `headroom` is `room` (`CountsReady.allocate_of_relation`).
-/
theorem CountsReady.box
    {ids laterIds : ProjectionHeaderClight.Identifiers}
    {reserved laterReserved : Block → Prop}
    {headroom : Nat}
    {blockAllocation laterAllocation : BlockAllocation}
    {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {type : Expr}
    {input value : LeanCodegen.Runtime.Value}
    {source later : LeanCodegen.Runtime.State}
    {memory laterMemory : Memory.State}
    (counts : CountsReady headroom blockAllocation source memory)
    (relation : AllocationStateRelation ids reserved blockAllocation source memory)
    (extension : blockAllocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory)
    (laterRelation : AllocationStateRelation laterIds laterReserved laterAllocation later laterMemory)
    (evaluation : LeanCodegen.Runtime.BoxEvaluation byteOrder type input source later value)
    (room : 1 + headroom < 2 ^ 31) :
    CountsReady headroom laterAllocation later laterMemory := by
  have agrees :
      ∀ address found, source.heap address = some found →
        memory.AgreesAt laterMemory (blockAllocation.embedding address) :=
    fun _ _ lookup => preservation.agrees _ (relation.heapBlockValid lookup)
  cases evaluation with
  | uint8 | uint16 | uint32 => exact counts.preserveTarget relation extension preservation
  | uint64 | usize | float | float32 =>
    exact counts.allocate_of_relation relation extension agrees laterRelation rfl rfl room (by intro uncounted; cases uncounted)

/-! ## The count of one local -/

/--
`LocalCount objectId references source`: in `source`, the local `objectId` reads a heap object
whose count is the single-threaded `references`.
-/
def LocalCount (objectId : FVarId) (references : Nat) (source : Runtime.State) : Prop :=
  ∃ address object,
    source.read objectId = some (.heap address) ∧
      source.heap address = some object ∧
        object.header.references = .singleThreaded references

namespace LocalCount

/--
`let x := ctor info arguments` of a constructor with an object, `usize` or scalar field gives
`LocalCount x 1`: the allocation puts the new object, whose count is the single-threaded `1`, at
the address that `x` then reads. A constructor with no such field is the boxed scalar
`.tagged info.cidx` (`Runtime.ConstructorAllocation.scalar_iff`), which reads no heap object.
-/
theorem constructorLet {primitives : Runtime.Primitives} {declaration : LetDecl .impure}
    {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : Runtime.State} {value : Runtime.Value}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value
        evaluatedState value) :
    LocalCount declaration.fvarId 1
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rw [valueShape] at evaluation
  obtain ⟨values, -, allocation⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  replace allocation :
      state.allocate (LeanCodegen.Runtime.HeapObject.initialConstructor info values) =
        (evaluatedState, value) :=
    LeanCodegen.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  have stateEq :
      evaluatedState =
        (state.allocate (LeanCodegen.Runtime.HeapObject.initialConstructor info values)).1 :=
    (congrArg Prod.fst allocation).symm
  have valueEq : value = .heap state.next := (congrArg Prod.snd allocation).symm
  subst stateEq valueEq
  refine ⟨state.next, LeanCodegen.Runtime.HeapObject.initialConstructor info values, ?_,
    LeanCodegen.Runtime.State.allocate_lookup state _, rfl⟩
  show
    (LeanCodegen.Runtime.State.write _ declaration.fvarId (.heap state.next)).read
        declaration.fvarId =
      some (.heap state.next)
  simp [LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read]

/-- Replacing a heap object by one with the same count keeps `LocalCount`. -/
theorem replaceObject {objectId : FVarId} {references : Nat} {source : Runtime.State}
    {address : LeanCodegen.Runtime.Address} {object replacement : LeanCodegen.Runtime.HeapObject}
    (count : LocalCount objectId references source)
    (lookup : source.heap address = some object)
    (header : replacement.header.references = object.header.references) :
    LocalCount objectId references (source.replaceObject address replacement) := by
  obtain ⟨candidate, found, read, foundLookup, single⟩ := count
  have laterRead : (source.replaceObject address replacement).read objectId =
      some (.heap candidate) := by
    simpa only [LeanCodegen.Runtime.State.replaceObject_read] using read
  by_cases same : candidate = address
  · subst same
    obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
    exact
      ⟨candidate, replacement, laterRead,
        by simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert],
        header.trans single⟩
  · exact
      ⟨candidate, found, laterRead,
        by
          simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert, same,
            foundLookup],
        single⟩

/-- A scalar setter keeps `LocalCount`: it keeps the header of the object it writes. -/
theorem scalarSet {objectId : FVarId} {references : Nat}
    {byteOrder : LeanCodegen.Runtime.ByteOrder} {object value : Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {source later : Runtime.State}
    (count : LocalCount objectId references source)
    (set :
      LeanCodegen.Runtime.ScalarSet byteOrder object wordIndex offset value type source later) :
    LocalCount objectId references later := by
  cases set with
  | constructor lookup _ _ _ _ _ =>
      exact count.replaceObject lookup (by rw [withScalarBytes_header])

/-- A `size_t` setter keeps `LocalCount`: it keeps the header of the object it writes. -/
theorem usizeSet {objectId : FVarId} {references : Nat} {object value : Runtime.Value}
    {index : Nat} {source later : Runtime.State}
    (count : LocalCount objectId references source)
    (set : LeanCodegen.Runtime.USizeSet object index value source later) :
    LocalCount objectId references later := by
  cases set with
  | constructor lookup _ _ _ =>
      exact count.replaceObject lookup (by rw [withUSizeField_header])

end LocalCount

/--
An increment by `count` of the object at `address`, which a local `objectId` reads and whose
count is the single-threaded `references` with `references + count < 2 ^ 31` (`room`), raises the
floor of `objectId` to any `raised objectId` below `references + count` and keeps every other local
at a floor at most its old one. Without room the count becomes `stuck`, which `CountsAbove`
excludes.
-/
theorem CountsAbove.increment_raise {floor raised : FVarId → Nat} {objectId : FVarId}
    {address : LeanCodegen.Runtime.Address} {object : LeanCodegen.Runtime.HeapObject}
    {references count : Nat} {check : Bool} {source later : Runtime.State}
    (above : CountsAbove floor source)
    (read : source.read objectId = some (.heap address))
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded references)
    (atObject : raised objectId < references + count)
    (others : ∀ fvarId, fvarId ≠ objectId → raised fvarId ≤ floor fvarId)
    (step : LeanCodegen.Runtime.Increment (.heap address) count check false source later)
    (room : references + count < 2 ^ 31) :
    CountsAbove raised later := by
  have kept : CountsAbove floor later := by
    cases step with
    | heap stepLookup =>
        obtain rfl := Option.some.inj (lookup.symm.trans stepLookup)
        refine above.replaceObject lookup (fun _ => Nat.le_refl _) ?_
        intro fvarId n _ found gt
        have same : references = n := by
          have both := single.symm.trans found
          injection both
        refine ⟨n + count, ?_, Nat.lt_of_lt_of_le gt (Nat.le_add_right n count)⟩
        rw [found]
        exact LeanCodegen.Runtime.RefCount.increment_singleThreaded_of_lt (same ▸ room)
  cases step with
  | heap stepLookup =>
      obtain rfl := Option.some.inj (lookup.symm.trans stepLookup)
      intro fvarId candidate positive laterRead
      by_cases same : fvarId = objectId
      · subst same
        have sourceRead : source.read fvarId = some (.heap candidate) := by
          simpa only [LeanCodegen.Runtime.State.replaceObject_read] using laterRead
        rw [read] at sourceRead
        cases sourceRead
        refine
          ⟨object.withReferences (object.header.references.increment count),
            references + count, ?_, ?_, atObject⟩
        · simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert]
        · rw [single]
          exact LeanCodegen.Runtime.RefCount.increment_singleThreaded_of_lt room
      · obtain ⟨found, n, foundLookup, foundSingle, gt⟩ :=
          kept fvarId candidate (Nat.lt_of_lt_of_le positive (others fvarId same)) laterRead
        exact ⟨found, n, foundLookup, foundSingle, Nat.lt_of_le_of_lt (others fvarId same) gt⟩

/--
`CountsAbove.increment_raise` from `LocalCount objectId references`: an increment by `count` of
the value of `objectId`, with `references + count < 2 ^ 31` (`room`), raises its floor to any
`raised objectId < references + count`.
-/
theorem LocalCount.countsAbove_increment {floor raised : FVarId → Nat} {objectId : FVarId}
    {references count : Nat} {check : Bool} {value : Runtime.Value}
    {source later : Runtime.State}
    (localCount : LocalCount objectId references source)
    (above : CountsAbove floor source)
    (read : source.read objectId = some value)
    (atObject : raised objectId < references + count)
    (others : ∀ fvarId, fvarId ≠ objectId → raised fvarId ≤ floor fvarId)
    (step : LeanCodegen.Runtime.Increment value count check false source later)
    (room : references + count < 2 ^ 31) :
    CountsAbove raised later := by
  obtain ⟨address, object, objectRead, lookup, single⟩ := localCount
  obtain rfl : value = .heap address := Option.some.inj (read.symm.trans objectRead)
  exact above.increment_raise objectRead lookup single atObject others step room

namespace LocatedEntryRelation

/-! ## Counted setters -/

section CountedSetters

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

/--
`sset objectId[wordIndex, offset] : type := valueId; next` extends a counted simulation of `next`
at every result relation `resultRelation` (`CountedLocatedRecursiveWith`), at `headroom` and
`nextFact`, to one of the `sset` at `headroom` and `fact`, under the same
execution continuation and frame, for any runtime that includes the scalar-setter layer, when
every source scalar set from a state satisfying `fact` reaches one satisfying `nextFact`
(`transport`). The step (`exists_scalarSetStep`) stores past the count word of the object's block,
so it keeps `CountsReady headroom`; the scalar area of the object is writable at every related
memory (`AllocationStateRelation.scalarAreaWritable`). The other premises are those of
`scalarSetRecursive`.
-/
theorem countedFramedScalarSetRecursive
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (setterHeader :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        ScalarSetHeaderClight.HeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader fieldType)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          LeanCodegen.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.sset objectId wordIndex offset valueId type next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps blockAllocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ _
      located.entry.invariant.state.runtime counts objectId
  obtain ⟨_, childLocated, -, -, laterTyped, storeFrame, laterCounts, _, extend⟩ :=
    exists_scalarSetStep (executionContinuation := executionContinuation)
      includes environment littleEndian setterHeader offsetFit aligned located
      writable sourceTyped objectRead valueRead setStep
  have allocationAvoids : blockAllocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterCounts counts) (transport holds setStep) laterTyped rootExtension
      (rootFrame.trans (storeFrame reserved allocationAvoids)) nextExecution
  exact extend child

/--
`uset objectId[index] := valueId; next` extends a counted simulation of `next` at every result
relation `resultRelation` (`CountedLocatedRecursiveWith`), at `headroom` and `nextFact`, to one of
the `uset` at `headroom` and `fact`, under the same execution
continuation and frame, for any runtime that includes the scalar-setter layer, when every source
`size_t` set from a state satisfying `fact` reaches one satisfying `nextFact` (`transport`). The
step (`exists_usizeSetStep`) keeps `CountsReady headroom` as in
`countedFramedScalarSetRecursive`. The other premises are those of `usizeSetRecursive`.
-/
theorem countedFramedUSizeSetRecursive
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setterHeader :
      USizeSetHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          LeanCodegen.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.uset objectId index valueId next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps blockAllocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ _
      located.entry.invariant.state.runtime counts objectId
  obtain ⟨_, childLocated, -, -, laterTyped, storeFrame, laterCounts, _, extend⟩ :=
    exists_usizeSetStep (executionContinuation := executionContinuation)
      includes environment setterHeader indexFit located writable sourceTyped
      objectRead valueRead setStep
  have allocationAvoids : blockAllocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterCounts counts) (transport holds setStep) laterTyped rootExtension
      (rootFrame.trans (storeFrame reserved allocationAvoids)) nextExecution
  exact extend child

/--
`countedFramedScalarSetRecursive` when the runtime header of the checked program defines the
integer setters as Clight1 functions: the step (`exists_scalarSetInternalStep`) runs the body of
`lean_ctor_set_<type>`, which stores past the count word of the object's block, in an extended
world, and keeps `CountsReady headroom`. The other premises are those of
`scalarSetInternalRecursive`.
-/
theorem countedFramedScalarSetInternalRecursive
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (integer :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
          ConstructorSetter.identifiers fieldType).isSome)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          LeanCodegen.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.sset objectId wordIndex offset valueId type next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps blockAllocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ _
      located.entry.invariant.state.runtime counts objectId
  obtain ⟨_, _, extension, childLocated, -, -, laterTyped, callFrame, laterCounts, _,
      extend⟩ :=
    exists_scalarSetInternalStep (executionContinuation := executionContinuation)
      environment emittedProgram composites_eq setters littleEndian integer offsetFit
      aligned located writable sourceTyped objectRead valueRead setStep
  have allocationAvoids : blockAllocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have entryValid : ∀ block, reserved block → targetMemory.validBlock block :=
    fun block isReserved => by
      have rootValid := reservedValid block isReserved
      have frontier := rootFrame.frontierMonotone
      unfold Memory.State.validBlock at rootValid ⊢
      omega
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterCounts counts) (transport holds setStep) laterTyped (rootExtension.trans extension)
      (rootFrame.trans (callFrame reserved allocationAvoids entryValid)) nextExecution
  exact extend child

/--
`countedFramedUSizeSetRecursive` when the runtime header of the checked program defines the
setters as Clight1 functions: the step (`exists_usizeSetInternalStep`) runs the body of
`lean_ctor_set_usize` in an extended world and keeps `CountsReady headroom`. The other premises
are those of `usizeSetInternalRecursive`.
-/
theorem countedFramedUSizeSetInternalRecursive
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          LeanCodegen.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.uset objectId index valueId next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps blockAllocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ _
      located.entry.invariant.state.runtime counts objectId
  obtain ⟨_, _, extension, childLocated, -, -, laterTyped, callFrame, laterCounts, _,
      extend⟩ :=
    exists_usizeSetInternalStep (executionContinuation := executionContinuation)
      environment emittedProgram composites_eq setters indexFit located writable
      sourceTyped objectRead valueRead setStep
  have allocationAvoids : blockAllocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have entryValid : ∀ block, reserved block → targetMemory.validBlock block :=
    fun block isReserved => by
      have rootValid := reservedValid block isReserved
      have frontier := rootFrame.frontierMonotone
      unfold Memory.State.validBlock at rootValid ⊢
      omega
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterCounts counts) (transport holds setStep) laterTyped (rootExtension.trans extension)
      (rootFrame.trans (callFrame reserved allocationAvoids entryValid)) nextExecution
  exact extend child

end CountedSetters

/-! ## Counted constructor lets -/

/-- The counted constructor step at the fixed runtime of the constructor edge. -/
private theorem countedReferenceConstructorLetRecursive_extend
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds)) →
            Prop}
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
      CountedLocatedRecursiveWith program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins
        sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins
      sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps blockAllocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, _, laterMemory, childLocated, allocationExtension, childTyped, -, -,
      preservation, extend⟩ :=
    exists_referenceConstructorStep (executionContinuation := executionContinuation)
      environment setterHeader valueShape reference located sourceTyped valueStep
  have relation := located.entry.invariant.state.runtime
  have targetNext_eq : targetMemory.nextBlock = blockAllocation.targetNext := relation.targetNext_eq
  have older :
      ∀ block, reserved block →
        targetMemory.validBlock block ∧ block ≠ blockAllocation.targetNext := by
    intro block member
    have valid := rootFrame.validBlock (reservedValid block member)
    refine ⟨valid, fun equal => ?_⟩
    unfold Memory.State.validBlock at valid
    rw [equal, ← targetNext_eq] at valid
    exact Nat.lt_irrefl _ valid
  have agrees :
      ∀ address found, sourceState.heap address = some found →
        targetMemory.AgreesAt laterMemory (blockAllocation.embedding address) := by
    intro address found lookup
    have frame :=
      preservation (fun block => block = blockAllocation.embedding address)
        (fun block (equal : block = blockAllocation.embedding address) => by
          subst equal
          have valid := relation.heapBlockValid lookup
          refine ⟨valid, fun atNext => ?_⟩
          unfold Memory.State.validBlock at valid
          rw [atNext, ← targetNext_eq] at valid
          exact Nat.lt_irrefl _ valid)
        (fun {identifier} {block} {type} isLocal (equal : block = blockAllocation.embedding address) => by
          subst equal
          exact relation.heapBlock_not_reserved lookup ⟨identifier, type, isLocal⟩)
    exact frame.agrees _ rfl
  have evaluation := valueStep
  rw [valueShape] at evaluation
  obtain ⟨values, -, allocation⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  replace allocation :
      sourceState.allocate (LeanCodegen.Runtime.HeapObject.initialConstructor info values) =
        (evaluatedState, value) :=
    LeanCodegen.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  have heap_eq :
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value).heap =
        (sourceState.allocate
          (LeanCodegen.Runtime.HeapObject.initialConstructor info values)).1.heap := by
    exact (congrArg (fun pair => pair.1.heap) allocation).symm
  have laterCounts :=
    counts.allocate_of_relation relation allocationExtension agrees
      childLocated.entry.invariant.state.runtime heap_eq rfl room (by intro uncounted; cases uncounted)
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds valueStep) childTyped (rootExtension.trans allocationExtension)
      (rootFrame.trans (preservation reserved older localsUnreserved)) nextExecution
  exact extend child

/--
A `let x := ctor info arguments` of a constructor with at least one field extends a counted
simulation of its continuation at every result relation `resultRelation`, at `headroom` and
`nextFact`, to one of the `let` at `headroom` and `fact` (`CountedLocatedRecursiveWith`; at the
framed relation `FramedResultRelation … ResultRelation` this is `CountedFramedLocatedRecursive`),
under the same execution continuation and frame, for any runtime that includes the
constructor layer, when the new object's count `1` has room for increments by `headroom` (`room`)
and every evaluation of the constructor from a state satisfying `fact`, followed by the write of
`x`, reaches one satisfying `nextFact` (`transport`). The step
(`exists_referenceConstructorStep`) relates the new object, which gives its count word and its
writable `m_rc` field (`CountsReady.allocate_of_relation`), and keeps the block of every earlier
heap object: that block is valid, below the target frontier, and not a block of the caller's
locals. The other premises are those of `referenceConstructorLetWritableFramedRecursive`; after
the `let` the scalar area of `x` is writable at every related memory, so the counted setters
(`countedFramedScalarSetRecursive`, `countedFramedUSizeSetRecursive`) can follow.
-/
theorem countedReferenceConstructorLetRecursive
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
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  have runtime_eq := ConstructorRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  exact
    countedReferenceConstructorLetRecursive_extend
      (certified := certified)
      ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader
      valueShape reference room transport nextRecursive

/-! ## Counted box lets -/

/--
A `let x := box y`, for each of the seven scalar types the emitter boxes, extends a counted
simulation of its continuation at every result relation `resultRelation`, at `headroom` and
`nextFact`, to one of the `let` at `headroom` and `fact` (`CountedLocatedRecursiveWith`; at the
framed relation `FramedResultRelation … ResultRelation` this is `CountedFramedLocatedRecursive`),
under the same execution continuation and frame, for any runtime that includes the
specialized-boxing layer, when every evaluation of the box from a state satisfying `fact`,
followed by the write of `x`, reaches one satisfying `nextFact` (`transport`). The step calls the
selected `lean_box*` helper, which preserves every block valid before the call, and assigns its
result to the destination local, whose block is not reserved. A tagged box (`UInt8`, `UInt16`,
`UInt32`) keeps the heap; an allocating box (`UInt64`, `USize`, `Float`, `Float32`) adds one object
with count `1`, which has room for increments by `headroom` (`room`); `CountsReady.box` keeps
the counts. The other premises are those of `boxLetFramedRecursive`.
-/
theorem countedBoxLetRecursive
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
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  have runtime_eq := ScalarBoxingRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    allocation targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  exact
    boxLetSimulation (certified := certified) scalarBoxHeader checkedProgramInput functionNames
      boxingRefinement littleEndian valueShape located sourceTyped sourceExecution
      fun execution _ childLocated childTyped nextExecution =>
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          ((counts.box located.entry.invariant.state.runtime
                execution.targetExecution.runtimeOutcome.allocationExtension
                execution.targetExecution.runtimeOutcome.preservation
                execution.targetExecution.runtimeOutcome.finalRelation.runtime
                execution.concreteEvaluation room).assignLocation
            rfl execution.targetExecution.finalRelation.runtime
            execution.targetExecution.destinationLookup execution.targetExecution.assignment)
          (transport holds execution.sourceEvaluation) childTyped
          (rootExtension.trans execution.targetExecution.allocationExtension)
          ((rootFrame.trans
              (execution.targetExecution.runtimeOutcome.preservation.preservesReservedBlocks
                fun block member =>
                  rootFrame.validBlock (reservedValid block member))).assignLocation
            (localsUnreserved execution.targetExecution.destinationLookup)
            execution.targetExecution.assignment)
          nextExecution

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
