/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Run
import CertiLean.Simulation.Concrete.Heap.ScalarSet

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
  `Heap/Run.lean`) and every lexical root of the located entries; at the framed relation
  `FramedResultRelation … ResultRelation` this is `CountedFramedLocatedRecursive`. Each is the case
  at the premise `True` (`countedOfTrueStep`, `Heap/Run.lean`) of its form with one further entry
  premise that the store keeps (`KeepsReplaceStore`): `countedFramedScalarSetRecursiveWith`,
  `countedFramedUSizeSetRecursiveWith`, `countedFramedScalarSetInternalRecursiveWith` and
  `countedFramedUSizeSetInternalRecursiveWith`. The two external setters also keep the scalar heap
  relation, so their forms `countedFramedScalarSetRecursiveStore` and
  `countedFramedUSizeSetRecursiveStore` take any premise that survives the setter step
  (`KeepsScalarStore`): one kept by the store (`KeepsReplaceStore.keepsScalarStore`) or the scalar
  heap relation itself (`KeepsScalarStore.scalarHeap`). So do the Clight1 setters
  (`countedFramedScalarSetInternalRecursiveStore`, `countedFramedUSizeSetInternalRecursiveStore`,
  `KeepsScalarStoreExtend`).
* `LocatedEntryRelation.countedReferenceConstructorLetRecursive`:
  `let x := ctor info arguments` for a constructor with at least one field, from the step
  `exists_referenceConstructorStep`, when the new object's count `1` has room for `headroom`, at
  every result relation (`CountedLocatedRecursiveWith`, `Heap/Run.lean`) and every lexical root of
  the located entries, so it is a step of the counted bodies of `Heap/CountedCalls.lean` as well as
  of the framed form; with one further entry premise that every constructor step carries over
  (`countedReferenceConstructorLetRecursiveWith`), which may use the scalar heap relation that the
  step keeps for a constructor with no `size_t` field and fewer than eight scalar bytes
  (`countedReferenceConstructorLetRecursiveScalar`).
* `LocatedEntryRelation.countedBoxLetRecursive`: `let x := box y` for the seven boxed scalar
  types, through the selected `lean_box*` helper (`scalarBoxingExecution`), when an allocated box
  object's count `1` has room for `headroom`, at every result relation; with one further entry
  premise that every box step carries over (`countedBoxLetRecursiveWith`).

Every result is a level (1) operational refinement: a recursive basic-block simulation of the
source execution by the Clight execution.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

/-! ## Counts after an allocation -/

/--
`CountsReady` after a step that allocates one constructor object: the later heap is the earlier
one with `object` at `source.next` (`heap_eq`). The new object's count word and, when it is
counted, its writable `m_rc` field come from the state relation after the step
(`ConstructorHeaderRelation.rcRead`, `AllocationStateRelation.countWritable`) and its room from
`fits`; every earlier object keeps its count
facts, since its block agrees between the two memories (`agrees`) and the world extends.
-/
theorem CountsReady.allocate_of_relation
    {ids laterIds : ProjectionHeaderClight.Identifiers}
    {reserved laterReserved : Block → Prop}
    {headroom : Nat}
    {blockAllocation laterAllocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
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
    (fits : object.header.references.IncrementFits headroom) :
    CountsReady headroom laterAllocation later laterMemory := by
  intro address candidate lookup
  rw [heap_eq] at lookup
  by_cases fresh : address = source.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    obtain rfl := Option.some.inj lookup
    have laterLookup : later.heap source.next = some object := by
      rw [heap_eq, CertiLean.Runtime.State.allocate_lookup]
    exact
      ⟨(laterRelation.constructors _ _ _ _ _ laterLookup payload).headerRead.rcRead, fits,
        laterRelation.countWritable laterLookup payload⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ fresh] at lookup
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
    {byteOrder : CertiLean.Runtime.ByteOrder}
    {type : Expr}
    {input value : CertiLean.Runtime.Value}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (counts : CountsReady headroom blockAllocation source memory)
    (relation : AllocationStateRelation ids reserved blockAllocation source memory)
    (extension : blockAllocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory)
    (laterRelation : AllocationStateRelation laterIds laterReserved laterAllocation later laterMemory)
    (evaluation : CertiLean.Runtime.BoxEvaluation byteOrder type input source later value)
    (room : 1 + headroom < 2 ^ 31) :
    CountsReady headroom laterAllocation later laterMemory := by
  have agrees :
      ∀ address found, source.heap address = some found →
        memory.AgreesAt laterMemory (blockAllocation.embedding address) :=
    fun _ _ lookup => preservation.agrees _ (relation.heapBlockValid lookup)
  cases evaluation with
  | uint8 | uint16 | uint32 => exact counts.preserveTarget relation extension preservation
  | uint64 | usize | float | float32 =>
    exact counts.allocate_of_relation relation extension agrees laterRelation rfl rfl room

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
      state.allocate (CertiLean.Runtime.HeapObject.initialConstructor info values) =
        (evaluatedState, value) :=
    CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  have stateEq :
      evaluatedState =
        (state.allocate (CertiLean.Runtime.HeapObject.initialConstructor info values)).1 :=
    (congrArg Prod.fst allocation).symm
  have valueEq : value = .heap state.next := (congrArg Prod.snd allocation).symm
  subst stateEq valueEq
  refine ⟨state.next, CertiLean.Runtime.HeapObject.initialConstructor info values, ?_,
    CertiLean.Runtime.State.allocate_lookup state _, rfl⟩
  show
    (CertiLean.Runtime.State.write _ declaration.fvarId (.heap state.next)).read
        declaration.fvarId =
      some (.heap state.next)
  simp [CertiLean.Runtime.State.write, CertiLean.Runtime.State.read]

/-- Replacing a heap object by one with the same count keeps `LocalCount`. -/
theorem replaceObject {objectId : FVarId} {references : Nat} {source : Runtime.State}
    {address : CertiLean.Runtime.Address} {object replacement : CertiLean.Runtime.HeapObject}
    (count : LocalCount objectId references source)
    (lookup : source.heap address = some object)
    (header : replacement.header.references = object.header.references) :
    LocalCount objectId references (source.replaceObject address replacement) := by
  obtain ⟨candidate, found, read, foundLookup, single⟩ := count
  have laterRead : (source.replaceObject address replacement).read objectId =
      some (.heap candidate) := by
    simpa only [CertiLean.Runtime.State.replaceObject_read] using read
  by_cases same : candidate = address
  · subst same
    obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
    exact
      ⟨candidate, replacement, laterRead,
        by simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert],
        header.trans single⟩
  · exact
      ⟨candidate, found, laterRead,
        by
          simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
            foundLookup],
        single⟩

/-- A scalar setter keeps `LocalCount`: it keeps the header of the object it writes. -/
theorem scalarSet {objectId : FVarId} {references : Nat}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {source later : Runtime.State}
    (count : LocalCount objectId references source)
    (set :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type source later) :
    LocalCount objectId references later := by
  cases set with
  | constructor lookup _ _ _ _ _ =>
      exact count.replaceObject lookup (by rw [withScalarBytes_header])

/-- A `size_t` setter keeps `LocalCount`: it keeps the header of the object it writes. -/
theorem usizeSet {objectId : FVarId} {references : Nat} {object value : Runtime.Value}
    {index : Nat} {source later : Runtime.State}
    (count : LocalCount objectId references source)
    (set : CertiLean.Runtime.USizeSet object index value source later) :
    LocalCount objectId references later := by
  cases set with
  | constructor lookup _ _ _ =>
      exact count.replaceObject lookup (by rw [withUSizeField_header])

/-- A local with a single-threaded count reads a counted object (`State.CountedAt`). -/
theorem countedAt {objectId : FVarId} {references : Nat} {source : Runtime.State}
    (count : LocalCount objectId references source) : source.CountedAt objectId := by
  obtain ⟨candidate, found, read, lookup, single⟩ := count
  intro address read' object lookup'
  rw [read] at read'
  cases read'
  rw [lookup] at lookup'
  cases lookup'
  rw [single]
  exact nofun

end LocalCount

/--
An increment by `count` of the object at `address`, which a local `objectId` reads and whose
count is the single-threaded `references` with `references + count < 2 ^ 31` (`room`), raises the
floor of `objectId` to any `raised objectId` below `references + count` and keeps every other local
at a floor at most its old one. Without room the count becomes `stuck`, which `CountsAbove`
excludes.
-/
theorem CountsAbove.increment_raise {floor raised : FVarId → Nat} {objectId : FVarId}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {references count : Nat} {check : Bool} {source later : Runtime.State}
    (above : CountsAbove floor source)
    (read : source.read objectId = some (.heap address))
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded references)
    (atObject : raised objectId < references + count)
    (others : ∀ fvarId, fvarId ≠ objectId → raised fvarId ≤ floor fvarId)
    (step : CertiLean.Runtime.Increment (.heap address) count check false source later)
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
        exact CertiLean.Runtime.RefCount.increment_singleThreaded_of_lt (same ▸ room)
  cases step with
  | heap stepLookup =>
      obtain rfl := Option.some.inj (lookup.symm.trans stepLookup)
      intro fvarId candidate positive laterRead
      by_cases same : fvarId = objectId
      · subst same
        have sourceRead : source.read fvarId = some (.heap candidate) := by
          simpa only [CertiLean.Runtime.State.replaceObject_read] using laterRead
        rw [read] at sourceRead
        cases sourceRead
        refine
          ⟨object.withReferences (object.header.references.increment count),
            references + count, ?_, ?_, atObject⟩
        · simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert]
        · rw [single]
          exact CertiLean.Runtime.RefCount.increment_singleThreaded_of_lt room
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
    (step : CertiLean.Runtime.Increment value count check false source later)
    (room : references + count < 2 ^ 31) :
    CountsAbove raised later := by
  obtain ⟨address, object, objectRead, lookup, single⟩ := localCount
  obtain rfl : value = .heap address := Option.some.inj (read.symm.trans objectRead)
  exact above.increment_raise objectRead lookup single atObject others step room

/--
`KeepsScalarStore premise`: the entry premise `premise` survives a step of the external scalar or
`size_t` setter (`exists_scalarSetStep`, `exists_usizeSetStep`) from `source` and `memory` to
`later` and `laterMemory` at the same world, given what that step keeps: the scalar heap relation
(`EmbeddedConstructorScalarHeapRelation`) and every premise that survives the store
(`KeepsReplaceStore`).
-/
def KeepsScalarStore
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {allocation : BlockAllocation} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State},
    (EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory →
      EmbeddedConstructorScalarHeapRelation allocation.embedding later.heap laterMemory) →
    (∀ other, KeepsReplaceStore other → other allocation source memory →
      other allocation later laterMemory) →
    premise allocation source memory → premise allocation later laterMemory

/-- A premise that survives the store (`KeepsReplaceStore`) survives the setter step. -/
theorem KeepsReplaceStore.keepsScalarStore
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsStore : KeepsReplaceStore premise) : KeepsScalarStore premise :=
  fun _ keeps holds => keeps premise keepsStore holds

/-- The scalar heap relation survives the setter step, which keeps it. -/
theorem KeepsScalarStore.scalarHeap :
    KeepsScalarStore fun allocation state memory =>
      EmbeddedConstructorScalarHeapRelation allocation.embedding state.heap memory :=
  fun scalarHeap _ holds => scalarHeap holds

/--
`KeepsScalarStoreExtend premise`: the entry premise `premise` survives a step of a Clight1 scalar or
`size_t` setter (`exists_scalarSetInternalStep`, `exists_usizeSetInternalStep`) from `allocation`,
`source` and `memory` to `laterAllocation`, `later` and `laterMemory`, given what that step keeps:
the scalar heap relation (`EmbeddedConstructorScalarHeapRelation`) and every premise that survives
the store (`KeepsReplaceStore`) and target-only activity (`KeepsPreserveTarget`).
-/
def KeepsScalarStoreExtend
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {allocation laterAllocation : BlockAllocation} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State},
    (EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory →
      EmbeddedConstructorScalarHeapRelation laterAllocation.embedding later.heap laterMemory) →
    (∀ other, KeepsReplaceStore other → KeepsPreserveTarget other →
      other allocation source memory → other laterAllocation later laterMemory) →
    premise allocation source memory → premise laterAllocation later laterMemory

/-- A premise that survives the Clight1 setter step survives the external one. -/
theorem KeepsScalarStoreExtend.keepsScalarStore
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsScalarStoreExtend premise) : KeepsScalarStore premise :=
  fun scalarHeap others holds => keeps scalarHeap (fun other store _ => others other store) holds

/-- A premise that survives the store and target-only activity survives the Clight1 setter step. -/
theorem KeepsReplaceStore.keepsScalarStoreExtend
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsStore : KeepsReplaceStore premise) (keepsPreserve : KeepsPreserveTarget premise) :
    KeepsScalarStoreExtend premise :=
  fun _ keeps holds => keeps premise keepsStore keepsPreserve holds

/-- The scalar heap relation survives the Clight1 setter step, which keeps it. -/
theorem KeepsScalarStoreExtend.scalarHeap :
    KeepsScalarStoreExtend fun allocation state memory =>
      EmbeddedConstructorScalarHeapRelation allocation.embedding state.heap memory :=
  fun scalarHeap _ holds => scalarHeap holds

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
`countedFramedScalarSetRecursive` with one further entry premise `extra` that survives the setter
step (`KeepsScalarStore`, `extraKeeps`), at every result relation `resultRelation`:
`sset objectId[wordIndex, offset] : type := valueId; next` extends a simulation of `next` under the
entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `sset` under
`CountsReady headroom`, `fact` and `extra`, under the same execution continuation and frame. The
step (`exists_scalarSetStep`) keeps the scalar heap relation and every premise that the store
keeps, so `extra` may be the scalar heap relation (`KeepsScalarStore.scalarHeap`) or a premise kept
by the store (`KeepsReplaceStore.keepsScalarStore`). The other premises are those of
`countedFramedScalarSetRecursive`.
The `sset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedScalarSetRecursiveStore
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeeps : KeepsScalarStore extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.sset objectId wordIndex offset valueId type next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    blockAllocation targetMemory sourceState located counts holds extraHolds sourceTyped
    rootExtension rootFrame sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ located.entry.invariant.state.runtime _
      (counted holds)
  obtain ⟨_, childLocated, scalarHeap, -, laterTyped, storeFrame, laterCounts, keeps,
      extend⟩ :=
    exists_scalarSetStep (executionContinuation := executionContinuation)
      includes environment littleEndian setterHeader offsetFit aligned located
      writable sourceTyped objectRead valueRead setStep
  have allocationAvoids : blockAllocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterCounts counts) (transport holds setStep)
      (extraKeeps scalarHeap keeps extraHolds) laterTyped rootExtension
      (rootFrame.trans (storeFrame reserved allocationAvoids)) nextExecution
  exact extend child

/--
`countedFramedScalarSetRecursive` with one further entry premise `extra`, at every result relation
`resultRelation`: `sset objectId[wordIndex, offset] : type := valueId; next` extends a simulation of
`next` under the entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `sset`
under `CountsReady headroom`, `fact` and `extra`, under the same execution continuation and frame,
when `extra` survives the replacement of a heap object by a constructor object with the same count
paired with a store past the count word of its block (`KeepsReplaceStore`, `extraKeeps`): the step
(`exists_scalarSetStep`) carries every such premise; it is
`countedFramedScalarSetRecursiveStore` at such a premise (`KeepsReplaceStore.keepsScalarStore`).
The other premises are those of `countedFramedScalarSetRecursive`.
The `sset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedScalarSetRecursiveWith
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeeps : KeepsReplaceStore extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.sset objectId wordIndex offset valueId type next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedFramedScalarSetRecursiveStore includes environment littleEndian setterHeader offsetFit
    aligned transport counted extraKeeps.keepsScalarStore nextRecursive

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
It is `countedFramedScalarSetRecursiveWith` at the further entry premise `True`.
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
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.sset objectId wordIndex offset valueId type next) root :=
  countedOfTrueStep
    (countedFramedScalarSetRecursiveWith includes environment littleEndian setterHeader offsetFit
      aligned transport counted (extra := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial))
    nextRecursive

/--
`countedFramedUSizeSetRecursive` with one further entry premise `extra` that survives the setter
step (`KeepsScalarStore`, `extraKeeps`), at every result relation `resultRelation`:
`uset objectId[index] := valueId; next` extends a simulation of `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of the `uset` under `CountsReady headroom`,
`fact` and `extra`, under the same execution continuation and frame, as in
`countedFramedScalarSetRecursiveStore` (`exists_usizeSetStep`). The other premises are those of
`countedFramedUSizeSetRecursive`.
The `uset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedUSizeSetRecursiveStore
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeeps : KeepsScalarStore extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.uset objectId index valueId next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    blockAllocation targetMemory sourceState located counts holds extraHolds sourceTyped
    rootExtension rootFrame sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ located.entry.invariant.state.runtime _
      (counted holds)
  obtain ⟨_, childLocated, scalarHeap, -, laterTyped, storeFrame, laterCounts, keeps,
      extend⟩ :=
    exists_usizeSetStep (executionContinuation := executionContinuation)
      includes environment setterHeader indexFit located writable sourceTyped
      objectRead valueRead setStep
  have allocationAvoids : blockAllocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterCounts counts) (transport holds setStep)
      (extraKeeps scalarHeap keeps extraHolds) laterTyped rootExtension
      (rootFrame.trans (storeFrame reserved allocationAvoids)) nextExecution
  exact extend child

/--
`countedFramedUSizeSetRecursive` with one further entry premise `extra`, at every result relation
`resultRelation`: `uset objectId[index] := valueId; next` extends a simulation of `next` under the
entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `uset` under
`CountsReady headroom`, `fact` and `extra`, under the same execution continuation and frame, when
`extra` is kept by the store (`KeepsReplaceStore`, `extraKeeps`), as in
`countedFramedScalarSetRecursiveWith` (`exists_usizeSetStep`); it is
`countedFramedUSizeSetRecursiveStore` at such a premise. The other premises are those of
`countedFramedUSizeSetRecursive`.
The `uset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedUSizeSetRecursiveWith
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeeps : KeepsReplaceStore extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.uset objectId index valueId next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedFramedUSizeSetRecursiveStore includes environment setterHeader indexFit transport
    counted extraKeeps.keepsScalarStore nextRecursive

/--
`uset objectId[index] := valueId; next` extends a counted simulation of `next` at every result
relation `resultRelation` (`CountedLocatedRecursiveWith`), at `headroom` and `nextFact`, to one of
the `uset` at `headroom` and `fact`, under the same execution
continuation and frame, for any runtime that includes the scalar-setter layer, when every source
`size_t` set from a state satisfying `fact` reaches one satisfying `nextFact` (`transport`). The
step (`exists_usizeSetStep`) keeps `CountsReady headroom` as in
`countedFramedScalarSetRecursive`. The other premises are those of `usizeSetRecursive`.
It is `countedFramedUSizeSetRecursiveWith` at the further entry premise `True`.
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
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.uset objectId index valueId next) root :=
  countedOfTrueStep
    (countedFramedUSizeSetRecursiveWith includes environment setterHeader indexFit transport
      counted (extra := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial))
    nextRecursive

/--
`countedFramedScalarSetInternalRecursive` with one further entry premise `extra` that survives the
Clight1 setter step (`KeepsScalarStoreExtend`, `extraKeeps`), at every result relation
`resultRelation`: the `sset` extends a simulation of `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of the `sset` under `CountsReady headroom`,
`fact` and `extra`. The step (`exists_scalarSetInternalStep`) runs the body of
`lean_ctor_set_<type>` and keeps the scalar heap relation and every premise kept by the store and
target-only activity, so `extra` may be the scalar heap relation
(`KeepsScalarStoreExtend.scalarHeap`) or such a premise
(`KeepsReplaceStore.keepsScalarStoreExtend`). The other premises are those of
`countedFramedScalarSetInternalRecursive`.
The `sset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedScalarSetInternalRecursiveStore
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeeps : KeepsScalarStoreExtend extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.sset objectId wordIndex offset valueId type next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    blockAllocation targetMemory sourceState located counts holds extraHolds sourceTyped
    rootExtension rootFrame sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ located.entry.invariant.state.runtime _
      (counted holds)
  obtain ⟨_, _, extension, childLocated, scalarHeap, -, laterTyped, callFrame, laterCounts, keeps,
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
      (laterCounts counts) (transport holds setStep)
      (extraKeeps scalarHeap keeps extraHolds) laterTyped
      (rootExtension.trans extension)
      (rootFrame.trans (callFrame reserved allocationAvoids entryValid)) nextExecution
  exact extend child

/--
`countedFramedScalarSetInternalRecursive` with one further entry premise `extra`, at every result
relation `resultRelation`: the `sset` extends a simulation of `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of the `sset` under `CountsReady headroom`,
`fact` and `extra`, when `extra` is kept by the store (`KeepsReplaceStore`, `extraKeepsStore`) and
by target-only activity that preserves every existing block in an extended world
(`KeepsPreserveTarget`, `extraKeepsPreserve`): the step (`exists_scalarSetInternalStep`) runs the
body of `lean_ctor_set_<type>` and carries every such premise; it is
`countedFramedScalarSetInternalRecursiveStore` at such a premise. The other premises are those of
`countedFramedScalarSetInternalRecursive`.
The `sset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedScalarSetInternalRecursiveWith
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeepsStore : KeepsReplaceStore extra)
    (extraKeepsPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.sset objectId wordIndex offset valueId type next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedFramedScalarSetInternalRecursiveStore environment emittedProgram composites_eq setters
    littleEndian integer offsetFit aligned transport counted
    (extraKeepsStore.keepsScalarStoreExtend extraKeepsPreserve) nextRecursive

/--
`countedFramedScalarSetRecursive` when the runtime header of the checked program defines the
integer setters as Clight1 functions: the step (`exists_scalarSetInternalStep`) runs the body of
`lean_ctor_set_<type>`, which stores past the count word of the object's block, in an extended
world, and keeps `CountsReady headroom`. The other premises are those of
`scalarSetInternalRecursive`.
It is `countedFramedScalarSetInternalRecursiveWith` at the further entry premise `True`.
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
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.sset objectId wordIndex offset valueId type next) root :=
  countedOfTrueStep
    (countedFramedScalarSetInternalRecursiveWith environment emittedProgram composites_eq setters
      littleEndian integer offsetFit aligned transport counted (extra := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
    nextRecursive

/--
`countedFramedUSizeSetInternalRecursive` with one further entry premise `extra` that survives the
Clight1 setter step (`KeepsScalarStoreExtend`, `extraKeeps`), at every result relation
`resultRelation`: the `uset` extends a simulation of `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of the `uset` under `CountsReady headroom`,
`fact` and `extra`, as in `countedFramedScalarSetInternalRecursiveStore`
(`exists_usizeSetInternalStep`). The other premises are those of
`countedFramedUSizeSetInternalRecursive`.
The `uset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedUSizeSetInternalRecursiveStore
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeeps : KeepsScalarStoreExtend extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.uset objectId index valueId next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    blockAllocation targetMemory sourceState located counts holds extraHolds sourceTyped
    rootExtension rootFrame sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  have writable :=
    @AllocationStateRelation.scalarAreaWritable _ _ _ _ _ located.entry.invariant.state.runtime _
      (counted holds)
  obtain ⟨_, _, extension, childLocated, scalarHeap, -, laterTyped, callFrame, laterCounts, keeps,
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
      (laterCounts counts) (transport holds setStep)
      (extraKeeps scalarHeap keeps extraHolds) laterTyped
      (rootExtension.trans extension)
      (rootFrame.trans (callFrame reserved allocationAvoids entryValid)) nextExecution
  exact extend child

/--
`countedFramedUSizeSetInternalRecursive` with one further entry premise `extra`, at every result
relation `resultRelation`: the `uset` extends a simulation of `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of the `uset` under `CountsReady headroom`,
`fact` and `extra`, when `extra` is kept as in `countedFramedScalarSetInternalRecursiveWith`
(`exists_usizeSetInternalStep`); it is `countedFramedUSizeSetInternalRecursiveStore` at such a
premise. The other premises are those of `countedFramedUSizeSetInternalRecursive`.
The `uset` and `next` share the Clight tail `clightTail`, which is arbitrary.
-/
theorem countedFramedUSizeSetInternalRecursiveWith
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (extraKeepsStore : KeepsReplaceStore extra)
    (extraKeepsPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.uset objectId index valueId next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedFramedUSizeSetInternalRecursiveStore environment emittedProgram composites_eq setters
    indexFit transport counted (extraKeepsStore.keepsScalarStoreExtend extraKeepsPreserve)
    nextRecursive

/--
`countedFramedUSizeSetRecursive` when the runtime header of the checked program defines the
setters as Clight1 functions: the step (`exists_usizeSetInternalStep`) runs the body of
`lean_ctor_set_usize` in an extended world and keeps `CountsReady headroom`. The other premises
are those of `usizeSetInternalRecursive`.
It is `countedFramedUSizeSetInternalRecursiveWith` at the further entry premise `True`.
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
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.uset objectId index valueId next) root :=
  countedOfTrueStep
    (countedFramedUSizeSetInternalRecursiveWith environment emittedProgram composites_eq setters
      indexFit transport counted (extra := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial))
    nextRecursive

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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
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
        SourceStateTyped directContext state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (extraTransport :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (info.usize = 0 → info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState declaration.fvarId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value)
              laterMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps blockAllocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, _, laterMemory, childLocated, allocationExtension, childTyped, -, scalarHeap,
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
  have frames :
      ∀ address found, sourceState.heap address = some found →
        address < blockAllocation.sourceNext ∧
          targetMemory.PreservesReservedBlocks
            (fun block => block = blockAllocation.embedding address) laterMemory := by
    intro address found lookup
    refine ⟨relation.heapAddressBelow lookup, ?_⟩
    exact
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
  have agrees :
      ∀ address found, sourceState.heap address = some found →
        targetMemory.AgreesAt laterMemory (blockAllocation.embedding address) :=
    fun address found lookup => (frames address found lookup).2.agrees _ rfl
  have evaluation := valueStep
  rw [valueShape] at evaluation
  obtain ⟨values, -, allocation⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  replace allocation :
      sourceState.allocate (CertiLean.Runtime.HeapObject.initialConstructor info values) =
        (evaluatedState, value) :=
    CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  have heap_eq :
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value).heap =
        (sourceState.allocate
          (CertiLean.Runtime.HeapObject.initialConstructor info values)).1.heap := by
    exact (congrArg (fun pair => pair.1.heap) allocation).symm
  have laterCounts :=
    counts.allocate_of_relation relation allocationExtension agrees
      childLocated.entry.invariant.state.runtime heap_eq rfl room
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds sourceTyped valueStep)
      (extraTransport (values := values) allocation allocationExtension frames
        ⟨_, relation⟩ scalarHeap extraHolds)
      childTyped (rootExtension.trans allocationExtension)
      (rootFrame.trans (preservation reserved older localsUnreserved)) nextExecution
  exact extend child

section ConstructorLetExtra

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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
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
        SourceStateTyped directContext state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))

include includes checkedProgramInput directContext_eq functionNames setterHeader valueShape
 reference room transport

/--
`countedReferenceConstructorLetRecursiveWith`, where the further entry premise `extra` may also use
the scalar heap relation that the step keeps: `extraTransport` has one more hypothesis, that for a
constructor with no `size_t` field and fewer than eight scalar bytes the step carries
`EmbeddedConstructorScalarHeapRelation` of the source heap over to the heap after the write of `x`
(the scalar area of the new object is the last word of its block, which `lean_alloc_ctor` zeroes).
So `extra` may contain `ScalarHeapReady` for such constructors. The other premises are those of
`countedReferenceConstructorLetRecursiveWith`, for every program, runtime and frame.
-/
theorem countedReferenceConstructorLetRecursiveScalar
    (extraTransport :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (info.usize = 0 → info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState declaration.fvarId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value)
              laterMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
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
      valueShape reference room transport extraTransport nextRecursive

/--
`countedReferenceConstructorLetRecursive` with one further entry premise `extra`, at every result
relation `resultRelation`: a `let x := ctor info arguments` of a constructor with at least one field
extends a simulation of its continuation under the entry premises `CountsReady headroom`, `nextFact`
and `extra` to one of the `let` under `CountsReady headroom`, `fact` and `extra`, under the same
execution continuation, frame and lexical root `root` (any root, `none` included), for any runtime
that includes the constructor layer, when `extra` carries over every constructor step
(`extraTransport`): from the source allocation `sourceState.allocateConstructor info values`, a
world extension, and a target memory transition that keeps the block of every earlier source object
(whose address is below the source frontier) and does not lower the frontier, with the relation of
the world, the source state and the memory before the step; and when the new object's count `1` has
room for increments by `headroom` (`room`) and every evaluation of the constructor from a state
satisfying `fact` and typed by `directContext`, followed by the write of `x`, reaches one satisfying
`nextFact` (`transport`). The step (`exists_referenceConstructorStep`) relates the new object, which
gives its count word and its writable `m_rc` field (`CountsReady.allocate_of_relation`), and keeps
the block of every earlier heap object: that block is valid, below the target frontier, and not a
block of the caller's locals. The other premises are those of
`referenceConstructorLetWritableFramedRecursive`; after the `let` the scalar area of `x` is writable
at every related memory, so the counted setters (`countedFramedScalarSetRecursive`,
`countedFramedUSizeSetRecursive`) can follow. It is
`countedReferenceConstructorLetRecursiveScalar` without the scalar heap hypothesis.
-/
theorem countedReferenceConstructorLetRecursiveWith
    (extraTransport :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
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
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedReferenceConstructorLetRecursiveScalar includes checkedProgramInput directContext_eq
    functionNames setterHeader valueShape reference room transport
    (fun allocation extension frames related _ holds =>
      extraTransport allocation extension frames related holds)
    nextRecursive

end ConstructorLetExtra

/--
A `let x := ctor info arguments` of a constructor with at least one field extends a counted
simulation of its continuation at every result relation `resultRelation`, at `headroom` and
`nextFact`, to one of the `let` at `headroom` and `fact` (`CountedLocatedRecursiveWith`; at the
framed relation `FramedResultRelation … ResultRelation` this is `CountedFramedLocatedRecursive`),
under the same execution continuation, frame and lexical root `root`, for any runtime that includes
the constructor layer, when the new object's count `1` has room for increments by `headroom`
(`room`) and every evaluation of the constructor from a state satisfying `fact`, followed by the
write of `x`, reaches one satisfying `nextFact` (`transport`). The step
(`exists_referenceConstructorStep`) relates the new object, which gives its count word and its
writable `m_rc` field (`CountsReady.allocate_of_relation`), and keeps the block of every earlier
heap object: that block is valid, below the target frontier, and not a block of the caller's locals.
The other premises are those of `referenceConstructorLetWritableFramedRecursive`; after the `let`
the scalar area of `x` is writable at every related memory, so the counted setters
(`countedFramedScalarSetRecursive`, `countedFramedUSizeSetRecursive`) can follow:
`countedReferenceConstructorLetRecursiveWith` at the further entry premise `True`.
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
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  exact
    countedReferenceConstructorLetRecursiveWith includes checkedProgramInput directContext_eq
      functionNames setterHeader valueShape reference room
      (fun holds _ evaluation => transport holds evaluation)
      (extra := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

/-! ## Counted box lets -/

/--
`countedBoxLetRecursive` with one further entry premise `extra`, at every result relation
`resultRelation`, Clight tail `clightTail` and lexical root `root`: a `let x := box y`, for each of
the seven scalar types the emitter boxes, extends a simulation of its continuation under the entry
premises `CountsReady headroom`, `nextFact` and `extra` to one of the `let` under `CountsReady
headroom`, `fact` and `extra`, under the same execution continuation and frame, for any runtime that
includes the specialized-boxing layer, when every evaluation of the box from a state satisfying
`fact`, followed by the write of `x`, reaches one satisfying `nextFact` (`transport`), and `extra`
carries over the target step of every box execution `ScalarBoxingExecution` from a located entry of
the `let` (`extraTransport`). The step calls the selected `lean_box*` helper, which preserves every
block valid before the call, and assigns its result to the destination local, whose block is not
reserved. A tagged box (`UInt8`, `UInt16`, `UInt32`) keeps the heap; an allocating box (`UInt64`,
`USize`, `Float`, `Float32`) adds one object with count `1`, which has room for increments by
`headroom` (`room`); `CountsReady.box` keeps the counts. The other premises are those of
`boxLetFramedRecursive`.
-/
theorem countedBoxLetRecursiveWith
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
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (room : 1 + headroom < 2 ^ 31)
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (extraTransport :
      ∀ {type : Correspondence.ScalarBoxingType} {loweringState : ToClight.State}
        {entryContinuation continuation :
          ClightSemantics.Continuation
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {locals :
          ClightSemantics.LocalEnvironment
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {targetTemps :
          ClightSemantics.TempEnvironment
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
        {fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
            (ScalarBoxing.boxClightResult LP64ClightContext.context type)}
        {sourceInput value : Runtime.Value}
        {read :
          AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend runtime)
            directContext loweringState locals targetTemps allocation targetMemory valueId
            sourceInput},
        LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend runtime) projectionIds
            directContext lowered.function lowered.stringTable entryContinuation loweringState
            locals targetTemps allocation targetMemory sourceJoins sourceState
            (.let declaration next) clightTail root →
          ∀ execution :
            ScalarBoxingExecution runtime program primitives type (scalarBoxHeader type)
              projectionIds lowered.function continuation locals targetTemps allocation sourceState
              evaluatedState targetMemory destination fresh valueId sourceInput value read,
            extra allocation sourceState targetMemory →
              extra execution.targetExecution.runtimeOutcome.laterAllocation
                (evaluatedState.write declaration.fvarId value)
                execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  have runtime_eq := ScalarBoxingRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    allocation targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension
    rootFrame sourceExecution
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
          (transport holds execution.sourceEvaluation)
          (extraTransport located execution extraHolds) childTyped
          (rootExtension.trans execution.targetExecution.allocationExtension)
          ((rootFrame.trans
              (execution.targetExecution.runtimeOutcome.preservation.preservesReservedBlocks
                fun block member =>
                  rootFrame.validBlock (reservedValid block member))).assignLocation
            (localsUnreserved execution.targetExecution.destinationLookup)
            execution.targetExecution.assignment)
          nextExecution

/--
A `let x := box y`, for each of the seven scalar types the emitter boxes, extends a counted
simulation of its continuation at every result relation `resultRelation`, Clight tail `clightTail`
and lexical root `root`, at `headroom` and `nextFact`, to one of the `let` at `headroom` and `fact`
(`CountedLocatedRecursiveWith`; at the framed relation `FramedResultRelation … ResultRelation` this
is `CountedFramedLocatedRecursive`), under the same execution continuation and frame, for any
runtime that includes the specialized-boxing layer, when every evaluation of the box from a state
satisfying `fact`, followed by the write of `x`, reaches one satisfying `nextFact` (`transport`).
The step calls the selected `lean_box*` helper, which preserves every block valid before the call,
and assigns its result to the destination local, whose block is not reserved. A tagged box (`UInt8`,
`UInt16`, `UInt32`) keeps the heap; an allocating box (`UInt64`, `USize`, `Float`, `Float32`) adds
one object with count `1`, which has room for increments by `headroom` (`room`); `CountsReady.box`
keeps the counts. The other premises are those of `boxLetFramedRecursive`:
`countedBoxLetRecursiveWith` at the further entry premise `True`.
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
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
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
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  exact
    countedBoxLetRecursiveWith includes scalarBoxHeader checkedProgramInput functionNames
      boxingRefinement littleEndian valueShape room transport (extra := fun _ _ _ => True)
      (fun _ _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
