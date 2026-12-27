/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Filled
public import CertiLean.Simulation.Call.Field
public import CertiLean.Simulation.Concrete.Data.RefCount
public import CertiLean.Simulation.Concrete.Data.ScalarSetCall
public import CertiLean.Simulation.Concrete.Data.ScalarSetEntry
public import CertiLean.Simulation.Concrete.Reads.Store

/-!
# Scalar setters in recursive generated-body simulations

`ScalarAreaWritable world sourceState memory target` states that when the
local `target` reads a constructor object, every aligned access inside the
`size_t` and scalar area of the object's block is writable
(`ConstructorScalarSuffixWritable`). `WritableLocatedRecursiveWith frame
readback … target code` is the recursive simulation property `DataLocatedRecursive
readback` with that premise at the located entry, under the root frame `frame`
(`LocatedRecursiveWith`); `WritableLocatedRecursive readback` is its instance at
`none`. The reference-constructor step
(`LocatedEntryRelation.referenceConstructorLetRecursive`)
establishes it for the constructor it binds, and a scalar setter on `target`
keeps it (`ScalarAreaWritable.replaceObject_withScalarBytes`,
`ScalarAreaWritable.replaceObject_withUSizeField`), and, when `readback` is
`true`, the scalar readback relation `EmbeddedConstructorScalarHeapRelation`
as well (`EmbeddedConstructorScalarHeapRelation.ofScalarSet`,
`EmbeddedConstructorScalarHeapRelation.ofUSizeSet`).

`LocatedEntryRelation.scalarSetRecursive` extends a writable
recursive simulation of `next` to `sset target[w, k] : t := y; next`, under any
root frame, executed
as a call of the external `lean_ctor_set_<t>` of the scalar-setter runtime
layer, when `8 * w + k` fits in 32 bits and the byte position `8 + 8 * w + k`
is a multiple of the store's alignment.
`LocatedEntryRelation.usizeSetRecursive` does the same for
`uset target[i] := y; next`, executed as a call of the external
`lean_ctor_set_usize`, when `i` fits in 32 bits. Both are corollaries of the
step lemmas `LocatedEntryRelation.exists_scalarSetStep` and
`LocatedEntryRelation.exists_usizeSetStep`, stated for every
result relation, which also keep every block set the world avoids (the store
goes only into the object's block) and `CountsReady` at every headroom (the
store is past the count word), so the store keeps the reserved blocks of a
root frame (`RootFrame.Preserves.ofAvoids`). `ScalarSetChain target tail
code` certifies a chain of such setters on `target` followed by `tail`
(`CertiLean.Simulation.Concrete.Data.ScalarSetInternal` builds the writable
simulation of a chain, `ScalarSetChain.writableRecursive`, and
`Heap/ScalarSet.lean` the framed one). `ScalarSetChain.strip target code`
computes the tail of the longest such chain at the front of `code`, and
`ScalarSetChain.strip_chain` proves that `code` is a chain to it.
`CertiLean.Runtime.ScalarSet.exists_constructor` inverts a scalar set at
every byte order into its constructor object, scalar and stored bytes.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`ScalarAreaWritable world sourceState memory target`: when the local `target`
reads the heap object at `address` and that object is a constructor, every
aligned access inside the `size_t` and scalar area of its block
`allocation.embedding address` is writable in `memory`.
-/
def ScalarAreaWritable
    (allocation : BlockAllocation)
    (sourceState : CertiLean.Runtime.State)
    (memory : Memory.State)
    (target : FVarId) : Prop :=
  ∀ {address : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8},
    sourceState.read target = some (.heap address) →
    sourceState.heap address = some object →
    object.payload = .constructor objectFields usizeFields scalarBytes →
    ConstructorScalarSuffixWritable objectFields.length usizeFields.length
      scalarBytes.length memory (allocation.embedding address)

section ReplaceObjectWithScalarBytes

variable
    {allocation : BlockAllocation}
    {sourceState : CertiLean.Runtime.State}
    {memory storedMemory : Memory.State}
    {target : FVarId}
    {address : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value}
    {usizeFields : List UInt64}

include allocation sourceState memory storedMemory target address object objectFields usizeFields

/--
Writing scalar bytes into the constructor object at `address`, paired with a
target store, keeps `ScalarAreaWritable`: the object keeps its field counts and
scalar area length, and a store keeps every writable access.
-/
theorem ScalarAreaWritable.replaceObject_withScalarBytes
    {scalarBytes bytes : List UInt8}
    {offset : Nat}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {storeOffset : Int}
    {storedValue : Value}
    (writable : ScalarAreaWritable allocation sourceState memory target)
    (lookup : sourceState.heap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (bound : offset + bytes.length ≤ scalarBytes.length)
    (stored :
      memory.store chunk block storeOffset storedValue = some storedMemory) :
    ScalarAreaWritable allocation
      (sourceState.replaceObject address (object.withScalarBytes offset bytes))
      storedMemory target := by
  intro readAddress readObject readFields readUsize readBytes read readLookup
    readPayload
  have sourceRead : sourceState.read target = some (.heap readAddress) := read
  by_cases same : readAddress = address
  · subst same
    have replacedLookup :
        sourceState.heap.insert readAddress
            (object.withScalarBytes offset bytes) readAddress =
          some readObject :=
      readLookup
    rw [CertiLean.Runtime.Heap.insert_self] at replacedLookup
    cases replacedLookup
    rw [withScalarBytes_payload object payload bound] at readPayload
    cases readPayload
    rw [length_writeBytes]
    exact (writable sourceRead lookup payload).ofStore stored
  · have otherLookup :
        sourceState.heap.insert address
            (object.withScalarBytes offset bytes) readAddress =
          some readObject :=
      readLookup
    rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact (writable sourceRead otherLookup readPayload).ofStore stored

/--
Writing `size_t` field `index` of the constructor object at `address`, paired
with a target store, keeps `ScalarAreaWritable`: the object keeps its field
counts and scalar area length, and a store keeps every writable access.
-/
theorem ScalarAreaWritable.replaceObject_withUSizeField
    {scalarBytes : List UInt8}
    {index : Nat}
    {word : UInt64}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {storeOffset : Int}
    {storedValue : Value}
    (writable : ScalarAreaWritable allocation sourceState memory target)
    (lookup : sourceState.heap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (stored :
      memory.store chunk block storeOffset storedValue = some storedMemory) :
    ScalarAreaWritable allocation
      (sourceState.replaceObject address (object.withUSizeField index word))
      storedMemory target := by
  intro readAddress readObject readFields readUsize readBytes read readLookup
    readPayload
  have sourceRead : sourceState.read target = some (.heap readAddress) := read
  by_cases same : readAddress = address
  · subst same
    have replacedLookup :
        sourceState.heap.insert readAddress
            (object.withUSizeField index word) readAddress =
          some readObject :=
      readLookup
    rw [CertiLean.Runtime.Heap.insert_self] at replacedLookup
    cases replacedLookup
    rw [withUSizeField_payload object payload] at readPayload
    cases readPayload
    rw [List.length_set]
    exact (writable sourceRead lookup payload).ofStore stored
  · have otherLookup :
        sourceState.heap.insert address
            (object.withUSizeField index word) readAddress =
          some readObject :=
      readLookup
    rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
    exact (writable sourceRead otherLookup readPayload).ofStore stored

end ReplaceObjectWithScalarBytes

/--
`WritableLocatedRecursiveWith frame readback … target code` holds when, under the root premises of
the root frame `frame` (`RootFrame.withPremises`), from every located entry of `code` as in
`DataLocatedRecursive readback` at which `ScalarAreaWritable world sourceState targetMemory target`
holds and whose memory preserves the frame (`RootFrame.withPreserves`), every source execution of
`code` with result `sourceResult` has a recursive generated-body simulation under
`executionContinuation`, related by the result relation of `frame` over
`DataResultRelation readback` (`RootFrame.resultRelation`). It is `LocatedRecursiveWith` at
`frame` with no invariant at the two entry premises `readback = true →
EmbeddedConstructorScalarHeapRelation …` and `ScalarAreaWritable … target`.
-/
def WritableLocatedRecursiveWith
    (frame : Option RootFrame)
    (readback : Bool)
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
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (target : FVarId)
    (code : Code .impure) : Prop :=
  LocatedRecursiveWith frame none program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation sourceJoins sourceResult
    (RootFrame.resultRelation frame
      (DataResultRelation readback program runtime primitives
        projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
    code (entryPremises := [fun allocation sourceState targetMemory =>
      readback = true →
        EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory,
      fun allocation sourceState targetMemory =>
        ScalarAreaWritable allocation sourceState targetMemory target])

/--
`WritableLocatedRecursive readback … target code` is `WritableLocatedRecursiveWith` at the root
frame `none`: from every located entry of `code` as in `DataLocatedRecursive readback` at which
`ScalarAreaWritable world sourceState targetMemory target` holds, every source execution of
`code` with result `sourceResult` has a recursive generated-body simulation under
`executionContinuation`, related by `DataResultRelation readback`.
-/
abbrev WritableLocatedRecursive
    (readback : Bool)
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
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (target : FVarId)
    (code : Code .impure) : Prop :=
  WritableLocatedRecursiveWith none readback program runtime primitives projectionIds
    directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
    sourceJoins sourceResult target code

section Intro

variable
    {frame : Option RootFrame}
    {readback : Bool}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {target : FVarId}
    {code : Code .impure}

include frame readback program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation sourceJoins sourceResult
    target code

/-- `WritableLocatedRecursiveWith` holds when, from the root premises of the frame
(`RootFrame.Premises`), every located entry with the scalar readback relation when `readback`
is `true`, a writable scalar area of `target`, a typed source state, a world that the root
allocation extends and a memory preserving the frame (`RootFrame.Preserves`) has the recursive
simulation of every source execution. -/
theorem WritableLocatedRecursiveWith.intro
    (recursive :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : Runtime.State},
        RootFrame.Premises frame targetLocals rootAllocation →
        LocatedEntryRelation program runtime projectionIds
            directContext lowered.function lowered.stringTable
            functionContinuation loweringState targetLocals targetTemps allocation
            targetMemory sourceJoins sourceState code [] →
        (readback = true →
          EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory) →
        ScalarAreaWritable allocation sourceState targetMemory target →
        SourceStateTyped directContext sourceState →
        rootAllocation.Extends allocation →
        RootFrame.Preserves frame targetMemory →
        Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation
              (RootFrame.resultRelation frame
                (DataResultRelation readback program runtime primitives
                  projectionIds executionContinuation.callContinuation targetLocals
                  rootAllocation))
              sourceResult)
            directContext LP64ClightContext.context loweringState
            (Clight1FunctionEntry program runtime) lowered.function
            executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState code sourceResult [])) :
    WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult target code := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact fun located scalars writable typed extension execution =>
      recursive trivial located scalars writable typed extension trivial execution
  · intro valid avoids below unreserved _ _ _ _ _ located scalars writable typed extension
      preserved execution
    exact recursive ⟨valid, avoids, below, unreserved⟩ located scalars writable typed extension
      preserved execution

/-- `WritableLocatedRecursiveWith` gives, under the root premises of the frame
(`RootFrame.Premises`), the recursive simulation of every source execution from a located entry
with the scalar readback relation when `readback` is `true`, a writable scalar area of `target`,
a typed source state, a world that the root allocation extends and a memory preserving the frame
(`RootFrame.Preserves`). -/
theorem WritableLocatedRecursiveWith.elim
    (recursive :
      WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult target code)
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : Runtime.State}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code [])
    (scalars :
      readback = true →
        EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
          targetMemory)
    (writable : ScalarAreaWritable allocation sourceState targetMemory target)
    (typed : SourceStateTyped directContext sourceState)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame targetMemory)
    (execution : Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (RootFrame.resultRelation frame
            (DataResultRelation readback program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals
              rootAllocation))
          sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult []) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact recursive located scalars writable typed extension execution
  · exact recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located scalars
      writable typed extension preserved execution

end Intro

/-- A memory that preserves the reserved blocks of `frame` keeps doing so across a later memory
that preserves every block set avoided by a world `allocation` extending `rootAllocation` and
valid in the memory, under the root premises of `frame`: the reserved blocks are valid in the
root memory, below the target frontier of `rootAllocation` (`BlockAllocation.Extends.avoids`),
and the memory keeps the root frontier. -/
theorem RootFrame.Preserves.ofAvoids
    {program : CheckedProgram} {runtime : Runtime.Interface} {frame : Option RootFrame}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation} {memory later : Memory.State}
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame memory)
    (keeps :
      ∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
        (∀ block, reserved block → memory.validBlock block) →
        memory.PreservesReservedBlocks reserved later) :
    RootFrame.Preserves frame later := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · trivial
  · have preserved : rootMemory.PreservesReservedBlocks reserved memory := preserved
    refine Memory.State.PreservesReservedBlocks.trans preserved
      (keeps reserved
        (extension.avoids premises.2.1 fun block isReserved =>
          Nat.lt_of_lt_of_le (premises.1 block isReserved) premises.2.2.1)
        fun block isReserved => ?_)
    have rootValid := premises.1 block isReserved
    have frontier := preserved.frontierMonotone
    unfold Memory.State.validBlock at rootValid ⊢
    omega

/--
A `DataLocatedRecursive readback` simulation of `code` is a writable one for
every local `target`: it ignores the `ScalarAreaWritable` premise.
-/
theorem WritableLocatedRecursive.of_dataLocatedRecursive
    {readback : Bool}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (target : FVarId)
    (recursive :
      DataLocatedRecursive readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult code) :
    WritableLocatedRecursive readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult target code :=
  LocatedRecursiveWith.append_entryPremises
    [fun allocation sourceState targetMemory =>
      ScalarAreaWritable allocation sourceState targetMemory target] @recursive

/--
`ScalarSetChain target tail code`: `code` is a sequence of scalar setters
`sset target[w, k] : t := y` and `size_t` setters `uset target[i] := y` on the
local `target` followed by `tail`. Every `sset`'s byte offset `8 * w + k` fits
in 32 bits and its byte position `8 + 8 * w + k` in the object block is a
multiple of the alignment `ScalarSetRuntimeLayer.storeAlignment t` of the
store of `lean_ctor_set_<t>`; every `uset`'s index `i` fits in 32 bits. All
conditions are decidable.
-/
inductive ScalarSetChain (target : FVarId) (tail : Code .impure) :
    Code .impure → Prop where
  | nil : ScalarSetChain target tail tail
  | scalarSet
      {wordIndex offset : Nat}
      {valueId : FVarId}
      {type : Expr}
      {next : Code .impure}
      (offsetFit : 8 * wordIndex + offset < UInt32.size)
      (aligned :
        Int.ofNat (8 + 8 * wordIndex + offset) %
            ScalarSetRuntimeLayer.storeAlignment type =
          0)
      (rest : ScalarSetChain target tail next) :
      ScalarSetChain target tail
        (.sset target wordIndex offset valueId type next)
  | usizeSet
      {index : Nat}
      {valueId : FVarId}
      {next : Code .impure}
      (indexFit : index < UInt32.size)
      (rest : ScalarSetChain target tail next) :
      ScalarSetChain target tail (.uset target index valueId next)

/-- A chain of scalar setters emits the join points of its tail. -/
theorem ScalarSetChain.emitJoinPoints_eq
    {directContext : Direct.Context}
    {target : FVarId}
    {tail code : Code .impure}
    (chain : ScalarSetChain target tail code) :
    Direct.emitJoinPoints directContext code =
      Direct.emitJoinPoints directContext tail := by
  induction chain with
  | nil => rfl
  | scalarSet _ _ _ restJoins =>
      simpa only [Direct.emitJoinPoints] using restJoins
  | usizeSet _ _ restJoins =>
      simpa only [Direct.emitJoinPoints] using restJoins

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/--
`ScalarSetChain.strip target code` removes from the front of `code` the longest run of setters
`sset target[w, k] : t := y` and `uset target[i] := y` on `target` whose conditions of
`ScalarSetChain` hold (`8 * w + k < 2 ^ 32` and the byte position `8 + 8 * w + k` aligned for
`t`; `i < 2 ^ 32`) and returns the code after that run.
The names of the variables are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesDecEq`).
-/
def ScalarSetChain.strip (target : FVarId) : Code .impure → Code .impure
  | code@(.sset objectId wordIndex offset _ type next _) =>
      if objectId.name = target.name ∧ 8 * wordIndex + offset < UInt32.size ∧
          Int.ofNat (8 + 8 * wordIndex + offset) %
              ScalarSetRuntimeLayer.storeAlignment type = 0 then
        ScalarSetChain.strip target next
      else code
  | code@(.uset objectId index _ next _) =>
      if objectId.name = target.name ∧ index < UInt32.size then
        ScalarSetChain.strip target next
      else code
  | code => code

end ByteComparisons

/-- Every code is a chain of scalar setters on `target` followed by
`ScalarSetChain.strip target code`. -/
theorem ScalarSetChain.strip_chain (target : FVarId) :
    (code : Code .impure) → ScalarSetChain target (ScalarSetChain.strip target code) code
  | .sset objectId wordIndex offset valueId type next _ => by
      by_cases conditions :
          objectId.name = target.name ∧ 8 * wordIndex + offset < UInt32.size ∧
            Int.ofNat (8 + 8 * wordIndex + offset) %
                ScalarSetRuntimeLayer.storeAlignment type = 0
      · rw [ScalarSetChain.strip, ite_eq_left_of_eq_true _ _ (eq_true conditions)]
        obtain ⟨names, offsetFit, aligned⟩ := conditions
        obtain rfl : objectId = target := by
          cases objectId
          cases target
          simp_all
        exact .scalarSet offsetFit aligned (ScalarSetChain.strip_chain objectId next)
      · rw [ScalarSetChain.strip, ite_eq_right_of_eq_false _ _ (eq_false conditions)]
        exact .nil
  | .uset objectId index valueId next _ => by
      by_cases conditions : objectId.name = target.name ∧ index < UInt32.size
      · rw [ScalarSetChain.strip, ite_eq_left_of_eq_true _ _ (eq_true conditions)]
        obtain ⟨names, indexFit⟩ := conditions
        obtain rfl : objectId = target := by
          cases objectId
          cases target
          simp_all
        exact .usizeSet indexFit (ScalarSetChain.strip_chain objectId next)
      · rw [ScalarSetChain.strip, ite_eq_right_of_eq_false _ _ (eq_false conditions)]
        exact .nil
  | .let .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach .. | .oset .. | .setTag ..
  | .inc .. | .dec .. | .del .. => .nil
  | .fun _ _ purity => nomatch purity

/--
Every scalar set, at every byte order, writes the stored bytes of a scalar of
its type into the scalar area of a constructor object on the heap: the object
is `.heap address`, the value is `.scalar scalar`, the word index is the
number of object and `size_t` fields, the bytes fit in the scalar area, and
the later state replaces the object with its bytes written at `offset`.
-/
theorem _root_.CertiLean.Runtime.ScalarSet.exists_constructor
    {byteOrder sourceObject wordIndex offset sourceValue type sourceState laterState}
    (setStep :
      CertiLean.Runtime.ScalarSet byteOrder sourceObject wordIndex offset
        sourceValue type sourceState laterState) :
    ∃ (address : CertiLean.Runtime.Address)
      (object : CertiLean.Runtime.HeapObject)
      (objectFields : List CertiLean.Runtime.Value)
      (usizeFields : List UInt64)
      (scalarBytes : List UInt8)
      (scalar : CertiLean.Runtime.Scalar)
      (bytes : List UInt8),
      sourceObject = .heap address ∧
        sourceValue = .scalar scalar ∧
        sourceState.heap address = some object ∧
        object.payload =
          .constructor objectFields usizeFields scalarBytes ∧
        wordIndex = objectFields.length + usizeFields.length ∧
        scalar.MatchesType type ∧
        scalar.storedBytes? byteOrder = some bytes ∧
        offset + bytes.length ≤ scalarBytes.length ∧
        laterState =
          sourceState.replaceObject address
            (object.withScalarBytes offset bytes) := by
  cases setStep with
  | constructor lookup payload index typeMatch stored bound =>
      exact
        ⟨_, _, _, _, _, _, _, rfl, rfl, lookup, payload, index, typeMatch,
          stored, bound, rfl⟩

namespace LocatedEntryRelation

section ExistsScalarSetStep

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

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified

/--
The step of `sset objectId[wordIndex, offset] : type := valueId; next` for
every result relation, under any runtime that includes the scalar-setter
layer: from a located entry of the `sset` at which the scalar area of the
object `objectId` names is writable, with a typed source state and a source
step from `sourceState` to `laterState`, the generated call of
`lean_ctor_set_<type>` on the object, the byte offset `8 * wordIndex + offset`
and the value runs from `targetMemory` to a memory `laterMemory` at which
`next` has a located entry at `laterState`. The step carries the scalar
readback relation `EmbeddedConstructorScalarHeapRelation`, keeps the scalar
area writable and the source state typed, and keeps every block set
`reserved` that the world avoids (it stores only into the object's block)
and `CountsReady` at every headroom (the store is past the count word); every
further entry premise kept by the store (`KeepsReplaceStore`) holds at
`laterState` and `laterMemory` if it holds at the start; and every recursive
simulation of `next` from that entry, for any result relation, extends to one
of the `sset` from the original entry.

`environment`, `setterHeader`, `littleEndian`, `offsetFit` and `aligned` are
as in `scalarSetRecursive`.

Both located entries are anchored at the same lexical root `root` and the same Clight tail
`clightTail`, both arbitrary.
-/
theorem exists_scalarSetStepFilled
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
    {sourceJoins : JoinEnv}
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
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.sset objectId wordIndex offset valueId type next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).scalarSet sourceObject wordIndex offset
        sourceValue type sourceState laterState) :
    ∃ laterMemory,
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps allocation
          laterMemory sourceJoins laterState next clightTail root ∧
        FillsSlots objectId (ScalarMask.scalar offset type) allocation sourceState targetMemory
          allocation laterState laterMemory ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation allocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable allocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom allocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise →
          premise allocation sourceState targetMemory →
          premise allocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState
                (.sset objectId wordIndex offset valueId type next)
                sourceResult clightTail) := by
  have littleStep :
      CertiLean.Runtime.ScalarSet .little sourceObject wordIndex offset
        sourceValue type sourceState laterState := by
    rw [← littleEndian]
    exact setStep
  obtain ⟨address, object, objectFields, usizeFields, scalarBytes, scalar,
      bytes, rfl, rfl, lookup, payload, index, typeMatch, stored, bound,
      rfl⟩ := littleStep.exists_constructor
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectInScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  have valueInScope : lexicalEntry.scope.variables valueId := by
    cases lexicalEntry.ready
    assumption
  let objectCapture :=
    lexicalEntry.capturedReads.capture objectInScope objectRead
  let valueCapture :=
    lexicalEntry.capturedReads.capture valueInScope valueRead
  obtain ⟨supported, objectExpression, offsetExpression, valueExpression,
      childStatements, type_eq, objectEmission, offsetEmission,
      valueEmission, childEmission, updateEmission, parentEmission⟩ :=
    located.entry.emissionReady.scalarSet
  subst type_eq
  have objectExpression_eq :
      objectExpression =
        .local objectCapture.sourceName objectCapture.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans objectCapture.argumentEmission)
  subst objectExpression
  have valueExpression_eq :
      valueExpression =
        .local valueCapture.sourceName valueCapture.sourceSurfaceType :=
    Except.ok.inj (valueEmission.symm.trans valueCapture.argumentEmission)
  subst valueExpression
  let header :
      ScalarSetHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader supported :=
    setterHeader rfl
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let objectLocal := objectCapture.toCapturedLocalRead (primitives := primitives)
  let valueLocal := valueCapture.toCapturedLocalRead (primitives := primitives)
  let lowering :=
    CertiLean.EmitC.ScalarSet.loweringCertificate_of_emission compatibility
      (by simpa [ScalarSetHeaderClight.spec] using header.identifier_eq)
      objectLocal valueLocal wordIndex offset offsetExpression offsetEmission
  have offsetExpression_eq :
      offsetExpression = lowering.offsetExpression :=
    Except.ok.inj (offsetEmission.symm.trans lowering.offsetEmission)
  rcases lexicalEntry.objectRepresentationsReady.scalarSet_object with
    ⟨sourceType, sourceTypeLookup, sourceObjectType⟩
  have objectType : objectLocal.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType objectCapture.argumentEmission
      sourceTypeLookup sourceObjectType
  have typed : scalar.impureType = supported.supported.expr := typeMatch
  have valueLocalType :
      directContext.localType valueId = some supported.supported.expr := by
    rw [sourceTyped.localType_of_scalar valueRead, typed]
  have valueEmbedded :
      EmbeddedValueRelation allocation.embedding (.scalar scalar)
        valueCapture.targetValue :=
    valueCapture.valueRelated
  have valueRelated := valueEmbedded.representation
  have evaluates :=
    scalarSetArguments_evaluate lowering objectType offsetFit
      (valueLocal.scalarFieldType_typeOf valueLocalType)
      (ValueRelation.canonical_clightValueType valueRelated typed)
  have objectRelated :
      EmbeddedValueRelation allocation.embedding (.heap address)
        objectCapture.targetValue :=
    objectCapture.valueRelated
  have objectTarget :
      objectCapture.targetValue =
        .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp objectRelated).2
  have size :
      Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk supported) =
        bytes.length := by
    rw [← Memory.encode_length _ valueCapture.targetValue,
      ValueRelation.encode_storedBytes valueRelated typed stored]
    simp [Memory.injectBytes]
  have access :
      targetMemory.validAccess (ScalarSetRuntimeLayer.valueChunk supported)
          (allocation.embedding address)
          (Int.ofNat (8 + (8 * wordIndex + offset))) .writable =
        true := by
    have position :
        8 + 8 * objectFields.length + (8 * usizeFields.length + offset) =
          8 + (8 * wordIndex + offset) := by
      omega
    have alignedAt :
        Int.ofNat (8 + (8 * wordIndex + offset)) %
            Memory.chunkAlignment
              (ScalarSetRuntimeLayer.valueChunk supported) =
          0 := by
      rw [← ScalarSetRuntimeLayer.storeAlignment_supported, ← Nat.add_assoc]
      exact aligned
    rw [← position]
    exact
      writable objectRead lookup payload _ _
        (by unfold constructorScalarBytes; omega)
        (by
          rw [position]
          unfold Memory.aligned
          exact decide_eq_true alignedAt)
  obtain ⟨laterMemory, call, laterRelation, notLocal, storedMemory⟩ :=
    GeneratedFunctionStateRelation.exists_scalarSetCall
      (fieldType := supported) (target := valueCapture.targetValue)
      includes located.entry.invariant.state littleStep offsetFit access
  have updateCall :
      Direct.emitScalarUpdate directContext objectId wordIndex offset valueId
          supported.supported.expr =
        .ok
          (.expression
            (.call
              (Direct.runtimeFunctionWithPrototype supported.update
                .void (CertiLean.EmitC.ScalarSet.surfaceParameters supported))
              [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                lowering.offsetExpression,
                .local valueCapture.sourceName valueCapture.sourceSurfaceType]
              .void)) := by
    rw [← offsetExpression_eq]
    simpa [Direct.runtimeCallWithPrototype,
      CertiLean.EmitC.ScalarSet.surfaceParameters,
      ScalarSetHeaderClight.scalarUpdateParameterTypes_eq] using
      updateEmission
  have blockCall :
      Direct.emitBasicBlock directContext
          (.sset objectId wordIndex offset valueId supported.supported.expr
            next) =
        .ok
          (.expression
            (.call
              (Direct.runtimeFunctionWithPrototype supported.update
                .void (CertiLean.EmitC.ScalarSet.surfaceParameters supported))
              [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                lowering.offsetExpression,
                .local valueCapture.sourceName valueCapture.sourceSurfaceType]
              .void) ::
            childStatements) := by
    rw [← offsetExpression_eq]
    simpa [Direct.runtimeCallWithPrototype,
      CertiLean.EmitC.ScalarSet.surfaceParameters,
      ScalarSetHeaderClight.scalarUpdateParameterTypes_eq] using
      parentEmission
  have childLocated :=
    located.afterSetter laterRelation
      (fun lexicalEntry =>
        lexicalEntry.scalarSetNext
          (lexicalEntry.capturedReads.afterStore (fun _ => rfl) storedMemory
            notLocal))
      (fun ready => ready.scalarSet_next)
      (fun ready => ready.mapCurrent fun ⟨ready⟩ => ⟨ready.scalarSet_next⟩)
      DeclaredLocals.scalarSetNext (by simp only [Direct.emitJoinPoints])
      blockCall childEmission lowering.lowerFunction lowering.lowerArguments
  refine
    ⟨laterMemory, childLocated,
      fun _ _ partialReads =>
        (partialReads.scalarSet objectRead (fun _ _ otherLookup =>
            located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
          littleStep rfl valueRelated offsetFit
          (ScalarSetRuntimeLayer.scalarAssignment_of_store
            (composites := program.composites) offsetFit storedMemory)),
      fun scalars =>
        EmbeddedConstructorScalarHeapRelation.ofScalarSet scalars
          (fun _ _ otherLookup =>
            located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
          littleStep rfl valueRelated offsetFit
          (ScalarSetRuntimeLayer.scalarAssignment_of_store
            (composites := program.composites) offsetFit storedMemory),
      writable.replaceObject_withScalarBytes lookup payload bound storedMemory,
      sourceTyped.ofReads fun _ => rfl,
      fun reserved avoids =>
        Memory.State.PreservesReservedBlocks.store
          (avoids address
            (located.entry.invariant.state.runtime.heapAddressBelow lookup))
          storedMemory,
      fun counts =>
        counts.replaceObject_store located.entry.invariant.state.runtime lookup
          (by rw [withScalarBytes_header])
          (by rw [Int.ofNat_eq_natCast]; omega) storedMemory,
      fun _ keeps holds =>
        keeps located.entry.invariant.state.runtime lookup
          (by rw [withScalarBytes_header]) ⟨_, _, _, withScalarBytes_payload object payload bound⟩
          (by rw [Int.ofNat_eq_natCast]; omega) storedMemory holds,
      ?_⟩
  intro resultRelation sourceResult child
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let target :=
    CertiLean.EmitC.ScalarSetExecution.resolvedTarget
      (temps := targetTemps) certified header globalLaws
      (functionClassification program runtime)
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (environment.functionNames.scalarSetIdentifierAbsent header)))
  have classify :
      (clightModel program runtime).classifyFunction
          (CertiLean.EmitC.ScalarSet.functionExpression header).typeOf =
        some
          (CertiLean.EmitC.ScalarSet.clightParameters
              LP64ClightContext.context supported,
            .void, Clight.defaultCallingConvention) := by
    simpa [CertiLean.EmitC.ScalarSet.functionExpression,
      CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType, Clight.Expr.typeOf] using
      target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps targetMemory
        (CertiLean.EmitC.ScalarSet.functionExpression header)
        target.target.functionValue := by
    simpa [CertiLean.EmitC.ScalarSet.functionExpression,
      CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType] using
      target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction
          target.target.functionValue =
        some
          (.external
            (CertiLean.EmitC.ScalarSet.external LP64ClightContext.context
              supported)
            (CertiLean.EmitC.ScalarSet.clightParameters
              LP64ClightContext.context supported)
            .void Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq,
      CertiLean.EmitC.ScalarSet.fundef_eq_external]
  have externalCall :
      runtime.externalCall
          (CertiLean.EmitC.ScalarSet.external LP64ClightContext.context
            supported)
          [objectCapture.targetValue,
            constructorNaturalValue (8 * wordIndex + offset),
            valueCapture.targetValue]
          targetMemory runtime.emptyTrace .undefined laterMemory := by
    rw [objectTarget, ScalarSetRuntimeLayer.scalarExternal_eq]
    exact call
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.scalarSet
      objectRead valueRead setStep updateCall lowering.lowerFunction
      lowering.lowerArguments child.simulation classify evaluateFunction
      evaluates findFunction externalCall
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .scalarSet resources
    }⟩

theorem exists_scalarSetStep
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
    {sourceJoins : JoinEnv}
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
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.sset objectId wordIndex offset valueId type next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).scalarSet sourceObject wordIndex offset
        sourceValue type sourceState laterState) :
    ∃ laterMemory,
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps allocation
          laterMemory sourceJoins laterState next clightTail root ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation allocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable allocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom allocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise →
          premise allocation sourceState targetMemory →
          premise allocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState
                (.sset objectId wordIndex offset valueId type next)
                sourceResult clightTail) := by
  obtain ⟨a, l, _, rest⟩ :=
    exists_scalarSetStepFilled (executionContinuation := executionContinuation)
      includes environment littleEndian setterHeader offsetFit aligned located writable sourceTyped objectRead valueRead setStep
  exact ⟨a, l, rest⟩

/--
`sset objectId[wordIndex, offset] : type := valueId; next` extends a writable recursive simulation
of `next` for `objectId` (`WritableLocatedRecursiveWith frame readback`) to the `sset`, under the
same execution continuation and root frame, for any runtime that includes the scalar-setter layer.
The step is the generated call of `lean_ctor_set_<type>` on the object, the byte offset
`8 * wordIndex + offset` and the value; it stores the value at byte `8 + 8 * wordIndex + offset`
of the object's block, which the `ScalarAreaWritable` premise makes writable. The store keeps
every block set that the world avoids, so it keeps the reserved blocks of a root frame
(`RootFrame.Preserves.ofAvoids`).


`environment` identifies the checked program, the function's compiler context
and its emitted names, `setterHeader` the header certificate of the external
`lean_ctor_set_<type>`, and `littleEndian` the source byte order.
`offsetFit` and `aligned` are the conditions of `ScalarSetChain.scalarSet`.
The step is `exists_scalarSetStep`.
-/
theorem scalarSetRecursive
    {frame : Option RootFrame}
    {readback : Bool}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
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
    (nextRecursive :
      WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult objectId next) :
    WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult objectId
      (.sset objectId wordIndex offset valueId type next) := by
  refine WritableLocatedRecursiveWith.intro ?_
  intro loweringState targetTemps allocation targetMemory sourceState premises located
    scalars writable sourceTyped rootExtension preserved sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, childLocated, laterScalars, laterWritable, laterTyped, storeFrame, -, -, extend⟩ :=
    exists_scalarSetStep (executionContinuation := executionContinuation)
      includes environment littleEndian setterHeader offsetFit aligned located
      writable sourceTyped objectRead valueRead setStep
  obtain ⟨child⟩ :=
    WritableLocatedRecursiveWith.elim nextRecursive premises childLocated
      (fun readback_eq => laterScalars (scalars readback_eq)) laterWritable
      laterTyped rootExtension
      (RootFrame.Preserves.ofAvoids premises rootExtension preserved
        fun reserved avoids _ => storeFrame reserved avoids)
      nextExecution
  exact extend child

/--
The step of `uset objectId[index] := valueId; next` for every result relation,
under any runtime that includes the scalar-setter layer: from a located entry
of the `uset` at which the scalar area of the object `objectId` names is
writable, with a typed source state and a source step from `sourceState` to
`laterState`, the generated call of `lean_ctor_set_usize` on the object, the
index and the value runs from `targetMemory` to a memory `laterMemory` at
which `next` has a located entry at `laterState`. The step carries the scalar
readback relation `EmbeddedConstructorScalarHeapRelation`, keeps the scalar
area writable and the source state typed, and keeps every block set
`reserved` that the world avoids (it stores only into the object's block)
and `CountsReady` at every headroom (the store is past the count word); every
further entry premise kept by the store (`KeepsReplaceStore`) holds at
`laterState` and `laterMemory` if it holds at the start; and every recursive
simulation of `next` from that entry, for any result relation, extends to one
of the `uset` from the original entry.

`environment`, `setterHeader` and `indexFit` are as in `usizeSetRecursive`.

Both located entries are anchored at the same lexical root `root` and the same Clight tail
`clightTail`, both arbitrary.
-/
theorem exists_usizeSetStepFilled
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
    {sourceJoins : JoinEnv}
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
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.uset objectId index valueId next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).usizeSet sourceObject index sourceValue
        sourceState laterState) :
    ∃ laterMemory,
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps allocation
          laterMemory sourceJoins laterState next clightTail root ∧
        FillsSlots objectId (ScalarMask.usize index) allocation sourceState targetMemory
          allocation laterState laterMemory ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation allocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable allocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom allocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise →
          premise allocation sourceState targetMemory →
          premise allocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.uset objectId index valueId next)
                sourceResult clightTail) := by
  have runtimeStep :
      CertiLean.Runtime.USizeSet sourceObject index sourceValue sourceState
        laterState :=
    setStep
  obtain ⟨address, object, objectFields, usizeFields, scalarBytes, word,
      rfl, rfl, lookup, payload, base, inBounds, rfl⟩ :
      ∃ (address : CertiLean.Runtime.Address)
        (object : CertiLean.Runtime.HeapObject)
        (objectFields : List CertiLean.Runtime.Value)
        (usizeFields : List UInt64)
        (scalarBytes : List UInt8)
        (word : UInt64),
        sourceObject = .heap address ∧
          sourceValue = .scalar (.usize word) ∧
          sourceState.heap address = some object ∧
          object.payload =
            .constructor objectFields usizeFields scalarBytes ∧
          objectFields.length ≤ index ∧
          index - objectFields.length < usizeFields.length ∧
          laterState =
            sourceState.replaceObject address
              (object.withUSizeField (index - objectFields.length) word) := by
    cases runtimeStep with
    | constructor lookup payload base inBounds =>
        exact
          ⟨_, _, _, _, _, _, rfl, rfl, lookup, payload, base, inBounds, rfl⟩
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectInScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  have valueInScope : lexicalEntry.scope.variables valueId := by
    cases lexicalEntry.ready
    assumption
  let objectCapture :=
    lexicalEntry.capturedReads.capture objectInScope objectRead
  let valueCapture :=
    lexicalEntry.capturedReads.capture valueInScope valueRead
  obtain ⟨objectExpression, indexExpression, valueExpression, childStatements,
      objectEmission, indexEmission, valueEmission, childEmission,
      parentEmission⟩ :=
    located.entry.emissionReady.usizeSet
  have objectExpression_eq :
      objectExpression =
        .local objectCapture.sourceName objectCapture.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans objectCapture.argumentEmission)
  subst objectExpression
  have valueExpression_eq :
      valueExpression =
        .local valueCapture.sourceName valueCapture.sourceSurfaceType :=
    Except.ok.inj (valueEmission.symm.trans valueCapture.argumentEmission)
  subst valueExpression
  let header :
      USizeSetHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader :=
    setterHeader
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let objectLocal := objectCapture.toCapturedLocalRead (primitives := primitives)
  let valueLocal := valueCapture.toCapturedLocalRead (primitives := primitives)
  let lowering :=
    CertiLean.EmitC.USizeSet.loweringCertificate_of_emission compatibility
      (by simpa [USizeSetHeaderClight.spec] using header.identifier_eq)
      objectLocal valueLocal index indexExpression indexEmission
  have indexExpression_eq :
      indexExpression = lowering.indexExpression :=
    Except.ok.inj (indexEmission.symm.trans lowering.indexEmission)
  rcases lexicalEntry.objectRepresentationsReady.usizeSet_object with
    ⟨sourceType, sourceTypeLookup, sourceObjectType⟩
  have objectType : objectLocal.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType objectCapture.argumentEmission
      sourceTypeLookup sourceObjectType
  have valueLocalType :
      directContext.localType valueId = some SupportedType.usize.expr := by
    rw [sourceTyped.localType_of_scalar valueRead]
    rfl
  have valueEmbedded :
      EmbeddedValueRelation allocation.embedding (.scalar (.usize word))
        valueCapture.targetValue :=
    valueCapture.valueRelated
  have valueTarget : valueCapture.targetValue = .long word :=
    ValueRelation.target_unique valueEmbedded.representation
      (ValueRelation.usize word)
  have evaluates :=
    usizeSetArguments_evaluate lowering objectType
      (Nat.lt_of_lt_of_le
        (UInt32.toNat_ofNat_of_lt' indexFit ▸ (UInt32.ofNat index).toBitVec.isLt :
          index < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide) (by decide)))
      (valueLocal.usizeType_typeOf valueLocalType) valueTarget
  have objectRelated :
      EmbeddedValueRelation allocation.embedding (.heap address)
        objectCapture.targetValue :=
    objectCapture.valueRelated
  have objectTarget :
      objectCapture.targetValue =
        .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp objectRelated).2
  have access :
      targetMemory.validAccess .int64 (allocation.embedding address)
          (Int.ofNat (8 + 8 * index)) .writable =
        true := by
    have position :
        8 + 8 * objectFields.length + 8 * (index - objectFields.length) =
          8 + 8 * index := by
      omega
    rw [← position]
    exact
      writable objectRead lookup payload .int64 _
        (by
          show 8 * (index - objectFields.length) + 8 ≤
            8 * usizeFields.length + scalarBytes.length
          omega)
        (by
          rw [position]
          unfold Memory.aligned
          have divisible : Int.ofNat (8 + 8 * index) % 8 = 0 := by
            rw [Int.ofNat_eq_natCast]
            omega
          exact decide_eq_true divisible)
  obtain ⟨laterMemory, call, laterRelation, notLocal, storedMemory⟩ :=
    GeneratedFunctionStateRelation.exists_usizeSetCall includes
      located.entry.invariant.state runtimeStep indexFit access
  have parentCall :
      Direct.emitBasicBlock directContext (.uset objectId index valueId next) =
        .ok
          (.expression
            (.call
              (Direct.runtimeFunctionWithPrototype USizeSetHeaderClight.name
                .void CertiLean.EmitC.USizeSet.surfaceParameters)
              [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                lowering.indexExpression,
                .local valueCapture.sourceName valueCapture.sourceSurfaceType]
              .void) ::
            childStatements) := by
    rw [← indexExpression_eq]
    simpa [Direct.runtimeCallWithPrototype, USizeSetHeaderClight.name,
      CertiLean.EmitC.USizeSet.surfaceParameters] using parentEmission
  have childLocated :=
    located.afterSetter laterRelation
      (fun lexicalEntry =>
        lexicalEntry.usizeSetNext
          (lexicalEntry.capturedReads.afterStore (fun _ => rfl) storedMemory
            notLocal))
      (fun ready => ready.usizeSet_next)
      (fun ready => ready.mapCurrent fun ⟨ready⟩ => ⟨ready.usizeSet_next⟩)
      DeclaredLocals.usizeSetNext (by simp only [Direct.emitJoinPoints])
      parentCall childEmission lowering.lowerFunction lowering.lowerArguments
  refine
    ⟨laterMemory, childLocated,
      fun _ _ partialReads =>
        (partialReads.usizeSet objectRead (fun _ _ otherLookup =>
            located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
          runtimeStep indexFit
          (ScalarSetRuntimeLayer.usizeAssignment_of_store
            (composites := program.composites) indexFit storedMemory)),
      fun scalars =>
        EmbeddedConstructorScalarHeapRelation.ofUSizeSet scalars
          (fun _ _ otherLookup =>
            located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
          runtimeStep indexFit
          (ScalarSetRuntimeLayer.usizeAssignment_of_store
            (composites := program.composites) indexFit storedMemory),
      writable.replaceObject_withUSizeField lookup payload storedMemory,
      sourceTyped.ofReads fun _ => rfl,
      fun reserved avoids =>
        Memory.State.PreservesReservedBlocks.store
          (avoids address
            (located.entry.invariant.state.runtime.heapAddressBelow lookup))
          storedMemory,
      fun counts =>
        counts.replaceObject_store located.entry.invariant.state.runtime lookup
          (by rw [withUSizeField_header])
          (by rw [Int.ofNat_eq_natCast]; omega) storedMemory,
      fun _ keeps holds =>
        keeps located.entry.invariant.state.runtime lookup
          (by rw [withUSizeField_header]) ⟨_, _, _, withUSizeField_payload object payload _ _⟩
          (by rw [Int.ofNat_eq_natCast]; omega) storedMemory holds,
      ?_⟩
  intro resultRelation sourceResult child
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let target :=
    CertiLean.EmitC.USizeSetExecution.resolvedTarget
      (temps := targetTemps) certified header globalLaws
      (functionClassification program runtime)
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (environment.functionNames.usizeSetIdentifierAbsent header)))
  have classify :
      (clightModel program runtime).classifyFunction
          (CertiLean.EmitC.USizeSet.functionExpression header).typeOf =
        some
          (CertiLean.EmitC.USizeSet.clightParameters
              LP64ClightContext.context,
            .void, Clight.defaultCallingConvention) := by
    simpa [CertiLean.EmitC.USizeSet.functionExpression,
      CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType, Clight.Expr.typeOf] using
      target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps targetMemory
        (CertiLean.EmitC.USizeSet.functionExpression header)
        target.target.functionValue := by
    simpa [CertiLean.EmitC.USizeSet.functionExpression,
      CertiLean.EmitC.RuntimeHeaderClight.voidFunctionType] using
      target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction
          target.target.functionValue =
        some
          (.external
            (CertiLean.EmitC.USizeSet.external LP64ClightContext.context)
            (CertiLean.EmitC.USizeSet.clightParameters
              LP64ClightContext.context)
            .void Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq,
      CertiLean.EmitC.USizeSet.fundef_eq_external]
  have externalCall :
      runtime.externalCall
          (CertiLean.EmitC.USizeSet.external LP64ClightContext.context)
          [objectCapture.targetValue, constructorNaturalValue index,
            valueCapture.targetValue]
          targetMemory runtime.emptyTrace .undefined laterMemory := by
    rw [objectTarget, valueTarget, ScalarSetRuntimeLayer.usizeExternal_eq]
    exact call
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.usizeSet
      objectRead valueRead setStep objectCapture.argumentEmission
      valueCapture.argumentEmission lowering.indexEmission
      (by
        simpa [USizeSetHeaderClight.name,
          CertiLean.EmitC.USizeSet.surfaceParameters,
          CertiLean.EmitC.USizeSet.functionExpression] using
          lowering.lowerFunction)
      lowering.lowerArguments child.simulation classify evaluateFunction
      evaluates findFunction externalCall
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .usizeSet resources
    }⟩

theorem exists_usizeSetStep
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
    {sourceJoins : JoinEnv}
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
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.uset objectId index valueId next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).usizeSet sourceObject index sourceValue
        sourceState laterState) :
    ∃ laterMemory,
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps allocation
          laterMemory sourceJoins laterState next clightTail root ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation allocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable allocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom allocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise →
          premise allocation sourceState targetMemory →
          premise allocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.uset objectId index valueId next)
                sourceResult clightTail) := by
  obtain ⟨a, l, _, rest⟩ :=
    exists_usizeSetStepFilled (executionContinuation := executionContinuation)
      includes environment setterHeader indexFit located writable sourceTyped objectRead valueRead setStep
  exact ⟨a, l, rest⟩

/--
`uset objectId[index] := valueId; next` extends a writable recursive simulation of `next` for
`objectId` (`WritableLocatedRecursiveWith frame readback`) to the `uset`, under the same execution
continuation and root frame, for any runtime that includes the scalar-setter layer. The step is
the generated call of `lean_ctor_set_usize` on the object, the index and the value; it stores the
value at byte `8 + 8 * index` of the object's block, which the `ScalarAreaWritable` premise makes
writable. The store keeps every block set that the world avoids, so it keeps the reserved blocks
of a root frame (`RootFrame.Preserves.ofAvoids`).


`environment` identifies the checked program, the function's compiler context
and its emitted names, and `setterHeader` the header certificate of the
external `lean_ctor_set_usize`. `indexFit` is the condition of
`ScalarSetChain.usizeSet`. The step is `exists_usizeSetStep`.
-/
theorem usizeSetRecursive
    {frame : Option RootFrame}
    {readback : Bool}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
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
    (nextRecursive :
      WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult objectId next) :
    WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult objectId
      (.uset objectId index valueId next) := by
  refine WritableLocatedRecursiveWith.intro ?_
  intro loweringState targetTemps allocation targetMemory sourceState premises located
    scalars writable sourceTyped rootExtension preserved sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, childLocated, laterScalars, laterWritable, laterTyped, storeFrame, -, -, extend⟩ :=
    exists_usizeSetStep (executionContinuation := executionContinuation)
      includes environment setterHeader indexFit located writable sourceTyped
      objectRead valueRead setStep
  obtain ⟨child⟩ :=
    WritableLocatedRecursiveWith.elim nextRecursive premises childLocated
      (fun readback_eq => laterScalars (scalars readback_eq)) laterWritable
      laterTyped rootExtension
      (RootFrame.Preserves.ofAvoids premises rootExtension preserved
        fun reserved avoids _ => storeFrame reserved avoids)
      nextExecution
  exact extend child

end ExistsScalarSetStep

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
