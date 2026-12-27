/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Warm.Tables

/-!
# Statics placed by their initializers

`StaticValues.PlacedAt` (Simulation/Concrete/Body/Ground.lean) says that the global of each name of a
table holds a word that the world relates to the value of the name. This file proves it from the
runs of the initializers that store those words, for every table and every program:

* `InitializerRun`: a sequence of Clight runs of initializer functions (`InitRun`), each followed by
  the store of the word it returns into the global of its name, at the chunk of the value
  (`OnceStatics.slotChunk`), with that word related to the value of the name.
* `InitializerRun.placedAt`: after such a sequence the table is `PlacedAt` at the signatures of
  every direct context of the sequence.
* `InitializerRun.cons_of_callRun`: one more initializer from a `ClightCallRun` of a function
  without parameters whose source call returns the value of the name, so the value of the table is
  the result of the source run of the initializer, not a supplied one.
* `Closing.tablesWarm_of_initializerRun`: the premise `Closing.TablesWarm` of the warm module
  claims from such a sequence and warm once cells.

What is not proved here: the steps of the generated statement that calls an initializer and
assigns its result to the global (and marks an object persistent) are not composed with these
runs; the sequence records the Clight run of the initializer function and the store of its result.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open OnceColdRuntimeLayer (InitRun InitSilent)

/--
The initializers of the table `entries` with the values `value` ran from the world `allocation`
and the memory `memory` to the world `final` and the memory `finalMemory`: for each entry
`(name, identifier)`, after the entries before it (the tail of the list), an initializer function
ran without parameters (`InitRun`) to a memory that preserves the `reserved` blocks and returned a
word related to `value name` in a later world, and the word was stored at offset 0 of the global
block of `identifier`, a reserved block apart from the globals of the earlier entries, at the chunk
of the value, where it reads back. The value has the IR type of every signature that a context of
`contexts` gives the name.
-/
inductive InitializerRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (contexts : List EmitC.Direct.Context) (value : Name → SourceValue)
    (reserved : Block → Prop) :
    List (Name × Clight.Ident) → BlockAllocation → Memory.State → BlockAllocation →
      Memory.State → Prop
  /-- No initializer ran. -/
  | nil (allocation : BlockAllocation) (memory : Memory.State) :
      InitializerRun program runtime contexts value reserved [] allocation memory allocation memory
  /-- The initializer of `name` ran after those of `entries` and its word was stored. -/
  | cons {entries : List (Name × Clight.Ident)} {name : Name} {identifier : Clight.Ident}
      {block : Block} {init word : Value}
      {allocation earlierAllocation final : BlockAllocation}
      {memory earlierMemory initialized stored : Memory.State}
      (earlier :
        InitializerRun program runtime contexts value reserved entries allocation memory
          earlierAllocation earlierMemory)
      (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
      (reservedBlock : reserved block)
      (apart : ∀ entry ∈ entries, (Global.ofProgram program.input).findSymbol entry.2 ≠ some block)
      (typed : ∀ context ∈ contexts, ∀ info,
        EmitC.Direct.requireFunction context name = .ok info →
          GeneratedValueType (value name) info.signature.type)
      (run : InitRun program runtime init earlierMemory initialized word)
      (preserves : earlierMemory.PreservesReservedBlocks reserved initialized)
      (extends_ : earlierAllocation.Extends final)
      (related : final.ValueRelation (value name) word)
      (store : initialized.store (OnceStatics.slotChunk (value name)) block 0 word = some stored)
      (load : stored.load (OnceStatics.slotChunk (value name)) block 0 = some word) :
      InitializerRun program runtime contexts value reserved ((name, identifier) :: entries)
        allocation memory final stored

namespace InitializerRun

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {contexts : List EmitC.Direct.Context} {value : Name → SourceValue} {reserved : Block → Prop}

/-- After the initializers of `entries`, the table of `entries` with the values `value` is placed
at the signatures of every context of `contexts`. -/
theorem placedAt {entries : List (Name × Clight.Ident)}
    {allocation final : BlockAllocation} {memory finalMemory : Memory.State}
    (run :
      InitializerRun program runtime contexts value reserved entries allocation memory final
        finalMemory) :
    ∀ context ∈ contexts,
      (StaticValues.mk entries value).PlacedAt context program.input reserved final
        finalMemory := by
  induction run with
  | nil allocation memory =>
      intro context _
      exact StaticValues.placed_nil _ _ _ _ _
  | cons _ symbol reservedBlock apart typed _ preserves extends_ related store load
      placedEarlier =>
      intro context contextMember entry member
      cases member with
      | head =>
          exact ⟨_, _, symbol, reservedBlock, typed context contextMember, load, related⟩
      | tail _ member =>
          obtain ⟨block, word, entrySymbol, entryReserved, entryTyped, entryLoad, entryRelated⟩ :=
            placedEarlier context contextMember entry member
          refine ⟨block, word, entrySymbol, entryReserved, entryTyped, ?_,
            entryRelated.transport extends_⟩
          rw [← (Memory.State.store_agreesAt_of_ne
              (by rintro rfl; exact apart entry member entrySymbol) store).load _ 0,
            ← (preserves.agrees block entryReserved).load _ 0, entryLoad]

/--
One more initializer, from the Clight refinement of its source call: when the table of `entries`
was initialized up to the world `earlierAllocation` and the memory `earlierMemory`, related to the
source state `state` with every reserved block valid, and the function `initFunction` without
parameters, found at `init`, refines a source call from `state` that returned `value name` in
`finalState` (`ClightCallRun`) without emitting events (`InitSilent`), the run of `initFunction`
and the store of its result into the writable global of `identifier` extend the sequence to the
table with `(name, identifier)` in front, in a world and memory related to `finalState` with every
reserved block still valid. The value is that of `type`, which emits as `surface` and lowers to
`valueType`, so the stored word reads back at the chunk of the value.
-/
theorem cons_of_callRun {projectionIds : ProjectionHeaderClight.Identifiers}
    {entries : List (Name × Clight.Ident)} {name : Name} {identifier : Clight.Ident}
    {block : Block} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {init : Value} {type : Lean.Expr}
    {surface : Surface.CType} {valueType : Clight.CType}
    {allocation earlierAllocation : BlockAllocation} {memory earlierMemory : Memory.State}
    (earlier :
      InitializerRun program runtime contexts value reserved entries allocation memory
        earlierAllocation earlierMemory)
    (initRefines :
      ClightCallRun program runtime projectionIds initFunction resultTyped [] state finalState
        (value name))
    (initSilent : InitSilent program runtime initFunction)
    (parameters : initFunction.parameters = [])
    (initFound : (clightModel program runtime).findFunction init = some (.internal initFunction))
    (valueTyped : GeneratedValueType (value name) type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (reservedBlock : reserved block)
    (apart : ∀ entry ∈ entries, (Global.ofProgram program.input).findSymbol entry.2 ≠ some block)
    (typed : ∀ context ∈ contexts, ∀ info,
      EmitC.Direct.requireFunction context name = .ok info →
        GeneratedValueType (value name) info.signature.type)
    (relation : AllocationStateRelation projectionIds reserved earlierAllocation state earlierMemory)
    (reservedValid : ∀ block, reserved block → earlierMemory.validBlock block)
    (writable :
      earlierMemory.validAccess (OnceStatics.slotChunk (value name)) block 0 .writable = true)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    ∃ final stored,
      InitializerRun program runtime contexts value reserved ((name, identifier) :: entries)
        allocation memory final stored ∧
      AllocationStateRelation projectionIds reserved final finalState stored ∧
      ∀ block, reserved block → stored.validBlock block := by
  obtain ⟨word, initialized, final, traces, steps, extension, frame, finalRelation, related, -⟩ :=
    initRefines reserved earlierAllocation earlierMemory [] caller callerLocals callerTemps .stop
      temporary relation reservedValid .nil (by rw [parameters]; exact .nil)
  have run : InitRun program runtime init earlierMemory initialized word :=
    ⟨initFunction, caller, temporary, callerLocals, callerTemps, .stop, traces, initFound,
      steps, initSilent caller temporary callerLocals callerTemps earlierMemory traces _ steps⟩
  have writable' :
      initialized.validAccess (OnceStatics.slotChunk (value name)) block 0 .writable = true :=
    ((frame.agrees block reservedBlock).validAccess _ 0 .writable).symm.trans writable
  obtain ⟨stored, store⟩ := initialized.store_exists_of_validAccess _ block 0 word writable'
  have load : stored.load (OnceStatics.slotChunk (value name)) block 0 = some word := by
    rw [Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical
        (valueTyped.accessMode_slotChunk surfaceEmission slotLowering)
        (valueTyped.canonicalFor surfaceEmission slotLowering related.representation)]
    rfl
  refine ⟨final, stored,
    .cons earlier symbol reservedBlock apart typed run frame extension related store load,
    finalRelation.storeReserved reservedBlock store, fun other member => ?_⟩
  unfold Memory.State.validBlock
  rw [Memory.State.nextBlock_store store]
  exact frame.validBlock (reservedValid other member)

end InitializerRun

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The premise `TablesWarm` of the warm module claims holds after the initializers of the statics
`pointers` at the direct contexts of the members `members` (`InitializerRun.placedAt`) when the once
cells `cells` are warm in the final memory. -/
theorem tablesWarm_of_initializerRun {program : CheckedProgram} {runtime : Runtime.Interface}
    {members : List Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Lean.Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {reserved : Block → Prop} {allocation final : BlockAllocation}
    {memory finalMemory : Memory.State}
    (run :
      InitializerRun program runtime (members.map (·.directContext)) value reserved pointers
        allocation memory final finalMemory)
    (warm :
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
        reserved final finalMemory) :
    TablesWarm members program.input pointers cells value reserved final finalMemory :=
  ⟨fun _ member => run.placedAt _ (List.mem_map_of_mem member), warm⟩

end CertiLean.EndToEnd.Closing
