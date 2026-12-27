/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Once
public import CertiLean.Simulation.Concrete.Body.Once.Cold

/-! # Readers after publishing a once cell

`OnceRunsAt` states that a reader runs at a given world and memory: each typed source run with
`withWarmCells` and related, cast arguments gives `ClightCallReturns` at the dispatcher runtime.
`OnceCallRefines.atWarm` specializes a `OnceCallRefines` claim to a related memory where the cells
are warm. `OnceCallRefines.publishPersistentStores` treats one cell whose slot and cell globals are
distinct, reserved and writable, and whose related object lies outside the reserved blocks and has
a header count word of 0: the stores of its pointer in the slot and of 1 and 0 in the cell exist,
the mark walk changes nothing, and `OnceRunsAt` holds afterwards.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The caller after publication, with all heap and table obligations already
discharged. Only the typed execution and the actual argument words are needed. -/
def OnceRunsAt (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (reserved : Block → Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ arguments entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved function
          argumentValues caller callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/-- Specialize a checked reader to the memory supplied by the initializer.
The same publication serves every argument list and every Clight continuation. -/
theorem OnceCallRefines.atWarm {program : CheckedProgram} {statics : OnceStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (claim : OnceCallRefines program statics function declaration code)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (warm : statics.Warm program.input reserved allocation memory) :
    OnceRunsAt program statics function declaration code reserved allocation state memory :=
  fun args entry result body typed bound exec targets caller locals temps k dst =>
    claim args state entry result body typed bound exec reserved allocation memory targets
      caller locals temps k dst relation valid warm

/-- Publish an already persistent object and execute any certified reader.
The initializer result is related before publication. Its reference count
is zero, so the original runtime walk reads it without modifying the heap. -/
theorem OnceCallRefines.publishPersistentStores {program : CheckedProgram}
    {fn : Clight.Function} {decl : Decl .impure} {code : Code .impure}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {value : Name → SourceValue}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {slot cell block : Block}
    (claim : OnceCallRefines program ⟨[(name, slotIdent, cellIdent)], value⟩ fn decl code)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (valid : ∀ b, reserved b → memory.validBlock b)
    (related : allocation.ValueRelation (value name) (.pointer block Offset.zero))
    (isObject : CertiLean.Runtime.Value.IsObject (value name))
    (outside : ¬reserved block)
    (uncounted : memory.load .int32 block 0 = some (.int 0))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (rs : reserved slot) (rc : reserved cell) (distinct : slot ≠ cell)
    (writeSlot : memory.validAccess .int64 slot 0 .writable = true)
    (writeCell : memory.validAccess .int32 cell 0 .writable = true)
    (writeLock : memory.validAccess .int32 cell 4 .writable = true) :
    ∃ stored published released,
      memory.store .int64 slot 0 (.pointer block Offset.zero) = some stored ∧
      MarkPersistentMemoryRun program.input [.pointer block Offset.zero] stored [] stored ∧
      stored.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some released ∧
      released.load .int64 slot 0 = some (.pointer block Offset.zero) ∧
      OnceRunsAt program ⟨[(name, slotIdent, cellIdent)], value⟩ fn decl code
        reserved allocation state released := by
  obtain ⟨stored, store⟩ := memory.store_exists_of_validAccess _ _ _
    (.pointer block Offset.zero) writeSlot
  have different : block ≠ slot := fun eq => outside (eq ▸ rs)
  have walk : MarkPersistentMemoryRun program.input [.pointer block Offset.zero] stored [] stored :=
    .tail (.persistent (by rw [← (Memory.State.store_agreesAt_of_ne different store).load,
      uncounted])) (.refl _ _)
  obtain ⟨published, publish⟩ := stored.store_exists_of_validAccess .int32 cell 0 (.int 1)
    (by rw [Memory.State.validAccess_store store]; exact writeCell)
  obtain ⟨released, release⟩ := published.store_exists_of_validAccess .int32 cell 4 (.int 0)
    (by rw [Memory.State.validAccess_store publish, Memory.State.validAccess_store store]
        exact writeLock)
  have read : released.load .int64 slot 0 = some (.pointer block Offset.zero) := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne distinct publish).load .int64 0,
      Memory.State.load_store_same store,
      OnceStatics.decode_encode_int64_of_object related.representation isObject]
  have warm := (OnceStatics.warm_of_cold (name := name) slotSymbol cellSymbol rs rc distinct
    related isObject store walk.markPersistentMemory publish release read).1
  refine ⟨stored, published, released, store, walk, publish, release, read, claim.atWarm
    (((relation.storeReserved rs store).storeReserved rc publish).storeReserved rc release) ?_ ?_⟩
  · intro b rb
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store release, Memory.State.nextBlock_store publish,
      Memory.State.nextBlock_store store]
    exact valid b rb
  · intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact warm _ List.mem_cons_self

end CertiLean.EndToEnd
