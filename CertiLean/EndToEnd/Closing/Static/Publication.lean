/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.ForwardedInitializer
public import CertiLean.EndToEnd.Closing.Once.ObjectCold
public import CertiLean.EndToEnd.Closing.Published

/-!
# A warm reader after its own static initializer and publication

The initializer runs as a Clight call from program entry. Its actual result pointer is stored
in the slot, the marking walk observes a zero count, and two stores publish the cell and release
the lock. The final memory serves all typed executions of the warm reader. This describes the
three stores explicitly and makes no claim about acquiring the lock or running a cold dispatcher.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The cell of an object read in the warm table. -/
def Input.ObjectColdRead.entry {input : Input} (read : input.ObjectColdRead) :=
  (read.name, read.declaration.type, read.slot, read.cell)

/-- An initializer call followed by the publication stores and the checked warm reader. -/
def StaticPublication (input : Input) (read : input.ObjectColdRead)
    (name : Name) (id : Clight.Ident) : Prop :=
  (∃ rest, input.code = .let read.declaration rest) ∧
  ∃ memory, Global.initialMemory input.program.input = some memory ∧
    ∃ reserved allocation address,
      StaticReadWorld input.program name id read.entry memory reserved allocation address ∧
      let model := clightModel input.program (dispatcher input.program)
      let target := Value.pointer (allocation.embedding (address name)) Offset.zero
      ∀ (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
        (temps : ClightSemantics.TempEnvironment model)
        (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
        ∃ slot cell later next traces stored published released,
          (Global.ofProgram input.program.input).findSymbol read.slot = some slot ∧
          (Global.ofProgram input.program.input).findSymbol read.cell = some cell ∧
          memory.load .int32 cell 0 = some (.int 0) ∧ OnceCellUnlocked memory cell ∧
          ClightSemantics.Steps model (Clight1FunctionEntry input.program (dispatcher input.program))
            (.calling (.internal read.initFunction) [] (.call (some dst) caller locals temps k) memory)
            traces (.executing caller .skip k locals (temps.set dst target) later) ∧
          later.store .int64 slot 0 target = some stored ∧
          MarkPersistentMemoryRun input.program.input [target] stored [] stored ∧
          stored.store .int32 cell 0 (.int 1) = some published ∧
          published.store .int32 cell 4 (.int 0) = some released ∧
          released.load .int64 slot 0 = some target ∧
          OnceRunsAt input.program
            ⟨[(read.name, read.slot, read.cell)], fun _ => .heap (address name)⟩
            input.function input.declaration input.code reserved next (tokenState allocation) released

/-- The initialized globals supply all caller premises of the initializer. Its return supplies
the value of the warm cell, discharging the warm caller requirements. -/
theorem StaticReadWorld.publish {input : Input} {read : input.ObjectColdRead}
    {name : Name} {id : Clight.Ident} {memory : Memory.State} {reserved : Block → Prop}
    {allocation : BlockAllocation} {address : Name → SourceAddress}
    (world : StaticReadWorld input.program name id read.entry memory reserved allocation address)
    (initialized : Global.initialMemory input.program.input = some memory)
    (shape : ∃ rest, input.code = .let read.declaration rest)
    (typed : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (run : ForwardedInitializer input.program read.initFunction memory reserved allocation
      (address name))
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ [read.entry], GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩
        input.function input.declaration input.code) :
    StaticPublication input read name id := by
  let value : Name → SourceValue := fun _ => .heap (address name)
  let statics := OnceStatics.mk [(read.name, read.slot, read.cell)] value
  have cold := (input.onceInitialWorld initialized).2 (statics := statics)
    allocation (fun _ _ => Nat.le_refl _) cells
  obtain ⟨slot, cell, slotSymbol, -, cellSymbol, -, unlocked, info⟩ :=
    cold (read.name, read.slot, read.cell) (List.mem_singleton_self _)
  rcases info with ⟨-, different, zero, slotWrite, cellWrite⟩ | ⟨_, _, impossible, -⟩
  case inr => contradiction
  have rs := world.reserve slot ⟨_, List.mem_singleton_self _, Or.inl slotSymbol⟩
  have rc := world.reserve cell ⟨_, List.mem_singleton_self _, Or.inr cellSymbol⟩
  have reader := claim value (by
    intro entry member
    obtain rfl := List.mem_singleton.mp member
    exact .heap _ _ typed)
  refine ⟨shape, memory, initialized, reserved, allocation, address, world, ?_⟩
  intro model target caller locals temps k dst
  obtain ⟨later, next, traces, steps, frame, relation, related, uncounted⟩ :=
    run caller locals temps k dst
  obtain ⟨-, -, -, below, -⟩ := world.placed (name, id) (List.mem_singleton_self _)
  have outside := world.relation.avoidsReserved (address name) below
  obtain ⟨stored, published, released, result⟩ := reader.publishPersistentStores
    relation (fun b h => frame.validBlock (world.valid b h)) related trivial outside uncounted
    slotSymbol cellSymbol rs rc different
    (by rw [← (frame.agrees _ rs).validAccess]; exact slotWrite)
    (by rw [← (frame.agrees _ rc).validAccess]; exact cellWrite)
    (by rw [← (frame.agrees _ rc).validAccess]; exact unlocked.2)
  exact ⟨slot, cell, later, next, traces, stored, published, released, slotSymbol, cellSymbol,
    zero, unlocked, steps, result⟩

/-- Combine the two certified bodies and the reader. All remaining checks concern the
particular emitted table, initializer and helper. -/
theorem Input.ObjectColdRead.staticPublication (input : Input) (read : input.ObjectColdRead)
    (rest : Code .impure) (shape : input.code = .let read.declaration rest)
    (name : Name) (symbol : String) (fuel : Nat) (init helper : Input)
    (typed : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (ground : input.groundReadCheck [(name, symbol)] = true)
    (apart : input.cellsApartCheck [(name, symbol)] [read.entry] = true)
    (checked : (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel symbol).isSome = true)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (forward : forwardErased? init.code = some helper.declaration.name)
    (body : helper.declaration.value = .code helper.code)
    (arity : helper.declaration.params.toList.length = 1)
    (load : readReturn? helper.code = some name)
    (objects : Input.tableObjectsCheck [init, helper]
      [(name, LP64ClightContext.sourceIdentifier symbol)] = true)
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ ([] : List (Name × Expr × Clight.Ident × Clight.Ident)),
        GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCountedRefinesAt
        (TablesWarm [init, helper] input.program.input
          [(name, LP64ClightContext.sourceIdentifier symbol)] [] value)
        input.program (dispatcher input.program) dispatcherIds
        (GlobalInfo.ofDecls [init.declaration, helper.declaration])
        (tablesStored [(name, LP64ClightContext.sourceIdentifier symbol)] [] value)
        [init.declaration, helper.declaration] init.function init.declaration init.code)
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ [read.entry], GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩
        input.function input.declaration input.code) :
    StaticPublication input read name (LP64ClightContext.sourceIdentifier symbol) := by
  obtain ⟨memory, initialized, reserved, allocation, address, world⟩ :=
    input.staticReadWorld name symbol read.entry fuel ground apart checked
  obtain ⟨parameter, params⟩ := List.length_eq_one_iff.mp arity
  have run := world.run init helper same empty noArgs forward body parameter params load
    objects refines
  rw [function] at run
  exact world.publish initialized ⟨rest, shape⟩ typed cells run claim

end CertiLean.EndToEnd.Closing
