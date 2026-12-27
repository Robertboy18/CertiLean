/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Initial
public import CertiLean.EndToEnd.Closing.Warm.CellInitial
public import CertiLean.Program.Ground.Represents

/-!
# Ground statics and disjoint once cells

As in `GroundInitialRefines`, the source treats the loaded address as an opaque persistent
object. The target content, including nested fields, is read back independently from the
emitted globals. The source execution will only return the pointer.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- All represented ground pointers are already persistent. -/
theorem countZeroOfGround {memory : Memory.State} {env : Global.Environment}
    {block : Block} {value : ToClight.GroundValue}
    (rep : Global.GroundRepresents memory env (.pointer block Offset.zero) value) :
    memory.load .int32 block 0 = some (.int 0) := by
  cases rep with
  | string _ _ _ ground bytes => exact ToClight.StringObject.countAt_of_bytesReadback ground bytes
  | constructor _ _ _ _ _ _ rc _ _ _ => exact rc
  | closure _ _ _ _ _ _ _ rc _ _ _ _ _ _ => exact rc
  | array _ _ _ _ rc _ _ _ _ => exact rc
  | byteArray _ _ _ _ rc _ _ _ _ => exact rc

/-- The opaque address used by ground read-and-return simulations. -/
def tokenState (allocation : BlockAllocation) :=
  GroundStatics.initialSource allocation.sourceNext fun _ => ""

/-- The cell blocks are reserved, but the object block is not. -/
structure StaticPool (program : CheckedProgram) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (memory : Memory.State)
    (reserved : Block → Prop) (allocation : BlockAllocation) (address : Name → SourceAddress) :
    Prop where
  placed : (GroundStatics.mk pointers address).Placed program.input reserved
    allocation memory
  valid : ∀ block, reserved block → memory.validBlock block
  relation : AllocationStateRelation dispatcherIds reserved allocation (tokenState allocation) memory
  counts : CountsReady 0 allocation (tokenState allocation) memory
  represented : ∀ e ∈ pointers, ∃ value, Global.GroundRepresents memory (Global.ofProgram program.input)
    (.pointer (allocation.embedding (address e.1)) Offset.zero) value
  reserve : ∀ block, OnceStatics.CellBlock program.input (cells.map fun e => (e.1, e.2.2)) block → reserved block

/-- Construct the world from the disjoint symbols and the checked pointer read. -/
theorem Input.staticPool (input : Input) (names : List (Name × String))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (fuel : Nat)
    (read : input.groundReadCheck names = true)
    (apart : input.cellsApartCheck names cells = true)
    (checked : ∀ e ∈ names, (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel e.2).isSome = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ reserved allocation address,
        StaticPool input.program (names.map fun e => (e.1, LP64ClightContext.sourceIdentifier e.2))
          cells memory reserved allocation address := by
  obtain ⟨distinct, reads⟩ := Input.of_groundReadCheck read
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨address, allocation, placed, valid, avoids, frontier, onto⟩ :=
    GroundStatics.placed_avoids_initialMemory input.programCertificate initialized distinct reads

  let pointers := names.map fun e => (e.1, LP64ClightContext.sourceIdentifier e.2)
  let reserved := groundCellReserved input.program.input pointers address cells
  have targets := Input.findSymbol_pointerTarget (input := input) initialized placed reads
  have outside : allocation.embedding.Avoids reserved := by
    intro a below inReserved
    rcases inReserved with p | ⟨entry, member, found⟩
    · exact avoids a below p
    obtain ⟨cell, belongs, rfl⟩ := List.mem_map.mp member

    obtain ⟨ptr, mem, origin⟩ := onto a below
    obtain ⟨e, belongsToNames, rfl⟩ := List.mem_map.mp mem
    obtain ⟨target, pointer, targetSymbol⟩ := targets e belongsToNames
    have different := (Input.of_cellsApartCheck apart cell belongs e belongsToNames).2
    rw [← origin] at found
    have inject := (Global.ofProgram_symbolsDistinct input.program.input).injective
    rcases found with found | found
    · exact (different _ (Or.inl rfl)).2 target pointer (inject _ _ _ found targetSymbol)
    · exact (different _ (Or.inr rfl)).2 target pointer (inject _ _ _ found targetSymbol)

  have represented : ∀ e ∈ pointers, ∃ value,
      Global.GroundRepresents memory (Global.ofProgram input.program.input)
        (.pointer (allocation.embedding (address e.1)) Offset.zero) value := by
    intro ptr mem
    obtain ⟨e, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨value, eq⟩ := Option.isSome_iff_exists.mp (checked e member)
    obtain ⟨block, word, sym, load, rep⟩ :=
      input.programCertificate.pointerGroundValue?_represents initialized
        (fun _ member => member) eq
    obtain ⟨b, sym', -, -, load'⟩ := placed _ mem
    obtain rfl := Option.some.inj (sym.symm.trans sym')
    obtain rfl := Option.some.inj (load.symm.trans load')
    exact ⟨value, rep⟩
  refine ⟨memory, initialized, reserved, allocation, address,
    placed.mono (fun _ => Or.inl), ?_, AllocationStateRelation.ofInitialSource outside frontier _,
    ?_, represented, fun _ => Or.inr⟩
  · intro b h
    rcases h with p | ⟨_, _, found | found⟩
    · exact valid b p
    all_goals
      exact Global.initialMemory_findSymbol_validBlock input.programCertificate.definitionNamesNodup
        initialized found
  · intro a object lookup
    have below : a < allocation.sourceNext :=
      Nat.lt_of_not_le fun above => by
        simp [tokenState, GroundStatics.initialSource, GroundStatics.initialSourceOf,
          Nat.not_lt.mpr above] at lookup
    unfold tokenState at lookup
    rw [GroundStatics.initialSource_heap below] at lookup
    obtain rfl := Option.some.inj lookup

    obtain ⟨ptr, member, rfl⟩ := onto a below
    obtain ⟨value, rep⟩ := represented ptr member
    exact ⟨⟨0, countZeroOfGround rep, rfl⟩, trivial, fun counted => (counted rfl).elim⟩

/-- Keep the singleton interface for operations with a single static root. -/
abbrev StaticTableWorld (program : CheckedProgram) (name : Name) (identifier : Clight.Ident) :=
  StaticPool program [(name, identifier)]

/-- Construct the world from the disjoint symbols and the checked pointer read. -/
theorem Input.staticTableWorld (input : Input) (name : Name) (symbol : String)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (fuel : Nat)
    (read : input.groundReadCheck [(name, symbol)] = true)
    (apart : input.cellsApartCheck [(name, symbol)] cells = true)
    (checked : (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel symbol).isSome = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ reserved allocation address,
        StaticTableWorld input.program name (LP64ClightContext.sourceIdentifier symbol)
          cells memory reserved allocation address := by
  exact input.staticPool [(name, symbol)] cells fuel read apart (by
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact checked)

/-- The one-cell specialization used by a forwarding initializer. -/
abbrev StaticReadWorld (program : CheckedProgram) (name : Name) (identifier : Clight.Ident)
    (cell : Name × Expr × Clight.Ident × Clight.Ident) :=
  StaticTableWorld program name identifier [cell]

/-- Construct the world from the disjoint symbols and the checked pointer read. -/
theorem Input.staticReadWorld (input : Input) (name : Name) (symbol : String)
    (cell : Name × Expr × Clight.Ident × Clight.Ident) (fuel : Nat)
    (read : input.groundReadCheck [(name, symbol)] = true)
    (apart : input.cellsApartCheck [(name, symbol)] [cell] = true)
    (checked : (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel symbol).isSome = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ reserved allocation address,
        StaticReadWorld input.program name (LP64ClightContext.sourceIdentifier symbol)
          cell memory reserved allocation address :=
  input.staticTableWorld name symbol [cell] fuel read apart checked

end CertiLean.EndToEnd.Closing
