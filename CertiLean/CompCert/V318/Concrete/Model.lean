/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/Globalenvs.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Basic

/-!
# The concrete Clight model

`clightModel` assembles the LP64 scalar, memory, layout, local and global
definitions into a `ClightSemantics.Model`. This module also holds the executable
global environment of `Globalenvs.v` (consecutive blocks in source order) with its
fold properties, the initial memory `init_mem` with the static readiness of each
definition, and the external-call interface that the runtime layers instantiate.
-/

@[expose] public section

/-!
## Concrete CompCert 3.18 global environments

This module mirrors the executable part of `common/Globalenvs.v` for Clight
programs. Global definitions are assigned consecutive positive memory blocks
in source-list order. A later duplicate name replaces the symbol lookup while
the earlier block definition remains present, exactly as with CompCert's two
independent positive-tree maps.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Functional representation of CompCert's global symbol environment. -/
structure Environment where
  publicNames : List Clight.Ident
  symbolTable : Clight.Ident → Option Block
  definitionTable : Block → Option Clight.GlobDef
  nextBlock : Block

private def update
    {α β : Type}
    [DecidableEq α]
    (map : α → Option β)
    (key : α)
    (value : β) :
    α → Option β :=
  fun query =>
    if query = key then some value else map query

/-- Empty global environment, whose first assigned block is positive one. -/
def empty
    (publicNames : List Clight.Ident) :
    Environment where
  publicNames := publicNames
  symbolTable := fun _ => none
  definitionTable := fun _ => none
  nextBlock := .one

/-- Add one named global at the current next block. -/
@[no_expose] def Environment.add
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef) :
    Environment :=
  {
    environment with
    symbolTable :=
      update environment.symbolTable entry.1 environment.nextBlock
    definitionTable :=
      update environment.definitionTable environment.nextBlock entry.2
    nextBlock :=
      FrontendHelpers.positiveSucc environment.nextBlock
  }

/-- Fold all program definitions into their CompCert global environment. -/
def ofDefinitions
    (publicNames : List Clight.Ident)
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    Environment :=
  definitions.foldl Environment.add (empty publicNames)

/-- Construct the global environment associated with a checked program. -/
def ofProgram
    (program : Clight.ProgramInput) :
    Environment :=
  ofDefinitions program.publicNames program.definitions

/-- Look up the block assigned to one global identifier. -/
def Environment.findSymbol
    (environment : Environment)
    (identifier : Clight.Ident) :
    Option Block :=
  environment.symbolTable identifier

/-- Look up the global definition attached to one block. -/
def Environment.findDefinition
    (environment : Environment)
    (block : Block) :
    Option Clight.GlobDef :=
  environment.definitionTable block

/-- Resolve a function directly from its global block. -/
def Environment.findFunctionPointer
    (environment : Environment)
    (block : Block) :
    Option Clight.Fundef :=
  match environment.findDefinition block with
  | some (.function function) => some function
  | _ => none

/-- Resolve a function from a pointer whose modular offset is exactly zero. -/
def Environment.findFunction
    (environment : Environment)
    (value : Value) :
    Option Clight.Fundef :=
  match value with
  | .pointer block offset =>
      if offset = Offset.zero then
        environment.findFunctionPointer block
      else
        none
  | _ => none

/-- Resolve global-variable metadata from its assigned block. -/
def Environment.findVariableInfo
    (environment : Environment)
    (block : Block) :
    Option (Clight.GlobVar Clight.CType) :=
  match environment.findDefinition block with
  | some (.variable globalVariable) => some globalVariable
  | _ => none

/-- The empty environment assigns no block to any identifier. -/
@[simp]
theorem empty_findSymbol
    (publicNames : List Clight.Ident)
    (identifier : Clight.Ident) :
    (empty publicNames).findSymbol identifier = none := by
  rfl

/-- The empty environment attaches no definition to any block. -/
@[simp]
theorem empty_findDefinition
    (publicNames : List Clight.Ident)
    (block : Block) :
    (empty publicNames).findDefinition block = none := by
  rfl

/-- After `add entry`, the name `entry.1` resolves to the block that was `nextBlock` before the
addition, whether or not the name was already bound. -/
@[simp]
theorem add_findSymbol_self
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef) :
    (environment.add entry).findSymbol entry.1 =
      some environment.nextBlock := by
  simp [Environment.add, Environment.findSymbol, update]

/-- `add entry` leaves the symbol lookup of every identifier other than `entry.1` unchanged. -/
theorem add_findSymbol_of_ne
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef)
    (identifier : Clight.Ident)
    (different : identifier ≠ entry.1) :
    (environment.add entry).findSymbol identifier =
      environment.findSymbol identifier := by
  simp [Environment.add, Environment.findSymbol, update, different]

/-- After `add entry`, the block that was `nextBlock` before the addition holds `entry.2`. -/
@[simp]
theorem add_findDefinition_self
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef) :
    (environment.add entry).findDefinition environment.nextBlock =
      some entry.2 := by
  simp [Environment.add, Environment.findDefinition, update]

/-- `add entry` leaves the definition lookup of every block other than the old `nextBlock`
unchanged. -/
theorem add_findDefinition_of_ne
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef)
    (block : Block)
    (different : block ≠ environment.nextBlock) :
    (environment.add entry).findDefinition block =
      environment.findDefinition block := by
  simp [Environment.add, Environment.findDefinition, update, different]

/-- `add entry` advances `nextBlock` to its positive successor. -/
@[simp]
theorem add_nextBlock
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef) :
    (environment.add entry).nextBlock =
      FrontendHelpers.positiveSucc environment.nextBlock := by
  rfl

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Concrete global-environment fold properties

The concrete environment assigns consecutive blocks while folding program
definitions. This module tracks the allocation frontier and proves that a
uniquely named list member resolves through both the symbol and definition
maps after the complete fold.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Every populated definition block precedes the next global block. -/
def DefinitionsBelowFrontier
    (environment : Environment) : Prop :=
  ∀ block definition,
    environment.findDefinition block = some definition →
    block.toNat < environment.nextBlock.toNat

/-- The empty environment satisfies `DefinitionsBelowFrontier`, since it holds no definition. -/
theorem DefinitionsBelowFrontier.empty
    (publicNames : List Clight.Ident) :
    DefinitionsBelowFrontier (empty publicNames) := by
  intro block definition resolution
  simp at resolution

/-- `Environment.add` preserves `DefinitionsBelowFrontier`: the new definition sits at the old
`nextBlock`, which is below the advanced frontier, and the older definitions stay below it. -/
theorem DefinitionsBelowFrontier.add
    {environment : Environment}
    (invariant : DefinitionsBelowFrontier environment)
    (entry : Clight.Ident × Clight.GlobDef) :
    DefinitionsBelowFrontier (environment.add entry) := by
  intro block definition resolution
  by_cases current : block = environment.nextBlock
  · subst block
    rw [add_nextBlock, FrontendHelpers.positiveSucc_toNat]
    omega
  · rw [add_findDefinition_of_ne environment entry block current]
      at resolution
    have below := invariant block definition resolution
    rw [add_nextBlock, FrontendHelpers.positiveSucc_toNat]
    omega

/-- Folding entries with other names preserves one symbol lookup. -/
theorem foldl_findSymbol_of_name_not_mem
    (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident)
    (absent :
      identifier ∉ definitions.map Prod.fst) :
    (definitions.foldl Environment.add environment).findSymbol identifier =
      environment.findSymbol identifier := by
  induction definitions generalizing environment with
  | nil =>
      rfl
  | cons entry rest inductionHypothesis =>
      have absentParts :
          identifier ≠ entry.1 ∧
            identifier ∉ rest.map Prod.fst := by
        simpa using absent
      have different : identifier ≠ entry.1 := by
        exact absentParts.1
      have absentRest :
          identifier ∉ rest.map Prod.fst := by
        exact absentParts.2
      rw [List.foldl_cons]
      rw [inductionHypothesis (environment := environment.add entry)
        absentRest]
      exact
        add_findSymbol_of_ne environment entry identifier different

/--
A symbol produced by folding definitions from an environment where it was
absent must be named by one of those definitions.
-/
theorem foldl_findSymbol_some_implies_name_mem
    (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident)
    (block : Block)
    (initiallyAbsent :
      environment.findSymbol identifier = none)
    (resolution :
      (definitions.foldl Environment.add environment).findSymbol
          identifier =
        some block) :
    identifier ∈ definitions.map Prod.fst := by
  by_cases member : identifier ∈ definitions.map Prod.fst
  · exact member
  · have preserved :=
      foldl_findSymbol_of_name_not_mem
        environment definitions identifier member
    rw [preserved, initiallyAbsent] at resolution
    contradiction

/--
Every symbol resolved by an environment constructed from a complete
definition list is named by that list.
-/
theorem ofDefinitions_findSymbol_some_implies_name_mem
    (publicNames : List Clight.Ident)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident)
    (block : Block)
    (resolution :
      (ofDefinitions publicNames definitions).findSymbol identifier =
        some block) :
    identifier ∈ definitions.map Prod.fst :=
  foldl_findSymbol_some_implies_name_mem
    (empty publicNames) definitions identifier block
    (empty_findSymbol publicNames identifier) resolution

/-- Folding definitions gives a symbol to every name of those definitions. -/
theorem foldl_findSymbol_of_name_mem
    (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident)
    (member : identifier ∈ definitions.map Prod.fst) :
    ∃ block,
      (definitions.foldl Environment.add environment).findSymbol identifier = some block := by
  induction definitions generalizing environment with
  | nil =>
      simp at member
  | cons entry rest inductionHypothesis =>
      rw [List.foldl_cons]
      by_cases restMember : identifier ∈ rest.map Prod.fst
      · exact inductionHypothesis (environment.add entry) restMember
      · have identifier_eq : identifier = entry.1 := by
          simp only [List.map_cons, List.mem_cons] at member
          exact member.resolve_right restMember
        subst identifier_eq
        exact ⟨environment.nextBlock, by
          rw [foldl_findSymbol_of_name_not_mem (environment.add entry) rest entry.1 restMember,
            add_findSymbol_self]⟩

/-- An environment constructed from a definition list gives a symbol to every name of the list. -/
theorem ofDefinitions_findSymbol_of_name_mem
    (publicNames : List Clight.Ident)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident)
    (member : identifier ∈ definitions.map Prod.fst) :
    ∃ block, (ofDefinitions publicNames definitions).findSymbol identifier = some block :=
  foldl_findSymbol_of_name_mem (empty publicNames) definitions identifier member

/--
Folding later allocations preserves a definition strictly below the current
frontier.
-/
theorem foldl_findDefinition_of_below
    (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (block : Block)
    (below :
      block.toNat < environment.nextBlock.toNat) :
    (definitions.foldl Environment.add environment).findDefinition block =
      environment.findDefinition block := by
  induction definitions generalizing environment with
  | nil =>
      rfl
  | cons entry rest inductionHypothesis =>
      have different : block ≠ environment.nextBlock := by
        intro equality
        subst block
        omega
      have belowAfter :
          block.toNat < (environment.add entry).nextBlock.toNat := by
        rw [add_nextBlock, FrontendHelpers.positiveSucc_toNat]
        omega
      rw [List.foldl_cons]
      rw [inductionHypothesis
        (environment := environment.add entry) belowAfter]
      exact
        add_findDefinition_of_ne environment entry block different

/--
One uniquely named definition-list member resolves through the final symbol
and definition maps.
-/
theorem foldl_member_resolution
    (environment : Environment)
    (invariant : DefinitionsBelowFrontier environment)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (namesNodup :
      (definitions.map Prod.fst).Nodup)
    (identifier : Clight.Ident)
    (definition : Clight.GlobDef)
    (member :
      (identifier, definition) ∈ definitions)
    (initiallyAbsent :
      environment.findSymbol identifier = none) :
    ∃ block,
      (definitions.foldl Environment.add environment).findSymbol
          identifier =
        some block ∧
      (definitions.foldl Environment.add environment).findDefinition
          block =
        some definition := by
  induction definitions generalizing environment with
  | nil =>
      simp at member
  | cons entry rest inductionHypothesis =>
      have nodupParts :
          entry.1 ∉ rest.map Prod.fst ∧
            (rest.map Prod.fst).Nodup := by
        simpa using namesNodup
      have entryAbsent :
          entry.1 ∉ rest.map Prod.fst := by
        exact nodupParts.1
      have restNodup :
          (rest.map Prod.fst).Nodup := by
        exact nodupParts.2
      simp only [List.mem_cons] at member
      rcases member with head | tail
      · cases head
        refine ⟨environment.nextBlock, ?_, ?_⟩
        · rw [List.foldl_cons]
          rw [foldl_findSymbol_of_name_not_mem
            (environment.add (identifier, definition))
            rest identifier entryAbsent]
          exact
            add_findSymbol_self environment (identifier, definition)
        · rw [List.foldl_cons]
          have below :
              environment.nextBlock.toNat <
                (environment.add
                  (identifier, definition)).nextBlock.toNat := by
            rw [add_nextBlock, FrontendHelpers.positiveSucc_toNat]
            omega
          rw [foldl_findDefinition_of_below
            (environment.add (identifier, definition))
            rest environment.nextBlock below]
          exact
            add_findDefinition_self environment (identifier, definition)
      · have different : identifier ≠ entry.1 := by
          intro equality
          subst identifier
          exact entryAbsent (List.mem_map.mpr ⟨_, tail, rfl⟩)
        rw [List.foldl_cons]
        apply inductionHypothesis
        · exact invariant.add entry
        · exact restNodup
        · exact tail
        · rw [add_findSymbol_of_ne environment entry _ different]
          exact initiallyAbsent

/-- Resolve one uniquely named member of a complete program definition list. -/
theorem ofDefinitions_member_resolution
    (publicNames : List Clight.Ident)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (namesNodup :
      (definitions.map Prod.fst).Nodup)
    (identifier : Clight.Ident)
    (definition : Clight.GlobDef)
    (member :
      (identifier, definition) ∈ definitions) :
    ∃ block,
      (ofDefinitions publicNames definitions).findSymbol identifier =
        some block ∧
      (ofDefinitions publicNames definitions).findDefinition block =
        some definition := by
  exact
    foldl_member_resolution
      (empty publicNames)
      (DefinitionsBelowFrontier.empty publicNames)
      definitions namesNodup identifier definition member
      (empty_findSymbol publicNames identifier)

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Concrete CompCert 3.18 global initialization

This module mirrors `store_zeros`, `store_init_data`, `alloc_global`, and
`init_mem` from pinned CompCert 3.18 `common/Globalenvs.v` on the LP64 target.
It allocates one memory block per global definition, writes each initializer
with the corresponding typed memory chunk, and finally lowers permissions
according to the variable's volatile and readonly flags.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/-- LP64 byte size of one CompCert global initializer. -/
def initDataSize : Clight.InitData → Int
  | .int8 _ => 1
  | .int16 _ => 2
  | .int32 _ => 4
  | .int64 _ => 8
  | .float32 _ => 4
  | .float64 _ => 8
  | .addressOf _ _ => 8
  | .space bytes => max bytes 0

/-- Total byte size of a global initializer list. -/
def initDataListSize : List Clight.InitData → Int
  | [] => 0
  | initializer :: rest =>
      initDataSize initializer + initDataListSize rest

/-- Natural-number recursion underlying CompCert's guarded zero-fill loop. -/
def storeZeroBytes :
    State → Block → Int → Nat → Option State
  | memory, _, _, 0 => some memory
  | memory, block, offset, count + 1 =>
      match memory.store .int8Unsigned block offset (.int 0) with
      | none => none
      | some stored =>
          storeZeroBytes stored block (offset + 1) count

/--
Required byte alignment of one LP64 global initializer: CompCert 3.18
`Genv.init_data_alignment` (common/Globalenvs.v:1456-1466) with the x86-64
values `Archi.align_int64 = Archi.align_float64 = 8` (x86_64/Archi.v:27-28).
-/
def initDataAlignment : Clight.InitData → Int
  | .int8 _ => 1
  | .int16 _ => 2
  | .int32 _ => 4
  | .int64 _ => 8
  | .float32 _ => 4
  | .float64 _ => 8
  | .addressOf _ _ => 8
  | .space _ => 1

/-- CompCert's recursive alignment condition for an initializer list. -/
def InitDataListAligned : Int → List Clight.InitData → Prop
  | _, [] => True
  | offset, initializer :: rest =>
      offset % initDataAlignment initializer = 0 ∧
        InitDataListAligned
          (offset + initDataSize initializer) rest

/-- Every address initializer names a symbol in the completed environment. -/
def InitDataAddressesResolved
    (environment : Environment)
    (initializers : List Clight.InitData) :
    Prop :=
  ∀ identifier pointerOffset,
    .addressOf identifier pointerOffset ∈ initializers →
      ∃ block, environment.findSymbol identifier = some block

/--
Initialize `count` bytes to zero. Nonpositive counts leave memory unchanged,
matching the guarded recursive CompCert definition.
-/
def storeZeros
    (memory : State)
    (block : Block)
    (offset count : Int) :
    Option State :=
  storeZeroBytes memory block offset count.toNat

/-- Store one typed global initializer. -/
def storeInitData
    (environment : Environment)
    (memory : State)
    (block : Block)
    (offset : Int) :
    Clight.InitData → Option State
  | .int8 bits =>
      memory.store .int8Unsigned block offset (.int bits)
  | .int16 bits =>
      memory.store .int16Unsigned block offset (.int bits)
  | .int32 bits =>
      memory.store .int32 block offset (.int bits)
  | .int64 bits =>
      memory.store .int64 block offset (.long bits)
  | .float32 bits =>
      memory.store .float32 block offset (.single bits)
  | .float64 bits =>
      memory.store .float64 block offset (.float bits)
  | .space _ =>
      some memory
  | .addressOf identifier pointerOffset =>
      match environment.findSymbol identifier with
      | none => none
      | some target =>
          memory.store .int64 block offset
            (.pointer target (Offset.ofInt pointerOffset))

/-- Store a complete initializer list at consecutive byte offsets. -/
def storeInitDataList
    (environment : Environment)
    (block : Block) :
    State → Int → List Clight.InitData → Option State
  | memory, _, [] => some memory
  | memory, offset, initializer :: rest =>
      match storeInitData environment memory block offset initializer with
      | none => none
      | some stored =>
          storeInitDataList environment block stored
            (offset + initDataSize initializer) rest

/-- Final permission assigned to one initialized global variable. -/
def globalPermission
    (globalVariable : Clight.GlobVar Clight.CType) :
    Permission :=
  if globalVariable.volatile then
    .nonempty
  else if globalVariable.readonly then
    .readable
  else
    .writable

/-- Allocate and initialize one global definition. -/
def allocateGlobal
    (environment : Environment)
    (memory : State)
    (entry : Clight.Ident × Clight.GlobDef) :
    Option State :=
  match entry.2 with
  | .function _ =>
      let (allocated, block) := memory.allocate 0 1
      allocated.dropPermission block 0 1 .nonempty
  | .variable globalVariable =>
      let size := initDataListSize globalVariable.initializers
      let (allocated, block) := memory.allocate 0 size
      match storeZeros allocated block 0 size with
      | none => none
      | some zeroed =>
          match storeInitDataList environment block zeroed 0
              globalVariable.initializers with
          | none => none
          | some initialized =>
              initialized.dropPermission block 0 size
                (globalPermission globalVariable)

/-- Allocate all globals from left to right. -/
def allocateGlobals
    (environment : Environment) :
    State → List (Clight.Ident × Clight.GlobDef) → Option State
  | memory, [] => some memory
  | memory, entry :: rest =>
      match allocateGlobal environment memory entry with
      | none => none
      | some allocated =>
          allocateGlobals environment allocated rest

/-- CompCert initial memory for a Clight program. -/
def initialMemory
    (program : Clight.ProgramInput) :
    Option State :=
  let environment := ofProgram program
  allocateGlobals environment Memory.empty program.definitions

/-- The byte size `initDataSize` of every initializer is nonnegative (`Init_space` sizes are
clamped at 0). -/
@[simp]
theorem initDataSize_nonnegative
    (initializer : Clight.InitData) :
    0 ≤ initDataSize initializer := by
  cases initializer <;> simp [initDataSize]
  exact Int.le_max_right _ _

/-- The total byte size `initDataListSize` of every initializer list is nonnegative. -/
@[simp]
theorem initDataListSize_nonnegative
    (initializers : List Clight.InitData) :
    0 ≤ initDataListSize initializers := by
  induction initializers with
  | nil =>
      simp [initDataListSize]
  | cons initializer rest inductionHypothesis =>
      simp only [initDataListSize]
      have initializerNonnegative :
          0 ≤ initDataSize initializer :=
        initDataSize_nonnegative initializer
      omega

/-- A list of items of alignment one (bytes and `Init_space`) is aligned at every offset. -/
theorem initDataListAligned_of_alignment_eq_one {offset : Int}
    {initializers : List Clight.InitData}
    (unit : ∀ initializer ∈ initializers, initDataAlignment initializer = 1) :
    InitDataListAligned offset initializers := by
  induction initializers generalizing offset with
  | nil =>
      trivial
  | cons initializer rest inductionHypothesis =>
      refine ⟨?_, inductionHypothesis fun item member => unit item (List.mem_cons_of_mem _ member)⟩
      rw [unit initializer List.mem_cons_self, Int.emod_one]

/--
A list of items of alignment and size 8 (`Init_int64`, `Init_float64` and `Init_addrof`) is
aligned at every multiple of 8.
-/
theorem initDataListAligned_of_alignment_eq_eight {offset : Int}
    {initializers : List Clight.InitData}
    (aligned : offset % 8 = 0)
    (words : ∀ initializer ∈ initializers,
      initDataAlignment initializer = 8 ∧ initDataSize initializer = 8) :
    InitDataListAligned offset initializers := by
  induction initializers generalizing offset with
  | nil =>
      trivial
  | cons initializer rest inductionHypothesis =>
      obtain ⟨alignment_eq, size_eq⟩ := words initializer List.mem_cons_self
      refine ⟨by rw [alignment_eq]; exact aligned, ?_⟩
      rw [size_eq]
      exact inductionHypothesis (by omega)
        fun item member => words item (List.mem_cons_of_mem _ member)

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Static readiness for concrete global initialization

This module packages the per-definition premises of CompCert's initial-memory
construction so readiness proofs can be composed across generated program
sections and transported across certified definition permutations.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318

/-- Static initializer conditions for one completed global definition. -/
def DefinitionInitializersReady
    (environment : Environment)
    (entry : Clight.Ident × Clight.GlobDef) :
    Prop :=
  match entry.2 with
  | .function _ =>
      True
  | .variable globalVariable =>
      InitDataListAligned 0 globalVariable.initializers ∧
        InitDataAddressesResolved
          environment globalVariable.initializers

/-- Static initializer conditions for every definition in an ordered section. -/
def DefinitionsInitializersReady
    (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    Prop :=
  ∀ entry,
    entry ∈ definitions →
      DefinitionInitializersReady environment entry

/--
Static conditions needed by CompCert to construct the initial memory of a
complete program: every definition of its list is initializer-ready in the
completed global environment (functions trivially; each variable's
initializers are aligned from offset 0 and every address they take resolves
to a block).
-/
abbrev InitialMemoryReady
    (program : Clight.ProgramInput) :
    Prop :=
  DefinitionsInitializersReady
    (ofProgram program) program.definitions

/-- Every list containing only function definitions is initializer-ready. -/
theorem definitionsInitializersReady_of_functions
    (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (functions :
      ∀ entry,
        entry ∈ definitions →
          ∃ function, entry.2 = .function function) :
    DefinitionsInitializersReady environment definitions := by
  intro entry member
  obtain ⟨function, function_eq⟩ := functions entry member
  simp [DefinitionInitializersReady, function_eq]

/-- Readiness composes over ordered definition-list concatenation. -/
theorem definitionsInitializersReady_append
    (environment : Environment)
    {left right : List (Clight.Ident × Clight.GlobDef)}
    (leftReady :
      DefinitionsInitializersReady environment left)
    (rightReady :
      DefinitionsInitializersReady environment right) :
    DefinitionsInitializersReady environment (left ++ right) := by
  intro entry member
  rcases List.mem_append.mp member with leftMember | rightMember
  · exact leftReady entry leftMember
  · exact rightReady entry rightMember

/-- Readiness composes when one ready definition is prepended. -/
theorem definitionsInitializersReady_cons
    (environment : Environment)
    {head : Clight.Ident × Clight.GlobDef}
    {tail : List (Clight.Ident × Clight.GlobDef)}
    (headReady :
      DefinitionInitializersReady environment head)
    (tailReady :
      DefinitionsInitializersReady environment tail) :
    DefinitionsInitializersReady environment (head :: tail) := by
  intro entry member
  rcases List.mem_cons.mp member with entry_eq | tailMember
  · subst entry
    exact headReady
  · exact tailReady entry tailMember

/--
Prepending a function to a ready program preserves initial-memory readiness.
Address-valued initializers are re-resolved in the completed target
environment, so this applies even though prepending changes global blocks.
-/
theorem initialMemoryReady_of_function_cons
    {source target : Clight.ProgramInput}
    {identifier : Clight.Ident}
    {function : Clight.Fundef}
    (targetDefinitions :
      target.definitions =
        (identifier, .function function) :: source.definitions)
    (targetNamesNodup :
      (target.definitions.map Prod.fst).Nodup)
    (ready : InitialMemoryReady source) :
    InitialMemoryReady target := by
  unfold InitialMemoryReady
  rw [targetDefinitions]
  apply definitionsInitializersReady_cons
  · trivial
  · intro entry member
    rcases entry with ⟨entryIdentifier, definition⟩
    cases definition with
    | function function =>
        trivial
    | «variable» globalVariable =>
        obtain ⟨alignment, addresses⟩ :=
          ready
            (entryIdentifier, .variable globalVariable) member
        constructor
        · exact alignment
        · intro addressIdentifier pointerOffset addressMember
          obtain ⟨sourceBlock, sourceResolution⟩ :=
            addresses addressIdentifier pointerOffset addressMember
          have sourceNameMember :
              addressIdentifier ∈
                source.definitions.map Prod.fst :=
            ofDefinitions_findSymbol_some_implies_name_mem
              source.publicNames source.definitions addressIdentifier
                sourceBlock
              (by
                simpa [ofProgram] using sourceResolution)
          rcases List.mem_map.mp sourceNameMember with
            ⟨⟨memberIdentifier, memberDefinition⟩, definitionMember,
              identifierEq⟩
          simp only at identifierEq
          subst memberIdentifier
          have targetMember :
              (addressIdentifier, memberDefinition) ∈
                target.definitions := by
            rw [targetDefinitions]
            exact List.mem_cons_of_mem _ definitionMember
          obtain ⟨targetBlock, targetResolution, _⟩ :=
            ofDefinitions_member_resolution
              target.publicNames target.definitions targetNamesNodup
                addressIdentifier memberDefinition targetMember
          exact
            ⟨targetBlock, by
              simpa [ofProgram] using targetResolution⟩

/-- Readiness is invariant under a certified permutation of definitions. -/
theorem DefinitionsInitializersReady.perm
    {environment : Environment}
    {source target : List (Clight.Ident × Clight.GlobDef)}
    (ready :
      DefinitionsInitializersReady environment source)
    (permutation : target.Perm source) :
    DefinitionsInitializersReady environment target := by
  intro entry member
  exact ready entry (permutation.mem_iff.mp member)

end CertiLean.CompCert.V318.Concrete.Global

/-!
## External-call boundary for the concrete Clight model

CompCert's Clight semantics delegates builtins, volatile accesses, allocation,
and named runtime calls to `external_call`. This structure isolates that
relation while the ordinary C semantics remains fully concrete. The
Lean-runtime implementation instantiates this interface operation by
operation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Trace type and external-call relation used by one concrete execution. -/
structure Interface where
  Trace : Type
  emptyTrace : Trace
  externalCall :
    Clight.ExternalFunction → List Value → Memory.State →
      Trace → Value → Memory.State → Prop

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Concrete CompCert 3.18 Clight model

This module assembles the executable LP64 scalar, memory, layout, local,
global, and function-lookup definitions into the model consumed by the
repository's Clight small-step semantics.

The checked composite environment is retained together with its construction
equation. External calls remain an explicit interface because each Lean
runtime primitive receives its own operational definition and refinement
proof.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- A program whose composite definitions passed the concrete layout check. -/
structure CheckedProgram where
  input : Clight.ProgramInput
  composites : CompositeEnvironment
  compositeCheck :
    buildCompositeEnvironment input.compositeTypes = .ok composites

/-- Check and retain the composite environment of one Clight program. -/
def checkProgram
    (input : Clight.ProgramInput) :
    Except LayoutError CheckedProgram :=
  match hcheck :
      buildCompositeEnvironment input.compositeTypes with
  | .error error =>
      .error error
  | .ok composites =>
      .ok
        {
          input := input
          composites := composites
          compositeCheck := hcheck
        }

/-- A checked program retains its input. -/
theorem checkProgram_input {input : Clight.ProgramInput}
    {program : CheckedProgram}
    (checked : checkProgram input = .ok program) :
    program.input = input := by
  unfold checkProgram at checked
  split at checked
  · cases checked
  · cases checked
    rfl

/--
The function classifier of `clightModel`: `classifyFunction`, the mirror of CompCert's
`classify_fun`, with the case `fun_case_f arguments result convention` as
`some (arguments, result, convention)` and `fun_default` as `none`. It accepts the function
types and the pointers to function types, as `classify_fun` does
(`Laws.clightModel_classifyFunction`).
-/
def classifyFunctionType (type : Clight.CType) :
    Option
      (List Clight.CType × Clight.CType ×
        Clight.CallingConvention) :=
  match classifyFunction type with
  | .function arguments result callingConvention =>
      some (arguments, result, callingConvention)
  | .default =>
      none

/--
Concrete counterpart of CompCert `Clight.blocks_of_env`: one range `(block, 0, size)` for each
local variable, with the size of its type. The ranges are listed in the order of
`locals.elements`, by increasing identifier, which is not the order of CompCert's
`PTree.elements`; this library does not prove that the two orders free the same memory.
-/
def blocksOfLocals
    (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block) :
    List (Block × Int × Int) :=
  locals.elements.map fun entry =>
    (entry.2.1, 0, sizeOf composites entry.2.2)

/--
The concrete pre-`SimplLocals` Clight model for one checked program.

All ordinary C operations are fixed here. The supplied runtime interface is
the remaining external-call layer.
-/
def clightModel
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.Model :=
  let globals := Global.ofProgram program.input
  let scalarContext := Memory.scalarContext program.composites
  {
    Value := Value
    Memory := Memory.State
    Block := Block
    Offset := Offset
    Bitfield := Bitfield
    Trace := runtime.Trace
    emptyTrace := runtime.emptyTrace
    undefined := .undefined
    intValue := Value.int
    floatValue := Value.float
    singleValue := Value.single
    longValue := Value.long
    pointerValue := Value.pointer
    sizeValue := integer64Value
    alignValue := integer64Value
    validBlock := Memory.State.validBlock
    zeroOffset := Offset.zero
    offsetOfInt := Offset.ofInt
    addOffset := Offset.add
    fullBitfield := .full
    sizeOf := sizeOf program.composites
    alignOf := alignOf program.composites
    unary := Scalar.unary scalarContext
    binary := Scalar.binary scalarContext
    cast := Scalar.cast scalarContext
    boolValue := Scalar.boolValue scalarContext
    switchArgument := Scalar.switchArgument
    dereference := Memory.dereference
    assign := Memory.assign program.composites
    structFieldOffset :=
      FieldLayout.structFieldOffset program.composites
    unionFieldOffset :=
      FieldLayout.unionFieldOffset program.composites
    findSymbol := globals.findSymbol
    findVariableInfo := globals.findVariableInfo
    findFunction := globals.findFunction
    findFunctionPointer := globals.findFunctionPointer
    classifyFunction := classifyFunctionType
    externalCall := runtime.externalCall
    freeLocals := fun ranges memory freedMemory =>
      memory.freeList ranges = some freedMemory
    blocksOfLocals := blocksOfLocals program.composites
    initialMemory := Global.initialMemory
  }

/-- Exact automatic-variable allocator associated with `clightModel`. -/
def allocator
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.LocalAllocator (clightModel program runtime) :=
  fun memory size allocatedMemory block =>
    memory.allocate 0 size = (allocatedMemory, block)

end CertiLean.CompCert.V318.Concrete

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Global.allocateGlobal
  CertiLean.CompCert.V318.Concrete.Global.allocateGlobals
  CertiLean.CompCert.V318.Concrete.Global.allocateGlobals.eq_def
  CertiLean.CompCert.V318.Concrete.Global.storeInitData CertiLean.CompCert.V318.Concrete.Global.storeInitDataList
  CertiLean.CompCert.V318.Concrete.Global.storeInitDataList.eq_def
  CertiLean.CompCert.V318.Concrete.Global.storeZeroBytes
  CertiLean.CompCert.V318.Concrete.Global.storeZeroBytes.eq_def CertiLean.CompCert.V318.Concrete.blocksOfLocals
