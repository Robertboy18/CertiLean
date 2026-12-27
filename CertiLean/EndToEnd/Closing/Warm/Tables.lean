/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.Cold
public import CertiLean.EndToEnd.Closing.Static.Once
public import CertiLean.EndToEnd.Closing.Warm.Module

/-!
# Modules whose members read one table of statics and once cells

The members of a module read statics and once cells. One table of statics `pointers` and one
table of once cells `cells` serve every member, with one map `value` of their values; the premise
on the caller world is `TablesWarm`: the statics are placed at the signatures of the direct context
of every member (`StaticValues.PlacedAt`) and the once cells are warm (`OnceStatics.Warm`).

* `Closing.TablesWarm`, `Closing.tablesStored`: that premise, and the stored values of the two
  tables (`StaticValues.storedWithCells`).
* `Closing.tablesWarm_transport`, `Closing.tablesWarm_mono`: it passes to later worlds and to larger
  sets of reserved blocks.
* `Closing.tablesWarm_rebase`: with no heap address among the values of the entries it passes to
  every allocation world and to every memory that keeps the reserved blocks.
* `Closing.tablesApart`, `Closing.of_tablesApart`: the check that no declaration of the module has
  the name of an entry.
* `Closing.Input.LineCalleeReady.tablesCallee`: a member on the line route whose body is certified
  at the two tables (`CalleeBodyReadyWith`) and whose context calls no name of the tables as a
  standard extern (`Closing.Input.staticTableCheck`, `Closing.Input.onceCellsCheck`) is a
  `WarmModuleCallee` at `TablesWarm` over the primitives that return the stored values.
* `Closing.tablesModuleCallRefines_linked_at`: the module theorem
  `warmModuleCallRefines_linked_at` at `TablesWarm`, with the premise that the function map maps no
  name of the tables by a Boolean check.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The premise of the caller world at the table of statics `pointers` and the table of once cells
`cells` of the members `members`, with the values `value`, in the program input `input`: the
statics are placed at the signatures of the direct context of every member
(`StaticValues.PlacedAt`) and the once cells are warm (`OnceStatics.Warm`). -/
def TablesWarm (members : List Input) (input : Clight.ProgramInput)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  (∀ member ∈ members,
      (StaticValues.mk pointers value).PlacedAt member.directContext input reserved allocation
        memory) ∧
    (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm input reserved
      allocation memory

/-- The stored values of the table of statics `pointers` and the table of once cells `cells` with
the values `value` (`StaticValues.storedWithCells`). -/
def tablesStored (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    Name → Option SourceValue :=
  (StaticValues.mk pointers value).storedWithCells
    (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value)

/-- `TablesWarm` passes to later worlds (`StaticValues.PlacedAt.transport`,
`OnceStatics.Warm.transport`). -/
theorem tablesWarm_transport (members : List Input) (input : Clight.ProgramInput)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    WarmTransport (TablesWarm members input pointers cells value) :=
  fun _ _ _ _ _ holds extends_ preserves =>
    ⟨fun member mem => (holds.1 member mem).transport extends_ preserves,
      holds.2.transport extends_ preserves⟩

/-- `TablesWarm` at some reserved blocks holds at every larger set
(`StaticValues.PlacedAt.warmMono`, `OnceStatics.Warm.warmMono`). -/
theorem tablesWarm_mono (members : List Input) (input : Clight.ProgramInput)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    WarmMono (TablesWarm members input pointers cells value) :=
  fun _ _ _ _ larger holds =>
    ⟨fun member mem =>
        StaticValues.PlacedAt.warmMono member.directContext input _ larger (holds.1 member mem),
      OnceStatics.Warm.warmMono input _ larger holds.2⟩

/-- `TablesWarm` passes to every allocation and to every memory that preserves the `reserved`
blocks of `memory` when no entry of either table has a heap address as its value: a tagged or
scalar value has the same C value in every allocation world. So the caller's warm tables hold in
the world of the arguments that a heap image places after the caller's memory. -/
theorem tablesWarm_rebase (members : List Input) (input : Clight.ProgramInput)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (unboxedStatics : ∀ entry ∈ pointers, ∀ address, value entry.1 ≠ .heap address)
    (unboxedCells : ∀ entry ∈ cells, ∀ address, value entry.1 ≠ .heap address)
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    (holds : TablesWarm members input pointers cells value reserved allocation memory)
    (preserves : memory.PreservesReservedBlocks reserved laterMemory) :
    TablesWarm members input pointers cells value reserved laterAllocation laterMemory := by
  have rebase : ∀ {source : SourceValue} {target : Concrete.Value},
      (∀ address, source ≠ .heap address) →
        EmbeddedValueRelation allocation.embedding source target →
          EmbeddedValueRelation laterAllocation.embedding source target := by
    intro source target unboxed relation
    rcases relation with ⟨representation, _⟩
    cases representation with
    | heap address => exact absurd rfl (unboxed address)
    | _ => exact ⟨by constructor <;> assumption, trivial⟩
  refine ⟨fun member mem entry entryMember => ?_, fun entry entryMember => ?_⟩
  · obtain ⟨block, word, symbol, reservedBlock, typed, load, related⟩ :=
      holds.1 member mem entry entryMember
    refine ⟨block, word, symbol, reservedBlock, typed, ?_,
      rebase (unboxedStatics entry entryMember) related⟩
    rw [← (preserves.agrees block reservedBlock).load _ 0, load]
  · obtain ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, state, load,
      relation⟩ := holds.2 entry entryMember
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp entryMember
    exact ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved,
      by rw [← (preserves.agrees cell cellReserved).load .int32 0, state],
      by rw [← (preserves.agrees slot slotReserved).load _ 0, load],
      rebase (unboxedCells original originalMember) relation⟩

/-- The name of an entry of either table has its value as its stored value. -/
theorem tablesStored_of_static {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {entry : Name × Clight.Ident} (member : entry ∈ pointers) :
    tablesStored pointers cells value entry.1 = some (value entry.1) :=
  StaticValues.storedWithCells_of_static (identifier := entry.2) member

/-- The name of an entry of the table of once cells has its value as its stored value. -/
theorem tablesStored_of_cell {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {entry : Name × Expr × Clight.Ident × Clight.Ident} (member : entry ∈ cells) :
    tablesStored pointers cells value entry.1 = some (value entry.1) :=
  StaticValues.storedWithCells_of_cell (slot := entry.2.2.1) (cell := entry.2.2.2)
    (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)

/-- A name with a stored value is the name of an entry of the table of statics or of the table of
once cells. -/
theorem exists_mem_of_tablesStored {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {name : Name} (found : (tablesStored pointers cells value name).isSome = true) :
    (∃ entry ∈ pointers, entry.1 = name) ∨ ∃ entry ∈ cells, entry.1 = name := by
  rcases StaticValues.exists_mem_of_storedWithCells found with ⟨_, member⟩ | ⟨_, _, member⟩
  · exact .inl ⟨_, member, rfl⟩
  · obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
    exact .inr ⟨entry, entryMember, congrArg Prod.fst same⟩

/-- The check that no name of `names` is the name of an entry of the table of statics `pointers`
or of the table of once cells `cells`. -/
def tablesApart (names : List Name) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Bool :=
  (pointers.all fun entry => !names.contains entry.1) &&
    cells.all fun entry => !names.contains entry.1

/-- `tablesApart` at the names of the declarations `P` is sound: no declaration of `P` has the name
of an entry. -/
theorem of_tablesApart {P : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : tablesApart (P.map (·.name)) pointers cells = true) :
    ∀ d ∈ P, (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1 := by
  rw [tablesApart, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at checked
  intro d member
  have named : d.name ∈ P.map (·.name) := List.mem_map_of_mem member
  refine ⟨fun entry entryMember same => ?_, fun entry entryMember same => ?_⟩
  · have apart := checked.1 entry entryMember
    simp [← same, named] at apart
  · have apart := checked.2 entry entryMember
    simp [← same, named] at apart

/-- The check that the function map `functions` maps no name of an entry of the table of statics
`pointers` or of the table of once cells `cells`. -/
def tablesUnmapped (functions : Name → Option Clight.Function)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Bool :=
  (pointers.all fun entry => (functions entry.1).isNone) &&
    cells.all fun entry => (functions entry.1).isNone

/-- `tablesUnmapped` is sound: the function map maps no name with a stored value of the tables. -/
theorem of_tablesUnmapped {functions : Name → Option Clight.Function}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (checked : tablesUnmapped functions pointers cells = true) {name : Name}
    {stored : SourceValue} (found : tablesStored pointers cells value name = some stored) :
    functions name = none := by
  rw [tablesUnmapped, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at checked
  rcases exists_mem_of_tablesStored (by rw [found]; rfl) with
    ⟨entry, member, rfl⟩ | ⟨entry, member, rfl⟩
  · exact Option.isNone_iff_eq_none.mp (checked.1 entry member)
  · exact Option.isNone_iff_eq_none.mp (checked.2 entry member)

/-- `functions` without the names of the entries of the table of statics `pointers` and of the
table of once cells `cells`, whose values the claims read from the memory. -/
def withoutTables (functions : Name → Option Clight.Function)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else if cells.any (·.1 == name) then none
    else functions name

/-- `withoutTables` has only entries of the map. -/
theorem eq_some_of_withoutTables {functions : Name → Option Clight.Function}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {name : Name}
    {function : Clight.Function}
    (found : withoutTables functions pointers cells name = some function) :
    functions name = some function := by
  unfold withoutTables at found
  split at found
  · cases found
  · split at found
    · cases found
    · exact found

/-- `withoutTables` maps no name of the tables. -/
theorem withoutTables_unmapped (functions : Name → Option Clight.Function)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    tablesUnmapped (withoutTables functions pointers cells) pointers cells = true := by
  rw [tablesUnmapped, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun entry found => ?_, fun entry found => ?_⟩
  · have listed : (pointers.any fun other => other.1 == entry.1) = true :=
      List.any_eq_true.mpr ⟨entry, found, beq_self_eq_true entry.1⟩
    simp only [withoutTables, listed, ↓reduceIte, Option.isNone_none]
  · have listed : (cells.any fun other => other.1 == entry.1) = true :=
      List.any_eq_true.mpr ⟨entry, found, beq_self_eq_true entry.1⟩
    simp only [withoutTables, listed, ↓reduceIte, ite_self, Option.isNone_none]

namespace Input

variable {input : Input}

/--
**A member on the line route that reads the two tables is a warm module callee.**

For an input on the line route (`LineCalleeReady`) among the members `members`, whose body is
certified over its generated callee `ready.callee input.program runtime` at the table of statics
`pointers` and the table of once cells `cells` (`bodyReady`), whose context calls no name of the
tables as a standard extern and whose own name is none of them (`staticChecked`, `cellsChecked`),
over a function map that maps no name of the tables (`unmapped`), in a module `P` that has no declaration of the name of an entry (`undeclared`), and for values
`value` of the IR types of the once cells (`valueTyped`): its declaration is a `WarmModuleCallee`
at `TablesWarm members` over the primitives that return the stored values of the tables
(`WarmModuleCallee.ofTables`).
-/
noncomputable def LineCalleeReady.tablesCallee {members : List Input}
    (ready : input.LineCalleeReady) (mem : input ∈ members)
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (unmapped : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program runtime projectionIds P
        primitives functions (ready.callee input.program runtime) false pointers cells false false
        input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    WarmModuleCallee (TablesWarm members input.program.input pointers cells value) input.program
      runtime projectionIds P (primitives.withWarmCells (tablesStored pointers cells value))
      functions input.declaration :=
  have staticExterns := (of_staticTableCheck staticChecked).2
  have cellExterns := (of_onceCellsCheck cellsChecked).2
  WarmModuleCallee.ofTables (ready.callee input.program runtime) rfl rfl lookup
    (fun name info cName found required => by
      rcases exists_mem_of_tablesStored found with ⟨entry, member, rfl⟩ | ⟨entry, member, rfl⟩
      · exact staticExterns entry member info cName required
      · exact cellExterns entry member info cName required)
    (fun _ found => by
      obtain ⟨stored, found⟩ := Option.isSome_iff_exists.mp found
      exact of_tablesUnmapped unmapped found)
    bodyReady value valueTyped (fun _ member => tablesStored_of_static member)
    (fun _ member => tablesStored_of_cell member) undeclared
    (fun _ _ _ holds => holds.1 input mem) (fun _ _ _ holds => holds.2)
    (tablesWarm_transport members _ pointers cells value)
    (tablesWarm_mono members _ pointers cells value)

end Input

/--
**The members of a module that read one table of statics and once cells, linked with header-table
functions, refine under its closed calls from the caller worlds where the tables are placed and
warm (compiler IR → C refinement under `TablesWarm`).**

`warmModuleCallRefines_linked_at` at the premise `TablesWarm members input.program.input pointers
cells value` (which passes to later worlds, `tablesWarm_transport`) and the stored values
`tablesStored pointers cells value`, when every member's declaration is a `WarmModuleCallee` at it
(`callees`, for instance `Input.LineCalleeReady.tablesCallee`), no member is named by a modeled
extern (`notExtern`) and the function map maps no name of the tables (`unmapped`, a Boolean check,
`of_tablesUnmapped`).
-/
theorem tablesModuleCallRefines_linked_at {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} (value : Name → SourceValue)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (WarmModuleCallee (TablesWarm members input.program.input pointers cells value)
            input.program runtime projectionIds (members.map Input.declaration)
            ((Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (unmapped : tablesUnmapped (moduleLinkedFunctions members links) pointers cells = true)
    {member : Input} (mem : member ∈ members)
    (valueEq : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    WarmModuleCallRefinesAt (TablesWarm members input.program.input pointers cells value)
      input.program runtime projectionIds (tablesStored pointers cells value)
      (members.map Input.declaration) member.function member.declaration member.code :=
  warmModuleCallRefines_linked_at (input := input) links linked runtime projectionIds
    (tablesWarm_transport members _ pointers cells value) callees notExtern
    (fun _ _ found => of_tablesUnmapped unmapped found) mem valueEq lookup

end CertiLean.EndToEnd.Closing
