/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.FloatText.Module
public import CertiLean.Tactic.Certify.CheckedTable.Linked
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Startup

/-!
# Formatting from reached caller memories

Check both possible prototypes at the recorded program, even if it
only declares one. The ordinary header calls use their own selected
contracts. The caller may supply warm values or use the tables
proved by the initializers.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatText

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.Inline
open CertiLean.EndToEnd CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

/-- A concrete formatter pair exists independently of the caller. -/
theorem answers_nonempty : Nonempty Answers := ⟨fun _ => nan, fun _ => nan⟩

/-- The layout check covers both formats. -/
theorem all (f : Floats.Format) : f ∈ Floats.Format.all := by
  cases f <;> simp [Floats.Format.all]

/-- The added table cannot shadow a built-in operation. -/
theorem disjoint (f : Floats.Format) : name f ∉ CertiLean.Runtime.Primitives.tableNames :=
  (outside f).2

/-- Check the C prototypes, without requiring unused declarations. -/
def Matches (program : CheckedProgram) (a : Answers) : Prop :=
  Floats.Format.all.map (CheckedTable.definition program symbol) =
    Floats.Format.all.map (bindings a (CheckedTable.enabled program symbol)).fundef

/-- The equalities calculated from the file supply all the selected prototypes. -/
theorem linked_of_check {program : CheckedProgram} {a : Answers} (checked : Matches program a) :
    Linked program a (CheckedTable.enabled program symbol) :=
  CheckedTable.linked_of_check (entry := entry a) (used := CheckedTable.enabled program symbol)
    (symbol := symbol) (program := program) all checked

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {a : Answers} {used : Floats.Format → Bool} {value : Name → SourceValue}
  {gives : Source.Model.ForeignAnswers} {base : MpzGhost → Runtime.Interface}
  {inline : input.inlineClosure = true} {codes : Name → Value}

/-- The counted run of a checked member on every reached memory with
its stored values in place. The input code comes from the recorded
body. Header targets and the two formatters use separate contracts. -/
theorem warmRuns
    (layout : file.Layout (table a) value)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (table a) (bindings a used) value
        (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (linked : Linked input.program a used)
    (layers : ∀ ghost, RouteLayers input.program (base ghost) ghost true)
    (contracts : ∀ ghost, ContractLayer.IncludesOf (entries a used) (base ghost) ghost)
    (tables : ExternsUnit gives file.need base input file.members file.excluded)
    (map : RouteFunctions file.need true input.program base
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (closed : file.need.closures = false)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function) :
    RouteWarmModuleCallRefinesAt codes file.globals file.need base (source file a value gives)
      (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
      file.declarations member.function member.declaration member.code := by
  intro root heap
  have checked := bodies (layers (MpzGhost.withMalloc root heap).headed)
  exact runFile layout checked linked (contracts _) tables map closed
    (List.mem_map_of_mem (f := Closing.Input.declaration) found) (checked.code found) lookup

/-- A formatter caller checked at every typed assignment of its own slots,
with no restriction on the two formatter functions apart from the entries. -/
def Verified (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ gives a (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives)
      (ordinary ++ entries a (CheckedTable.enabled input.program symbol)) →
    ∀ (value : Name → SourceValue), file.TypedCells value → ∀ codes,
      RouteWarmModuleCallRefinesAt codes file.globals file.need base (source file a value gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations member.function member.declaration member.code

variable {ordinary : List Contract.Entry}

/-- Specialize a checked formatter file to a reached memory and the
actual values of all cached constants. -/
theorem Verified.reached (v : Verified file member ordinary)
    (runtime : RouteRuntime input.program base (.tables gives)
      (ordinary ++ entries a (CheckedTable.enabled input.program symbol)))
    (typed : file.TypedCells value)
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (premise : ReachedPremise file.need (file.warm value) held) :
    CountedStaticReachedRunsAt codes input.program
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((source file a value gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList) held
      member.function member.declaration member.code := by
  exact (v gives a base runtime value typed codes).reachedRuns premise

/-- Every valid extension of the actual initialized heap admits a call.
The external answers are fixed independently at each precision. -/
def afterGraphs (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : AfterCells :=
  fun value reserved world state memory => ∀ gives a (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives)
      (ordinary ++ entries a (CheckedTable.enabled input.program symbol)) →
    ∀ codes,
      AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        (fun vs => (source file a vs gives).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code value reserved world state memory

/-- Compose the initialization proof with the reader using the same
members, slots and named statics. No warm values are supplied by the caller. -/
theorem Verified.afterTied (v : Verified file member ordinary)
    (more : RouteConfig)
    (le : RouteConfig.Extends more file.need) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program Program.GeneratedMainInlineHeader.identifiers.projection
        noCode file.module.cells)
      (afterGraphs file member ordinary) := by
  intro value reserved world state memory warm start gives a base runtime codes
  exact CheckedTable.File.graphsAfterTied (file := file) (member := member)
    (codes := codes) (base := base) (prims := fun vs => source file a vs gives)
    (ids := Program.GeneratedMainInlineHeader.identifiers.projection) le
    (fun vs typed => v gives a base runtime vs typed codes) warm start

end CertiLean.CompCert.V318.Concrete.Runtime.FloatText
