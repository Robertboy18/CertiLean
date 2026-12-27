/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Built.Numbers
public import CertiLean.Tactic.Certify.Built.Writes

/-! # Caller graphs for modules that modify byte buffers

Keep the full tie left by initialization. Its permissions for existing
buffers and the permissions installed for newly allocated buffers suffice
for every graph of caller objects, with the same warm tables.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {more need : RouteConfig} {program : CheckedProgram} {codes : Name → Value}
  {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {base : MpzGhost → Runtime.Interface} {context : Direct.Context}
  {ids : ProjectionHeaderClight.Identifiers} {fn : Clight.Function}
  {decl : Decl .impure} {body : Code .impure}
  {globals : GlobalInfo} {P : List (Decl .impure)}

/-- The same tie supplies the ordinary layout and both permissions for
byte writes. Realizing the graph preserves their relation to the heap. -/
theorem RouteWarmModuleCallRefinesAt.afterTied {prims : CertiLean.Runtime.Primitives}
    {value : Name → SourceValue} {reserved world state memory}
    (le : more.Extends need.toRouteNeeds)
    (writes : need.byteWrites = true → more.byteWrites = true)
    (runs : RouteWarmModuleCallRefinesAt codes globals need base prims
      (Closing.TablesWarm members program.input pointers cells value) program ids P fn decl body)
    (warm : Closing.TablesWarm members program.input pointers cells value reserved world memory)
    (start : AfterCells.tied more program ids codes cells value reserved world state memory) :
    GraphCalls need.toRouteNeeds (RouteStrings program) codes reserved world.digits state program
      (fun entry heap =>
        base (MpzGhost.withMalloc entry heap).headed)
      (prims.closeCallsAt globals P) fn decl body := by
  obtain ⟨_, valid, entry, tie⟩ := start
  have held : HeapHeld need.toRouteNeeds codes (RouteStrings program) reserved world state memory :=
    TieHeld.heapHeld (projectionIds := ids) (entry := entry)
      ⟨tie.relation, tie.counts, tie.tied.restrictTo le nofun⟩ valid
  exact runs.onGraphsWith held (fun _ _ _ h => h)
    (fun h => ⟨tie.tied.byteSpace (writes h), tie.tied.byteOwner (writes h)⟩)
    (fun _ _ => Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm)

/-- Extend the initialized heap at the program's own closed values. The
reader does not need any extra facts about the caller's storage. -/
theorem AfterCells.tied.graphs {prims : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    (le : more.Extends need.toRouteNeeds)
    (writes : need.byteWrites = true → more.byteWrites = true)
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      RouteWarmModuleCallRefinesAt codes globals need base (prims value)
        (Closing.TablesWarm members program.input pointers cells value) program ids P fn decl body) :
    AfterCells.WithTables program members pointers cells
      (AfterCells.tied more program ids codes cells)
      (AfterCells.graphs need.toRouteNeeds codes program
        (fun entry heap =>
          base (MpzGhost.withMalloc entry heap).headed)
        (fun value => (prims value).closeCallsAt globals P) fn decl body) :=
  fun value _ _ _ _ warm start => (runs value start.1).afterTied le writes warm start

/-- When the module calls incoming closures their execution condition
remains at every depth, now with the reader's full storage configuration. -/
theorem AfterCells.tied.closureGraphs {built : List Name}
    {externs : Source.Model.Externs} {smallTags : Bool}
    (le : more.Extends need.toRouteNeeds)
    (writes : need.byteWrites = true → more.byteWrites = true)
    (pointed : CodePointers program context codes)
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      RouteClosuresModuleCallRefines need base program context ids members pointers cells
        value globals built P fn decl body externs smallTags) :
    AfterCells.WithTables program members pointers cells
      (AfterCells.tied more program ids codes cells)
      (AfterCells.closureGraphsAt need base program ids members pointers cells codes globals built P
        fn decl body externs smallTags) := by
  intro value reserved world state memory warm start calls depth foreign
  exact ((runs value start.1).forGraphs codes pointed calls depth foreign).afterTied
    le writes warm start

/-- A numeric initializer keeps its checked source execution while
the reader uses the actual permissions of its final program heap. -/
theorem NumberInit.mapWarm {order : InitializerOrder} {after : AfterCells}
    {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)}
    (starts : ∀ post : AfterCells, post.FromTie more program ids cells →
      NumberInit.Runs base program ids items plan names all units order
        inits members pointers cells post)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied more program ids codes cells) after) :
    NumberInit.Runs base program ids items plan names all units order
      inits members pointers cells after := by
  have run := starts _ (AfterCells.tied_fromTie (codes := codes))
  exact ⟨StartupWith.mapWarm step run.1, run.2⟩

/-- Keep the decimal conversion and the later initializer order while
giving the final reader its actual storage permissions. -/
theorem DecimalStarts.mapWarm {order : InitializerOrder} {before after : AfterCells}
    {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)}
    (step : AfterCells.WithTables program members pointers cells before after)
    (runs : DecimalStarts base program ids items plan names all units order
      inits members pointers cells before) :
    DecimalStarts base program ids items plan names all units order
      inits members pointers cells after :=
  StartupWith.mapWarm (source := InitializersRun) (calls := DecimalCalls) step runs

end CertiLean.EndToEnd
