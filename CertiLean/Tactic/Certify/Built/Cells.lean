/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Built.Graph
public import CertiLean.Tactic.Certify.Held.Reader
public import CertiLean.Tactic.Certify.Route.DecimalBuilder

/-! # Caller graphs rooted at the result of initialization -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {members : List Closing.Input}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}

/-- Pointwise implication between initializer postconditions at the same final world. -/
def AfterCells.Implies (before after : AfterCells) : Prop :=
  ∀ ⦃value reserved world state memory⦄, before value reserved world state memory →
    after value reserved world state memory

/-- A pointwise implication can ignore the warm tables. -/
theorem AfterCells.Implies.withTables {before after : AfterCells}
    (step : before.Implies after) :
    AfterCells.WithTables program members pointers cells before after :=
  fun _ _ _ _ _ _ held => step held

/-- The source graph may refer to results of initialization. The reader's primitives
use the values actually returned by those initializers. -/
def AfterCells.graphs (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (prims : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure) : AfterCells :=
  fun value reserved world state _ =>
    GraphCalls need (RouteStrings program) codes reserved world.digits state program runtime (prims value)
      fn decl body

/-- Project the initialized heap to the reader's layout and carry its warm
tables through every allocation and count change in the caller graph. -/
theorem BuiltMemory.onGraphs {more need : RouteNeeds} {codes : Name → Value}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {prims : CertiLean.Runtime.Primitives}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    {value : Name → SourceValue} {reserved world state memory}
    (start : BuiltMemory more codes program
      (Closing.TablesWarm members program.input pointers cells value) reserved world state memory)
    (le : more.Extends need)
    (runs : BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value)
      program runtime prims fn decl body) :
    GraphCalls need (RouteStrings program) codes reserved world.digits state program runtime prims fn decl
      body := by
  have built := start.restrictTo le
  exact runs.onGraphs built.1 id
    (fun _ _ => Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ built.2)

/-- The final initialized heap at its actual code pointers. -/
def AfterCells.atCodes (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : AfterCells :=
  fun value reserved world state memory =>
    (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) ∧
    BuiltMemory need codes program (Closing.TablesWarm members program.input pointers cells value)
      reserved world state memory

/-- A reader that does not apply closures can take any graph built at these pointers. -/
theorem AfterCells.atCodes.graphs {more need : RouteNeeds} {codes : Name → Value}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {prims : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    (le : more.Extends need)
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value)
        program runtime (prims value) fn decl body) :
    (AfterCells.atCodes more codes program members pointers cells).Implies
      (AfterCells.graphs need codes program runtime prims fn decl body) := by
  intro value reserved world state memory start
  exact start.2.onGraphs le (runs value start.1)

/-- Build the graph in the very allocation left by initialization. Every reserved
pointer and once cell survives both allocation and reference count updates. -/
theorem AfterCells.builtMemory.graphs {more need : RouteNeeds} {codes : Name → Value}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {prims : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    (le : more.Extends need)
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value)
        program runtime (prims value) fn decl body) :
    (AfterCells.builtMemory more program members pointers cells).Implies
      (AfterCells.graphs need codes program runtime prims fn decl body) := by
  intro value reserved world state memory start
  exact AfterCells.atCodes.graphs le runs ⟨start.1, start.2 codes⟩

open CertiLean.CompCert.V318.Concrete.Runtime.Contract CertiLean.CompCert.V318.Concrete.Laws

/-- Reader calls may apply incoming closures. Each call relation must still
meet the module's foreign-call condition at the initialized table values. -/
def AfterCells.closureGraphsAt (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (codes : Name → Value)
    (globals : GlobalInfo) (built : List Name) (P : List (Decl .impure))
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure)
    (externs : Source.Model.Externs) (smallTags : Bool) : AfterCells :=
  fun value reserved world state _ =>
    let prims := (Source.Model.routePrims externs smallTags).withWarmCells
      (Closing.tablesStored pointers cells value)
    ∀ (calls : Nat → SourceCalls) (depth : Nat),
      (∀ below ≤ depth, RouteForeignClosuresAt need base program ids codes built
        (Closing.TablesWarm members program.input pointers cells value) (calls below) below) →
      GraphCalls need.toRouteNeeds (RouteStrings program) codes reserved world.digits state program
        (fun entry heap =>
          let ghost := (MpzGhost.withMalloc entry heap).headed
          nestedRouteBase program base (depth + 1) ghost)
        ((prims.withApplyClosure (MatchedApplyClosure
          (gradedCalls prims globals P built calls depth))).closeCallsAt globals P) fn decl body

/-- Readers without byte writes need only the ordinary heap layout. -/
def AfterCells.closureGraphs (need : RouteNeeds) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (codes : Name → Value)
    (globals : GlobalInfo) (built : List Name) (P : List (Decl .impure))
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure)
    (externs : Source.Model.Externs) (smallTags : Bool) : AfterCells :=
  AfterCells.closureGraphsAt need base program ids members pointers cells codes globals built P
    fn decl body externs smallTags

section Builder

variable {more need : RouteNeeds} {program : CheckedProgram} {codes : Name → Value}
  {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {base : MpzGhost → Runtime.Interface} {context : Direct.Context}
  {ids : ProjectionHeaderClight.Identifiers} {fn : Clight.Function}
  {decl : Decl .impure} {body : Code .impure}

/-- A reader without byte writes can forget the extra permissions
and use its ordinary held-heap proof at the same code map. -/
theorem AfterCells.atCodes.fromTied {after : AfterCells}
    (step : (AfterCells.atCodes more codes program members pointers cells).Implies after) :
    AfterCells.WithTables program members pointers cells
      (AfterCells.tied more program ids codes cells) after := by
  rintro value reserved world state memory warm ⟨typed, valid, entry, held⟩
  exact step ⟨typed, TieHeld.heapHeld held valid, warm⟩

/-- At the end of a closure-building run, the exact final tie and every
published cell are available to the next reader. -/
theorem BuilderEndOver.mapWarm {leaf : CellBuilder.Leaf CellReplay.Cached} {full : RouteConfig} {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {arities : CellUnit → GlobalInfo} {reserved : Block → Prop}
    {available : List (Name × Clight.Ident)}
    {filledCells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {called : Runtime.Interface → (Name → SourceValue) → Memory.State → Memory.State → Prop}
    {scalars : Bool} {before after : AfterCells}
    (within : members ⊆ all ∧ pointers ⊆ available ∧ cells ⊆ filledCells)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids codes cells) after)
    (run : BuilderEndOver leaf base program items ids plan names all units codes arities reserved available
      filledCells called cells scalars full before) :
    BuilderEndOver leaf base program items ids plan names all units codes arities reserved available
      filledCells called cells scalars full after := by
  intro digits
  obtain ⟨memory, start, value, last, world, filled, fuel, table, kept, initial, same, replay, calls,
    ready, warm, scalar, typed, held, valid, _⟩ := run digits
  subst table
  exact ⟨memory, start, value, last, world, filled, fuel, rfl, kept, initial, same, replay, calls,
    ready, warm,
    scalar, typed, held, valid, step (warm.subset within.1 within.2.1 within.2.2)
      ⟨typed, valid, start, by rw [kept]; exact held⟩⟩

/-- At the end of a closure-building run, the exact final tie and every
published cell are available to the next reader. -/
theorem BuilderEnd.mapWarm {full : RouteConfig} {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {arities : CellUnit → GlobalInfo} {reserved : Block → Prop}
    {available : List (Name × Clight.Ident)}
    {filledCells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {called : Runtime.Interface → (Name → SourceValue) → Memory.State → Memory.State → Prop}
    {scalars : Bool} {before after : AfterCells}
    (within : members ⊆ all ∧ pointers ⊆ available ∧ cells ⊆ filledCells)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids codes cells) after)
    (run : BuilderEnd base program items ids plan names all units codes arities reserved available
      filledCells called cells scalars full before) :
    BuilderEnd base program items ids plan names all units codes arities reserved available
      filledCells called cells scalars full after :=
  BuilderEndOver.mapWarm within step run

/-- Reuse the checked initialization run, keeping its final state and all the
code pointers. No second evaluation or assumption on termination is needed. -/
theorem BuilderEnd.onGraph {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {arities : CellUnit → GlobalInfo} {reserved : Block → Prop}
    {available : List (Name × Clight.Ident)}
    {filledCells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {called : Runtime.Interface → (Name → SourceValue) → Memory.State → Memory.State → Prop}
    {scalars : Bool} {before after : AfterCells}
    (within : members ⊆ all ∧ pointers ⊆ available ∧ cells ⊆ filledCells)
    (step : (AfterCells.atCodes more codes program members pointers cells).Implies after)
    (run : BuilderEnd base program items ids plan names all units codes arities reserved available
      filledCells called cells scalars more before) :
    BuilderEnd base program items ids plan names all units codes arities reserved available
      filledCells called cells scalars more after :=
  BuilderEnd.mapWarm within (AfterCells.atCodes.fromTied step) run

/-- Project a closure-building run at the exact code map installed by the program. -/
theorem BuilderRuns.mapWarm {full : RouteConfig} {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)} {arities : CellUnit → GlobalInfo} {scalars : Bool}
    {before : ReaderAtCodes} {after : AfterCells}
    (runs : BuilderRuns base program items ids plan names all units inits context arities
      members pointers cells scalars full before) (other : Name → Value)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids (codePointerMap program context other) cells) after) :
    BuilderRun base program items ids plan names all units inits (codePointerMap program context other)
      arities members pointers cells scalars full after :=
  let ⟨within, run⟩ := runs other
  ⟨within, run.mapWarm within step⟩

/-- Extend the final heap of once initializers with caller graphs. -/
theorem BuilderRuns.onGraph {items : List Surface.ExternalItem} {plan : StaticPlan}
    {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)} {arities : CellUnit → GlobalInfo} {scalars : Bool}
    {before : ReaderAtCodes} {after : AfterCells}
    (runs : BuilderRuns base program items ids plan names all units inits context arities
      members pointers cells scalars more before) (other : Name → Value)
    (step : (AfterCells.atCodes more (codePointerMap program context other) program members
      pointers cells).Implies after) :
    BuilderRun base program items ids plan names all units inits (codePointerMap program context other)
      arities members pointers cells scalars more after :=
  BuilderRuns.mapWarm runs other (AfterCells.atCodes.fromTied step)

section Startup

variable {items : List Surface.ExternalItem} {plan : StaticPlan}
  {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
  {inits : List (Name × Clight.Ident)} {arities : CellUnit → GlobalInfo} {order : InitializerOrder}
  {scalars : Bool} {before : ReaderAtCodes} {after : AfterCells}

/-- Project a closure-building run at the exact code map installed by the program. -/
theorem BuilderRunsOver.mapWarm {full : RouteConfig}
    {leaf : CellBuilder.Leaf CellReplay.Cached}
    (runs : BuilderRunsOver leaf base program items ids plan names all units inits context arities
      members pointers cells scalars full before) (other : Name → Value)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids (codePointerMap program context other) cells) after) :
    BuilderRunOver leaf base program items ids plan names all units inits (codePointerMap program context other)
      arities members pointers cells scalars full after :=
  let ⟨within, run⟩ := runs other
  ⟨within, run.mapWarm within step⟩

/-- Extend the final heap of once initializers with caller graphs. -/
theorem BuilderRunsOver.onGraph {leaf : CellBuilder.Leaf CellReplay.Cached}
    (runs : BuilderRunsOver leaf base program items ids plan names all units inits context arities
      members pointers cells scalars more before) (other : Name → Value)
    (step : (AfterCells.atCodes more (codePointerMap program context other) program members
      pointers cells).Implies after) :
    BuilderRunOver leaf base program items ids plan names all units inits (codePointerMap program context other)
      arities members pointers cells scalars more after :=
  BuilderRunsOver.mapWarm runs other (AfterCells.atCodes.fromTied step)

/-- Assignments and once stores preserve the configuration with the code map. -/
theorem StartupBuilderRunsOver.mapWarm {full : RouteConfig} {leaf : CellBuilder.Leaf CellReplay.Cached} {calls : StartupCalls}
    (runs : StartupBuilderRunsOver leaf calls base program items ids plan names all units inits context
      arities order members pointers cells scalars full before) (other : Name → Value)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids (codePointerMap program context other) cells) after) :
    StartupBuilderRunOver leaf calls base program items ids plan names all units inits
      (codePointerMap program context other) arities order members pointers cells scalars full after :=
  let ⟨sequence, within, run⟩ := runs other
  ⟨sequence, within, run.mapWarm within step⟩

/-- Extend the final heap of a mixed initializer order with caller graphs. Both
the code pointers and the values placed by direct and once stores are preserved. -/
theorem StartupBuilderRunsOver.onGraph {leaf : CellBuilder.Leaf CellReplay.Cached} {calls : StartupCalls}
    (runs : StartupBuilderRunsOver leaf calls base program items ids plan names all units inits context
      arities order members pointers cells scalars more before) (other : Name → Value)
    (step : (AfterCells.atCodes more (codePointerMap program context other) program members
      pointers cells).Implies after) :
    StartupBuilderRunOver leaf calls base program items ids plan names all units inits
      (codePointerMap program context other) arities order members pointers cells scalars more after :=
  StartupBuilderRunsOver.mapWarm runs other (AfterCells.atCodes.fromTied step)

/-- Assignments and once stores preserve the configuration with the code map. -/
theorem StartupBuilderRuns.mapWarm {full : RouteConfig} {calls : StartupCalls}
    (runs : StartupBuilderRuns calls base program items ids plan names all units inits context
      arities order members pointers cells scalars full before) (other : Name → Value)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids (codePointerMap program context other) cells) after) :
    StartupBuilderRun calls base program items ids plan names all units inits
      (codePointerMap program context other) arities order members pointers cells scalars full after :=
  let ⟨sequence, within, run⟩ := runs other
  ⟨sequence, within, run.mapWarm within step⟩

/-- Extend the final heap of a mixed initializer order with caller graphs. Both
the code pointers and the values placed by direct and once stores are preserved. -/
theorem StartupBuilderRuns.onGraph {calls : StartupCalls}
    (runs : StartupBuilderRuns calls base program items ids plan names all units inits context
      arities order members pointers cells scalars more before) (other : Name → Value)
    (step : (AfterCells.atCodes more (codePointerMap program context other) program members
      pointers cells).Implies after) :
    StartupBuilderRun calls base program items ids plan names all units inits
      (codePointerMap program context other) arities order members pointers cells scalars more after :=
  StartupBuilderRuns.mapWarm runs other (AfterCells.atCodes.fromTied step)

/-- The same-runtime case of `StartupBuilderRuns.mapWarm`. -/
theorem OrderedBuilderRuns.mapWarm {full : RouteConfig}
    (runs : OrderedBuilderRuns base program items ids plan names all units inits context arities order
      members pointers cells scalars full before) (other : Name → Value)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids (codePointerMap program context other) cells) after) :
    OrderedBuilderRun base program items ids plan names all units inits (codePointerMap program context other)
      arities order members pointers cells scalars full after :=
  StartupBuilderRuns.mapWarm runs other step

/-- `StartupBuilderRuns.onGraph` where the runtime of the reader serves every call. -/
theorem OrderedBuilderRuns.onGraph
    (runs : OrderedBuilderRuns base program items ids plan names all units inits context arities order
      members pointers cells scalars more before) (other : Name → Value)
    (step : (AfterCells.atCodes more (codePointerMap program context other) program members
      pointers cells).Implies after) :
    OrderedBuilderRun base program items ids plan names all units inits (codePointerMap program context other)
      arities order members pointers cells scalars more after :=
  StartupBuilderRuns.onGraph runs other step

/-- Keep the final tie also when the first call constructs a decimal constant. -/
theorem DecimalBuilderRuns.mapWarm {full : RouteConfig}
    (runs : DecimalBuilderRuns base program items ids plan names all units inits context arities order
      members pointers cells scalars full before) (other : Name → Value)
    (step : AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids (codePointerMap program context other) cells) after) :
    DecimalBuilderRun base program items ids plan names all units inits (codePointerMap program context other)
      arities order members pointers cells scalars full after :=
  StartupBuilderRuns.mapWarm runs other step

/-- `StartupBuilderRuns.onGraph` where the first cell holds a decimal constant. -/
theorem DecimalBuilderRuns.onGraph
    (runs : DecimalBuilderRuns base program items ids plan names all units inits context arities order
      members pointers cells scalars more before) (other : Name → Value)
    (step : (AfterCells.atCodes more (codePointerMap program context other) program members
      pointers cells).Implies after) :
    DecimalBuilderRun base program items ids plan names all units inits (codePointerMap program context other)
      arities order members pointers cells scalars more after :=
  StartupBuilderRuns.onGraph runs other step

end Startup

/-- Applying closures keeps the caller obligation for each smaller nesting depth. -/
theorem AfterCells.atCodes.closureGraphs
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {externs : Source.Model.Externs} {smallTags : Bool}
    (le : more.Extends need) (pointed : CodePointers program context codes)
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      RouteClosuresModuleCallRefines need base program context ids members pointers cells
        value globals built P fn decl body externs smallTags) :
    (AfterCells.atCodes more codes program members pointers cells).Implies
      (AfterCells.closureGraphs need base program ids members pointers cells codes globals built P
        fn decl body externs smallTags) := by
  intro value reserved world state memory start calls depth foreign
  exact start.2.onGraphs le ((runs value start.1).builtRuns codes pointed calls depth foreign)

end Builder

/-- Use the program code map for the caller graph and specialize foreign
closure execution to the warm tables established by the initializers. -/
theorem AfterCells.builtMemory.closureGraphs {more : RouteNeeds} {need : RouteNeeds}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram} {context : Direct.Context}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    {externs : Source.Model.Externs} {smallTags : Bool} {codes : Name → Value}
    (le : more.Extends need) (pointed : CodePointers program context codes)
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      RouteClosuresModuleCallRefines need base program context ids members pointers cells
        value globals built P fn decl body externs smallTags) :
    (AfterCells.builtMemory more program members pointers cells).Implies
      (AfterCells.closureGraphs need base program ids members pointers cells codes globals built P
        fn decl body externs smallTags) := by
  intro value reserved world state memory start
  exact AfterCells.atCodes.closureGraphs le pointed runs ⟨start.1, start.2 codes⟩

variable {before after : AfterCells} {projectionIds : ProjectionHeaderClight.Identifiers}
variable {base : MpzGhost → Runtime.Interface} {declarations : List (Decl .impure)}
  {strings names : List (Name × String)} {ownMembers : List Closing.Input}
  {ownPointers inits : List (Name × Clight.Ident)} {units constants : List CellUnit}
  {items : List Surface.ExternalItem} {plan : StaticPlan}

/-- Preserve the initializer execution while changing its final postcondition. -/
theorem FilledCellRuns.mapFinal
    (step : before.Implies after)
    (runs : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells before) :
    FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers cells
        after :=
  FilledCellRuns.mapWarm step.withTables runs

/-- Preserve the initializer execution while changing its final postcondition. -/
theorem StaticFilledRuns.mapFinal
    (step : before.Implies after)
    (runs : StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells before) :
    StaticFilledRuns base program items projectionIds plan names members units
      inits ownMembers ownPointers cells
        after :=
  StaticFilledRuns.mapWarm step.withTables runs

/-- Preserve the initializer execution while changing its final postcondition. -/
theorem FilledConstantRuns.mapFinal
    (step : before.Implies after)
    (runs : FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells before) :
    FilledConstantRuns base program projectionIds declarations strings members pointers
      constants units
      inits ownMembers ownPointers cells
        after :=
  FilledConstantRuns.mapWarm step.withTables runs

/-- A change to the postcondition preserves the entire startup execution. -/
theorem StartupWith.mapFinal {source : StartupSource} {calls : StartupCalls}
    {order : InitializerOrder}
    (step : before.Implies after)
    (runs : StartupWith source calls base program projectionIds items plan names members
      units order inits ownMembers ownPointers cells before) :
    StartupWith source calls base program projectionIds items plan names members
      units order inits ownMembers ownPointers cells after :=
  StartupWith.mapWarm step.withTables runs

/-- Preserve the initializer execution while changing its final postcondition, for every relation of the
calls at startup. -/
theorem StartupRuns.mapFinal {calls : StartupCalls} {order : InitializerOrder}
    (step : before.Implies after)
    (runs : StartupRuns calls base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells before) :
    StartupRuns calls base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        after :=
  StartupWith.mapFinal (source := InitializersRun) (calls := calls) step runs

/-- Carry the conclusion through the ordinary initializer order. -/
theorem OrderedRuns.mapFinal {order : InitializerOrder}
    (step : before.Implies after)
    (runs : OrderedRuns base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells before) :
    OrderedRuns base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        after :=
  StartupRuns.mapFinal (calls := InitializerOrder.Called) step runs

/-- Read the held heap in place of the tables of the runtime. -/
theorem DecimalStarts.builtMemory {order : InitializerOrder}
    (runs : DecimalStarts base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells (AfterCells.held need program cells)) :
    DecimalStarts base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        (AfterCells.builtMemory need program ownMembers ownPointers cells) :=
  StartupRuns.builtMemory (calls := DecimalCalls) runs

/-- Preserve the initializer execution while changing its final postcondition. -/
theorem DecimalStarts.mapFinal {order : InitializerOrder}
    (step : before.Implies after)
    (runs : DecimalStarts base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells before) :
    DecimalStarts base program projectionIds items plan names members units order
      inits ownMembers ownPointers cells
        after :=
  StartupRuns.mapFinal (calls := DecimalCalls) step runs

/-- Preserve the initializer execution while changing its final postcondition. -/
theorem StaticConstantRuns.mapFinal
    (step : before.Implies after)
    (runs : StaticConstantRuns base program projectionIds items plan names members constants units
      inits ownMembers ownPointers cells before) :
    StaticConstantRuns base program projectionIds items plan names members constants units
      inits ownMembers ownPointers cells
        after :=
  StaticConstantRuns.mapWarm step.withTables runs

end CertiLean.EndToEnd
