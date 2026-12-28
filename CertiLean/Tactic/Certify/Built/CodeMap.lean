/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Built.Cells

/-!
# Keeping the code map of a checked initialization

A closure stored by an initializer already contains its target code
pointer. Keep the resulting tie at that code map and project the same
run to the caller's graph, including its warm cells.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {members : List Closing.Input}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {base : MpzGhost → Runtime.Interface} {context : Direct.Context}
  {ids : ProjectionHeaderClight.Identifiers} {full : RouteConfig}

/-- The exact tie at the code pointers used by the initializer calls. -/
def ReaderAtCodes.tied (need : RouteConfig) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : ReaderAtCodes :=
  fun codes => AfterCells.tied need program ids codes cells

/-- Keep the cells and the code map even before choosing a reader. -/
theorem ReaderAtCodes.tied_ready :
    (ReaderAtCodes.tied full program ids cells).Ready full program context ids cells := by
  intro codes _ value reserved entry world state memory typed _ tie valid
  exact ⟨typed, valid, entry, tie⟩

variable {items : List Surface.ExternalItem} {plan : StaticPlan}
  {names : List (Name × String)} {all : List Closing.Input} {units : List CellUnit}
  {inits : List (Name × Clight.Ident)} {arities : CellUnit → GlobalInfo} {order : InitializerOrder}
  {scalars : Bool} {before after : ReaderAtCodes}

/-- Use the complete run of the once cells, with the very same code pointers. -/
theorem BuilderRuns.project
    (step : ∀ codes, AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids codes cells) (after codes))
    (runs : BuilderRuns base program items ids plan names all units
    inits context arities members pointers cells scalars full before) :
    BuilderRuns base program items ids plan names all units inits context arities
      members pointers cells scalars full after :=
  fun other => runs.mapWarm other (step _)

/-- Direct stores and once cells supply their results in program order. -/
theorem OrderedBuilderRuns.project
    (step : ∀ codes, AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids codes cells) (after codes))
    (runs : OrderedBuilderRuns base program items ids plan names
    all units inits context arities order members pointers cells scalars full before) :
    OrderedBuilderRuns base program items ids plan names all units inits context arities order
      members pointers cells scalars full after :=
  fun other => runs.mapWarm other (step _)

/-- Keep the run of the decimal initializer together with all later stores. -/
theorem DecimalBuilderRuns.project
    (step : ∀ codes, AfterCells.WithTables program members pointers cells
      (AfterCells.tied full program ids codes cells) (after codes))
    (runs : DecimalBuilderRuns base program items ids plan names
    all units inits context arities order members pointers cells scalars full before) :
    DecimalBuilderRuns base program items ids plan names all units inits context arities order
      members pointers cells scalars full after :=
  fun other => runs.mapWarm other (step _)

end CertiLean.EndToEnd
