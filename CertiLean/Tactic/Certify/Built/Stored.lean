/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.CellInitial
public import CertiLean.Tactic.Certify.Built.Cells

/-! # Caller graphs after stores of independently checked cell values -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Each cell initializer returns its stored value and leaves the source state
unchanged. Over the same ground objects and warm cells every caller graph
supports the reader for every table of digits. This makes no claim about lock acquisition. -/
def StoredGraphRuns (codes : Name → Value) (need : RouteNeeds) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (prims : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure) : Prop :=
  CellsInitializedAt program runtime cells inits value ∧
  ∃ address, ∃ start : BlockAllocation, ∃ objects memory,
    let state := GroundStatics.initialSourceOf start.sourceNext objects
    let reserved := Closing.groundCellReserved program.input pointers address cells
    let actual := Closing.groundCellValue pointers address value
    (∀ cell ∈ cells, actual cell.1 = value cell.1) ∧
    ClosureStaticReached program codes reserved start state memory ∧
    Closing.TablesWarm members program.input pointers cells actual reserved start memory ∧
    ∀ digits : DigitTable, GraphCalls need (RouteStrings program) codes reserved digits state program
      runtime (prims actual) fn decl body

/-- The count and layout facts come from the reached memory after the cell
stores. Recover cell typing from the checked initializer results. -/
theorem CountedClosedCellRuns.graphs {codes : Name → Value} {need : RouteNeeds}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {prims : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {inits : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure} {entries pre}
    (initial : CountedClosedCellRuns program runtime ids prims entries members pointers cells inits
      value fn decl body pre)
    (typed : ∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1)
    (runs : ∀ actual : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (actual cell.1) cell.2.1) →
      BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells actual)
        program runtime (prims actual) fn decl body)
    (unread : need.scalars = false) :
    StoredGraphRuns codes need program runtime prims members pointers cells inits value fn decl body := by
  obtain ⟨⟨address, start, objects, memory, same, reached, warm, _⟩, initialized⟩ := initial
  refine ⟨initialized, address, start, objects, memory, same, reached codes, warm, ?_⟩
  have reader := runs (Closing.groundCellValue pointers address value) fun cell h => by
    rw [same cell h]
    exact typed cell h
  -- The placement steps preserve every choice of table. Choose it before adding the caller graph.
  intro digits
  have atTable := (reached codes).withDigits (digits := digits) (fun h => h.withDigits digits)
  exact reader.onGraphs (ClosureStaticReached.heapHeld atTable (need := need) (strings := RouteStrings program)
    (by simp [unread])) id (fun _ _ => Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm)

end CertiLean.EndToEnd
