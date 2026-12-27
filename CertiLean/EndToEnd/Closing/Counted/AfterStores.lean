/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.CellInitial
public import CertiLean.EndToEnd.Closing.Static.Runs

/-! # Calls after placing arguments in a world with initialized once cells -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Concatenate two construction histories at the same reserved set. -/
theorem ReachedFrom.bind {start next : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {codes : Name → Value} {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (later : ReachedFrom next codes reserved allocation state memory)
    (first : ∀ {a s m}, next a s m → ReachedFrom start codes reserved a s m) :
    ReachedFrom start codes reserved allocation state memory := by
  induction later with
  | start h => exact first h
  | place _ a b c d e f g h ih => exact .place ih a b c d e f g h
  | construct _ a b c d e f ih => exact .construct ih a b c d e f
  | setScalar _ step ih => exact .setScalar ih step
  | store _ frontier agrees ih => exact .store ih frontier agrees

/-- The cells hold the results of the checked initializer functions. From a single
reached world with those stores, place closures and constructor arguments and write
scalar fields without touching reserved blocks. Every resulting world has warm tables
and supports the call at the same source values. The start exists at every table of digits. -/
def AfterStores (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  CellsInitializedAt program runtime cells inits cellValue ∧
  ∀ digits : DigitTable, ∃ (address : Name → SourceAddress) (start : BlockAllocation)
    (objects : SourceAddress → CertiLean.Runtime.HeapObject) (stored : Memory.State),
    let initial := GroundStatics.initialSourceOf start.sourceNext objects
    let reserved := Closing.groundCellReserved program.input pointers address cells
    let values := Closing.groundCellValue pointers address cellValue
    start.digits = digits ∧
    (∀ entry ∈ cells, values entry.1 = cellValue entry.1) ∧
    (∀ codes, ClosureStaticReached program codes reserved start initial stored) ∧
    ∀ codes allocation state memory,
      ReachedFrom (fun a s m => a = start ∧ s = initial ∧ m = stored)
        codes (fun _ => False) allocation state memory →
      Closing.TablesWarm members program.input pointers cells values reserved allocation memory ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        pre arguments state →
        bindParams (CertiLean.Runtime.model (primitives values)) declaration.params.toList arguments
          (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (primitives values)) .empty entryState code
          (.returned result bodyState) →
        ∀ argumentValues, allocation.ArgumentsRelation (entries arguments) argumentValues →
        ArgumentsCasted program (runtime allocation state.heap) memory
          (function.parameters.map Prod.snd) argumentValues →
        ∀ caller callerLocals callerTemps continuation temporary,
          ClightCallReturns program (runtime allocation state.heap) projectionIds reserved reserved
            function argumentValues caller callerLocals callerTemps continuation temporary memory
            allocation (GeneratedValueType · declaration.type)
            (Source.Model.leave state bodyState) result

/-- Extend the witness of the cell stores using preservation of the reserved blocks.
The original reached claim then applies to the concatenated construction history. -/
theorem CountedClosedCellRuns.afterStores
    {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {inits : List (Name × Clight.Ident)} {cellValue : Name → SourceValue}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (closed : CountedClosedCellRuns program runtime projectionIds primitives entries members pointers cells
      inits cellValue function declaration code pre) :
    AfterStores program runtime projectionIds primitives entries members pointers cells
      inits cellValue function declaration code pre := by
  obtain ⟨⟨address, first, objects, stored, same, reached, warm, runs⟩, initialized⟩ := closed
  refine ⟨initialized, fun digits => ?_⟩
  -- The same start at the table `digits`.
  let start := first.withDigits digits
  have reached : ∀ codes, ClosureStaticReached program codes
      (Closing.groundCellReserved program.input pointers address cells) start
      (GroundStatics.initialSourceOf start.sourceNext objects) stored := fun codes =>
    (reached codes).withDigits fun started => started.withDigits digits
  refine ⟨address, start, objects, stored, rfl, same, reached, ?_⟩
  intro codes allocation state memory later
  have held := later.warm (Closing.tablesWarm_transport members program.input pointers cells
    (Closing.groundCellValue pointers address cellValue)) (projectionIds := projectionIds)
    (reserved := Closing.groundCellReserved program.input pointers address cells)
    (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact (reached codes).ready projectionIds)
    (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact warm)
  refine ⟨held, ?_⟩
  intro args entry result final typed ok bound exec targets
  refine runs args state entry result final typed ok bound exec codes _ allocation memory targets
    ?_ held
  apply (later.mono (fun _ => False.elim)).bind
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  exact reached codes

end CertiLean.EndToEnd
