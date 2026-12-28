/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellPublication.Launch
public import CertiLean.Tactic.Certify.Built.Cells

/-! # Calling a nullary reader in the exact memory left by startup

The checked run includes a source call and its Clight return. The same
reader also refines every admitted call on graphs extending this heap.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CellReplay.Stored

variable {program : CheckedProgram} {members : List Closing.Input}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {more need : RouteNeeds} {codes : Name → Value}
  {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
  {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}

/-- The ordinary reader and an unconditional return in the very same
memory and allocation. Both calls have the same source result. -/
def Returns (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (prims : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure) : AfterCells :=
  fun value reserve world state memory =>
    AfterCells.graphs need codes program runtime prims fn decl body value reserve world state memory ∧
    decl.params.toList = [] ∧ fn.parameters = [] ∧
    ∃ result final,
      Exec (CertiLean.Runtime.model (prims value)) .empty (Source.Model.enter state)
        body (.returned result final) ∧
      ∀ caller locals temps continuation temporary,
        ClightCallReturns program (runtime world state.heap) dispatcherIds
          reserve reserve fn [] caller locals temps continuation temporary memory world
          (GeneratedValueType · decl.type) (Source.Model.leave state final) result

/-- Use the ordinary evaluator for the reader, with its own switches,
declarations, and the values actually supplied by its tables. -/
noncomputable def read (fuel : Nat) (P : List (Decl .impure)) (externs : Source.Model.Externs)
    (smallTags : Bool) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (body : Code .impure)
    (value : Name → SourceValue) (last : CellReplay.Cached) : Bool :=
  match cells with
  | [] => false
  | cell :: _ =>
    let u : CellUnit := ⟨cell, body, P, pointers, cells, externs, smallTags⟩
    let stored := Closing.tablesStored pointers cells value
    (CellReplay.body u stored (CellReplay.invoke u stored fuel) (enter last) body).isSome

/-- Readiness after a replay of the reader in the final source heap. -/
def Ready (more : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (verify : (Name → SourceValue) → CellReplay.Cached → Bool) (after : AfterCells) : Prop :=
  ∀ ⦃value reserve world final memory⦄, verify value final = true →
    AfterCells.atCodes more codes program members pointers cells
      value reserve world (view final) memory →
    after value reserve world (view final) memory

/-- At the actual initialized tables, specialize the ordinary held-heap
theorem to the checked source execution with zero arguments. -/
theorem ready {P : List (Decl .impure)} {externs : Source.Model.Externs} {smallTags : Bool}
    {fuel : Nat}
    (le : more.Extends need)
    (source : decl.params.toList = []) (target : fn.parameters = [])
    (runs : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value)
        program runtime
        (((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers cells value)).closeCalls P) fn decl body) :
    Ready more codes program members pointers cells (read fuel P externs smallTags pointers cells body)
      (Returns need codes program runtime
        (fun value => ((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers cells value)).closeCalls P) fn decl body) := by
  intro value reserve world last memory verified start
  refine ⟨AfterCells.atCodes.graphs (prims := fun value =>
    ((Source.Model.routePrims externs smallTags).withWarmCells
      (Closing.tablesStored pointers cells value)).closeCalls P) le runs start,
    source, target, ?_⟩
  cases cells with
  | nil => contradiction
  | cons cell cells =>
    obtain ⟨⟨final, result⟩, ran⟩ := Option.isSome_iff_exists.mp verified
    have exec := CellReplay.body_sound (CellReplay.invoke_sound fuel) ran
    rw [view_enter] at exec
    refine ⟨result, view final, exec, ?_⟩
    intro caller locals temps k tmp
    obtain ⟨v, m, w, traces, steps, ext, -, frame, after, rel, typed⟩ :=
      runs value start.1 [] (view last) (Source.Model.enter (view last)) result (view final)
        (by rw [source]; exact .nil) (by rw [source]; rfl) exec reserve world memory []
        (start.2.restrictTo le) (by rw [source]; exact .nil) (by rw [target]; exact .nil)
        caller locals temps k tmp
    exact ⟨v, m, w, traces, steps, ext, frame, after.1.relation _, rel, typed⟩

end CertiLean.EndToEnd.CellPublication
