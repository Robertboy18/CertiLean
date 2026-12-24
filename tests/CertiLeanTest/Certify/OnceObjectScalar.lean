/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Once.ObjectScalar

/-!
# A closed term that boxes a warm scalar read keeps constructor values

The shape of the closed term `Int8.instLeast?._closed_0`: it reads the scalar once cell of
`Int8.minValue`, boxes the `Int8` it holds and returns `some` of the box. Over the warm read of
that cell at the scalar `-128` (the byte `128`), its source runs satisfy `KeepsReach`
(`CertiLean.EndToEnd.scalarRead_keepsReach_warm`): the premises of the theorem hold at this table
and body, so they hold together for one example. The premise `scalarValues` of
`CertiLean.EndToEnd.OnceInitialWith.of_mixedCellsDefinedCheck` holds at a table of that one
scalar cell (`table_scalarValues`), and all its premises hold together at the empty table of every
certify input (`initial_empty`). The premises of
`CertiLean.EndToEnd.OnceColdCallRefinesAt.of_agree` hold at that table for a map that differs
from its stored values at another name (`table_agree`, `other_ne`), and then the stored values
of the table agree (`table_stored_eq`). At one object cell and the scalar values `stored`, the
mixed stored values are those of the map at the object cell and `stored` at `cell`
(`mixed_object`, `mixed_scalar`), and the check of
`CertiLean.EndToEnd.OnceObjectScalarRefines.of_cellsDefinedCheck` holds at the empty table
(`checked_empty`), and the scalar cell is outside the object cells (`table_outside`), as
`CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.onceObjectScalarRefines` takes it. Each is
one example.
-/

namespace CertiLeanTest.Certify.OnceObjectScalar

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean
open CertiLean.EndToEnd (KeepsReach constructorsCheck scalarRead_keepsReach_warm)

/-- The name of the scalar once cell that the closed term reads. -/
def cell : Name := `Example.minValue

/-- The stored values: the cell holds the byte `128`. -/
def cells (name : Name) : Option SourceValue :=
  if name == cell then some (.scalar (.uint8 128)) else none

/-- `let _x.1 := minValue`. -/
def read : LetDecl .impure :=
  { fvarId := ⟨.num `_uniq 1⟩, binderName := .num `_x 1, type := ImpureType.uint8,
    value := .fap cell #[] }

/-- `let _x.2 := box _x.1; let _x.3 := some _x.2; return _x.3`. -/
def next : Code .impure :=
  .let { fvarId := ⟨.num `_uniq 2⟩, binderName := .num `_x 2, type := ImpureType.object,
         value := .box ImpureType.uint8 ⟨.num `_uniq 1⟩ } <|
  .let { fvarId := ⟨.num `_uniq 3⟩, binderName := .num `_x 3, type := ImpureType.object,
         value := .ctor { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }
           #[.fvar ⟨.num `_uniq 2⟩] } <|
  .return ⟨.num `_uniq 3⟩

/-- The body of the closed term. -/
def body : Code .impure := .let read next

/-- The declaration of the closed term. -/
def declaration : Decl .impure where
  name := `Example.instLeast._closed_0
  levelParams := []
  type := default
  params := #[]
  value := .code body
  inlineAttr? := none

/-- The source runs of the closed term over the warm read of its scalar cell keep and return
constructor values. -/
theorem keepsReach :
    KeepsReach fun state initialized result => ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((CertiLean.Source.Model.prims.withWarmCells cells).closeCalls [declaration])) .empty
        (CertiLean.Source.Model.enter state) body (.returned result bodyState) ∧
      CertiLean.Source.Model.leave state bodyState = initialized :=
  scalarRead_keepsReach_warm (names := []) (scalar := .uint8 128)
    (fun _ member => nomatch member) rfl (by simp [cells]) (by decide) rfl (by rfl)

/-- The stored values of a table with the scalar cell `cell`: the byte `128` there, the tagged
value `0` elsewhere. -/
def stored (name : Name) : SourceValue :=
  if name == cell then .scalar (.uint8 128) else .tagged 0

/-- The table of the one scalar cell `cell`, at the global identifiers `1` and `2`. -/
def table : OnceStatics := ⟨[(cell, .one, .bit0 .one)], stored⟩

/-- The premise `scalarValues` of `OnceInitialWith.of_mixedCellsDefinedCheck` at `table`, with no
object cell and the scalar values `stored`. -/
theorem table_scalarValues :
    ∀ entry ∈ table.cells, ([] : List Name).contains entry.1 = false →
      table.value entry.1 = stored entry.1 :=
  fun _ _ _ => rfl

/-- The premises of `OnceInitialWith.of_mixedCellsDefinedCheck` hold together at the empty table
of every certify input. -/
theorem initial_empty {input : CertiLean.EndToEnd.Closing.Input} :
    CertiLean.EndToEnd.OnceInitialWith input.program ⟨[], stored⟩ True :=
  CertiLean.EndToEnd.OnceInitialWith.of_mixedCellsDefinedCheck (objects := [])
    (scalars := stored) (fun _ member => nomatch member) rfl trivial

/-- The stored values `stored` with another value at a name outside `table`, as at an object cell
read by the body over the cells of an initializer. -/
def other (name : Name) : SourceValue :=
  if name == `Example.instLeast then .tagged 1 else stored name

/-- The premises `agreeStatics` and `agreeTable` of `OnceColdCallRefinesAt.of_agree` at the cells
of `table`, from `stored` to `other`, which differ at another name. -/
theorem table_agree : ∀ entry ∈ table.cells, other entry.1 = stored entry.1 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  rfl

/-- The maps `other` and `stored` differ. -/
theorem other_ne : other `Example.instLeast ≠ stored `Example.instLeast := by decide

/-- The stored values of the cells of `table` at `other` and at `stored` are the same
(`OnceStatics.stored_eq_of_agree`). -/
theorem table_stored_eq :
    OnceStatics.stored ⟨table.cells, other⟩ = OnceStatics.stored ⟨table.cells, stored⟩ :=
  OnceStatics.stored_eq_of_agree table_agree

/-- One object cell, the closed term `Example.instLeast`, at the default IR type. -/
def types : List (Name × Lean.Expr) := [(`Example.instLeast, default)]

/-- The mixed stored values of the object cell `Example.instLeast` at `other` and of the scalar
cells at `stored`: `other` at the object cell (`mixedStored_of_mem`). -/
theorem mixed_object :
    CertiLean.EndToEnd.mixedStored types stored other `Example.instLeast =
      .tagged 1 :=
  CertiLean.EndToEnd.mixedStored_of_mem (entry := (`Example.instLeast, default))
    (List.mem_singleton_self _)

/-- The mixed stored values at the scalar cell `cell`: the byte `128` of `stored`
(`mixedStored_of_not_contains`, whose premise holds at `cell`). -/
theorem mixed_scalar :
    CertiLean.EndToEnd.mixedStored types stored other cell = .scalar (.uint8 128) :=
  CertiLean.EndToEnd.mixedStored_of_not_contains (by decide)

/-- The premise `checked` of `OnceObjectScalarRefines.of_cellsDefinedCheck` holds at the empty
table of every certify input. -/
theorem checked_empty {input : CertiLean.EndToEnd.Closing.Input} :
    OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions []
      (fun name =>
        if (types.map Prod.fst).contains name then .int64
        else OnceStatics.slotChunk (stored name)) = true :=
  rfl

/-- The premises `cellsOutside` and `innerOutside` of
`Closing.Input.CalleeEntryReady.onceObjectScalarRefines` at the cells of `table`: the scalar cell
`cell` is not the object cell of `types`. -/
theorem table_outside :
    ∀ entry ∈ table.cells, (types.map Prod.fst).contains entry.1 = false := by
  decide

end CertiLeanTest.Certify.OnceObjectScalar
