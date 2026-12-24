/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Contract.HeaderWarmShaped
import CertiLean.Simulation.Concrete.Body.Once.Stored
import CertiLean.Tactic.Axioms

/-!
# Instances of the premises of the warm contract claims of a shaped body

`GeneratedCallee.warmShapedCallRefinesAt` asks that the primitive calls of the names of the table
of statics (`staticReads`) and of the table of once cells (`onceReads`) are not calls of the
declaration and keep the state and return the stored values, and it runs from the caller worlds
whose statics are placed and whose cells are warm. The primitives that read the stored values of
both tables (`Primitives.withWarmCells` at `Closing.tablesStored`) meet both read premises
at every pair of tables whose names differ from the declaration's (`staticReads_withWarmCells`,
`onceReads_withWarmCells`), here at one table of one static and one cell; at the empty tables every
caller world is warm. At the inline-closure header
(`CalleeEntryReady.headerContractWarmShapedCallRefines_linked`) the function map
`contractTableFunctions` maps neither the stored names, here the static and the cell of that table,
nor the declaration, and the calls of the source primitives with the stored values are shaped at
every signature that claims no result shape for the stored names. The general claim
(`CalleeEntryReady.headerContractWarmShapedCallRefines_of`) has two instances: at the constructor
claims under the tie of the framed ghost and at every claim other than `live` under that tie and
the header tags of the other objects
(`CalleeEntryReady.headerContractWarmShapedHeadersCallRefines_linked`). The first is applied to a
generated function with a terminating source run that reads a once cell in
`CertiLeanTest.Runtime.WarmShapedGenerated` (`pickI_warm`, `pickI_nil_returns`), and to one
whose source run reads a ground static in `CertiLeanTest.Runtime.WarmShapedStatic`
(`pickS_warm`, `pickS_nil_initial`, `pickS_nil_returns`). The theorems used here hold for every
program and every pair of tables.
-/

namespace CertiLeanTest.Runtime.WarmShaped

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- One table: the static `s` at the global `global` and the cell `c` with the globals `slot` and
`cell`, both stored as `lean_box(3)`, read by a declaration named `f`. -/
example {base : CertiLean.Runtime.Primitives} {declaration : Decl .impure}
    (named : declaration.name = `f) {type : Expr} {global slot cell : Clight.Ident} :
    (∀ entry ∈ (StaticValues.mk [(`s, global)] fun _ => .tagged 3).pointers,
      entry.1 ≠ declaration.name ∧
        ∀ {arguments state finalState result},
          (base.withWarmCells
              (EndToEnd.Closing.tablesStored [(`s, global)] [(`c, type, slot, cell)]
                fun _ => .tagged 3)).call entry.1 arguments state finalState result →
            finalState = state ∧ result = .tagged 3) ∧
    (∀ entry ∈ [(`c, type, slot, cell)],
      entry.1 ≠ declaration.name ∧
        ∀ {arguments state finalState result},
          (base.withWarmCells
              (EndToEnd.Closing.tablesStored [(`s, global)] [(`c, type, slot, cell)]
                fun _ => .tagged 3)).call entry.1 arguments state finalState result →
            finalState = state ∧ result = .tagged 3) :=
  ⟨staticReads_withWarmCells fun entry member => by
      rw [List.mem_singleton.1 member, named]; exact (by decide : (`s : Name) ≠ `f),
    onceReads_withWarmCells fun entry member => by
      rw [List.mem_singleton.1 member, named]; exact (by decide : (`c : Name) ≠ `f)⟩

/-- At the empty tables, the premise of the claim holds at every caller world. -/
example (context : EmitC.Direct.Context) (input : Clight.ProgramInput)
    (value : Name → SourceValue) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) :
    (StaticValues.mk [] value).PlacedAt context input reserved allocation memory ∧
      (OnceStatics.mk
          (([] : List (Name × Expr × Clight.Ident × Clight.Ident)).map fun entry =>
            (entry.1, entry.2.2))
          value).Warm input reserved allocation memory :=
  ⟨StaticValues.placed_nil input value reserved allocation memory,
    fun _ member => by simp at member⟩

/-- At the table of the static `s` and the cell `c`, the function map of the warm header claim
maps neither name, at every input and every contract selection. -/
example (input : EndToEnd.Closing.Input) {links : List (Name × Clight.Function)}
    {selection : EndToEnd.Closing.ContractSelection} {intIds : EmitC.NatToIntClight.Identifiers}
    {type : Expr} {global slot cell : Clight.Ident} {value : Name → SourceValue} :
    input.contractTableFunctions links selection intIds [(`s, global)] [(`c, type, slot, cell)]
        `s = none ∧
      input.contractTableFunctions links selection intIds [(`s, global)] [(`c, type, slot, cell)]
        `c = none :=
  ⟨EndToEnd.Closing.Input.contractTableFunctions_stored (value := value)
      (Option.isSome_iff_exists.mpr ⟨_, EndToEnd.Closing.tablesStored_of_static
        (List.mem_singleton_self (`s, global))⟩),
    EndToEnd.Closing.Input.contractTableFunctions_stored (value := value)
      (Option.isSome_iff_exists.mpr ⟨_, EndToEnd.Closing.tablesStored_of_cell
        (List.mem_singleton_self (`c, type, slot, cell))⟩)⟩

/-- The function map of the warm header claim does not map the declaration, at every pair of
tables. -/
example (input : EndToEnd.Closing.Input) {links : List (Name × Clight.Function)}
    {selection : EndToEnd.Closing.ContractSelection} {intIds : EmitC.NatToIntClight.Identifiers}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} :
    input.contractTableFunctions links selection intIds pointers cells input.declaration.name =
      none :=
  EndToEnd.Closing.Input.contractTableFunctions_declaration

/-- The source primitives with the stored values of both tables have shaped calls at every
signature that claims no result shape for the modeled externs and the stored names. -/
example {P : List (Decl .impure)} {signature : Simulation.Concrete.Heap.ShapeSignature}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (storedResults :
      ∀ name, (EndToEnd.Closing.tablesStored pointers cells value name).isSome = true →
        signature.result name = none) :
    Simulation.Concrete.Heap.CallsShaped P signature
      (Source.Model.prims.withWarmCells
        (EndToEnd.Closing.tablesStored pointers cells value)).call :=
  Simulation.Concrete.Heap.CallsShaped.withWarmCells
    (Simulation.Concrete.Heap.CallsShaped.prim primResults) storedResults

/--
info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms shapedCalls_closeCalls_of_ne GeneratedCallee.warmShapedCallRefinesAt
  Simulation.Concrete.Heap.CallsShaped.withWarmCells CountedShapedReadyAt.withWarmCells
  staticReads_withWarmCells onceReads_withWarmCells
  EndToEnd.Closing.Input.contractTableFunctions_stored
  EndToEnd.Closing.Input.closedCallsRefineAt_contractTableFunctions
  EndToEnd.Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_of
  EndToEnd.Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked
  EndToEnd.Closing.Input.CalleeEntryReady.headerContractWarmShapedHeadersCallRefines_linked

end CertiLeanTest.Runtime.WarmShaped
