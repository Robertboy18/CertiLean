/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.CellInitial
public import CertiLean.EndToEnd.Closing.Counted.Trees
public import CertiLean.EndToEnd.Closing.FreshImage
public import CertiLean.EndToEnd.Rows.IntBuilderReached
public import CertiLean.Simulation.Concrete.Heap.Covered.LeafImage

/-! # Calls on fresh arguments after the once stores -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Simulation.Concrete.Heap

/-- A single memory obtained by the checked cell stores supports every fresh
argument forest at every table of digits. Placement, parameter binding and ABI casts are all
conclusions. -/
def FreshCellRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (members : List Closing.Input) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CellsInitializedAt program runtime cells inits value ∧
  ∃ reserved start state memory,
    (∀ pointers, ClosureStaticReached program pointers reserved start state memory) ∧
    Closing.TablesWarm members program.input [] cells value reserved start memory ∧
    ∀ (image : HeapImage) roots, FreshImage image roots →
      roots.length = declaration.params.toList.length →
      let args := roots.map ImageValue.source
      let placed := (image.target memory).1
      ∀ digits : DigitTable, ∃ allocation targets entry,
        allocation.digits = digits ∧
        ParametersTyped declaration.params.toList args ∧
        allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList args) targets ∧
        ArgumentsCasted program (runtime allocation image.source.heap) placed
          (function.parameters.map Prod.snd) targets ∧
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList args
          (Source.Model.enter image.source) = some entry ∧
        ∀ result bodyState,
          Exec (CertiLean.Runtime.model primitives) .empty entry code (.returned result bodyState) →
          ∀ caller locals temps continuation temporary,
            ClightCallReturns program (runtime allocation image.source.heap) ids reserved reserved
              function targets caller locals temps continuation temporary placed allocation
              (GeneratedValueType · declaration.type) (Source.Model.leave image.source bodyState)
              result

/-- Rebase scalar cells across the placement of a new forest. The heap image
supplies the caller relation and counts. The scalar-cell and ABI checks are
on the generated table and signature alone. -/
theorem IntBuilderCallRefines.freshCells
    {input : Closing.Input} {members : List Closing.Input} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {inits : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {primitives : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    (refines : IntBuilderCallRefines input members base ids cells)
    (closed : CountedClosedCellRuns input.program runtime ids primitives entries members []
      cells inits value input.function input.declaration input.code UnsharedImageEntry)
    (runtimeEq : runtime = fun allocation heap => ContractLayer.extend
      (IntArithRun.extend base (MpzGhost.withMalloc allocation heap).headed)
      (MpzGhost.withMalloc allocation heap).headed)
    (typed : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (targets : ∀ c ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (value c.1) target ∧
        Memory.decode (OnceStatics.slotChunk (value c.1))
          (Memory.encode (OnceStatics.slotChunk (value c.1)) target) = target)
    (signature : treeParameters input.declaration.params.toList
      (input.function.parameters.map Prod.snd) = true) :
    FreshCellRuns input.program runtime ids
      ((Source.Model.prims.withWarmCells (Closing.tablesStored [] cells value)).closeCalls
        (members.map Closing.Input.declaration))
      members cells inits value input.function input.declaration input.code := by
  subst runtime
  obtain ⟨⟨address, start, objects, memory, _, reached, warm, _⟩, initialized⟩ := closed
  let reserved := Closing.groundCellReserved input.program.input [] address cells
  have valid := ((reached (fun _ => .undefined)).ready ids).2
  have scalar : ∀ c ∈ cells, ∀ a, value c.1 ≠ .heap a := by
    intro c mem a eq
    -- A value represented even in the empty world cannot point into the heap.
    obtain ⟨_, relation, _⟩ := targets c mem (BlockAllocation.entry .one)
    rw [eq] at relation
    exact Nat.not_lt_zero _ relation.allocated
  refine ⟨initialized, reserved, start, _, memory, reached, warm, ?_⟩
  intro image roots fresh arity args placed digits
  obtain ⟨first, boundary, _, values, avoids⟩ :=
    HeapBoundary.of_heapImage ids image fresh.wellFormed.1 memory (headroom := 0) (by decide)
  have boundary := boundary.withDigits digits
  let allocation := first.withDigits digits
  have keeps := HeapImage.preservesExistingBlocks_target image memory
  have later := Closing.tablesWarm_rebase members input.program.input [] cells value
    (fun _ => nofun) scalar (laterAllocation := allocation) warm
    (keeps.preservesReservedBlocks valid)
  have relation : AllocationStateRelation ids reserved allocation image.source placed :=
    { boundary.relation with
      avoidsReserved := fun addr below mem => avoids addr below (valid _ mem) }
  let rt := ContractLayer.extend
    (IntArithRun.extend base (MpzGhost.withMalloc allocation image.source.heap).headed)
    (MpzGhost.withMalloc allocation image.source.heap).headed
  obtain ⟨types, targets, related, casts⟩ :=
    treeArguments (program := input.program) (runtime := rt) (memory := placed)
      (allocation := allocation) (args := args) signature (by simpa [args] using arity) (by
        intro val mem
        obtain ⟨root, member, rfl⟩ := List.mem_map.mp mem
        exact ⟨by cases root <;> trivial, _, values root (fresh.wellFormed.2 root member)⟩)
  let p := (Source.Model.prims.withWarmCells (Closing.tablesStored [] cells value)).closeCalls
    (members.map Closing.Input.declaration)
  obtain ⟨entry, bound⟩ := types.bindParams_exists (primitives := p) (Source.Model.enter image.source)
  refine ⟨allocation, targets, entry, rfl, types, related, casts, bound, ?_⟩
  intro result bodyState exec caller locals temps continuation temporary
  obtain ⟨target, final, extended, traces, steps, extension, frame, finalRel, -, resultRel, resultType⟩ :=
    refines value typed allocation image.source.heap image fresh.wellFormed.1
      fresh.unshared
      args entry result bodyState types bound exec reserved allocation placed targets
      caller locals temps continuation temporary relation
      ⟨boundary.counts, .refl _, HeapImage.source_ties _ _ _ _⟩
      (fun block inside => keeps.validBlock (valid block inside)) later related casts
  exact ⟨target, final, extended, traces, steps, extension, frame, finalRel, resultRel, resultType⟩

end CertiLean.EndToEnd
