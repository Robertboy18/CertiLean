/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Closing
public import CertiLean.Contract.Nat.Compare
public import CertiLean.Runtime.Concrete.ClosureBlock
public import CertiLean.Simulation.Concrete.Heap.Counts
public import CertiLean.Simulation.Contract.Increment

/-!
# The comparisons under the invariant of the closure runs

`NatComparison.closureCallRunAt`: the Clight1 `dec` wrapper of a comparison of `NatComparison`
(`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`, `Int.decLe`) refines the
source step under the invariant of the counted closure runs: the closure heap relation
`EmbeddedClosureHeapRelation` and every premise of a list `extra`, when every premise of `extra`
survives target activity that preserves every existing block (`KeepsPreserveTarget`) and one of
them ties the ghost of the contracts (`tied`). It is `NatComparison.clightCallRunAt` at that
invariant, with the closure heap relation carried by `EmbeddedClosureHeapRelation.transport`.
`NatComparison.closureCallsRefineAt`: the typed calls of the modeled externs refine over
`functions selected ids` under that invariant (`callsRefineAt_of_runs`).
`NatComparison.closureCallRunAt_mpzTied` is the instance of `closureCallRunAt` at the one
premise `MpzTied ghost entry` of a ghost with the frame law, which has both premises.
`MpzGhost.keepsErase` and `MpzGhost.Framed.keepsFree`: the tie survives the source erasure of a
heap object (`KeepsErase`) and the free of a block that holds no source object (`KeepsFree`),
two of the laws the counted closure runs ask of every premise of `extra`; `MpzTied.of_heap_eq`:
the tie holds at every source state with the same heap.
`Input.CalleeEntryReady.closurePrimitivesRefineAt`: the primitive calls of the contract route, the
comparisons among them, refine over the module's contract function map under the counts at
headroom 0, the closure heap relation and the premises `MpzTied ghost entry :: extra`
(`CalleeEntryReady.countedPrimitivesRefineAt_of` at that invariant).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.NatCompareClight

variable {program : CheckedProgram} {runtime : Runtime.Interface} {c : NatComparison}
  {ids : Identifiers}

/--
**The `dec` wrapper of a comparison refines the source step under the closure heap relation and
a list of premises one of which ties the ghost.** For a slice of `c`, the adapted
`lean_is_scalar` and the contracts at `ghost`, and premises `extra` that survive target activity
that preserves every existing block (`preserves`) with a member that ties `ghost` at every memory
that preserves the blocks of a related memory (`tied`), a source step of `c.source` on `[va, vb]`
has a `ClightCallRunAt` of the Clight1 `dec` wrapper of `c` under
`EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory` and every premise
of `extra`.
-/
theorem closureCallRunAt
    (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (tied : ∃ premise ∈ extra, ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        premise allocation state memory → memory.PreservesExistingBlocks laterMemory →
          ghost.Ties allocation state.heap laterMemory)
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim c.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      program runtime projectionIds (clight1DecFunction objectPointer ids)
      resultTyped [va, vb] state finalState result := by
  obtain ⟨tie, tieMember, ties⟩ := tied
  refine clightCallRunAt slice isScalar contracts ?_ ?_ step typed
  · intro reserved allocation memory laterMemory relation held preservation
    exact ties relation (held.2 tie tieMember) preservation
  · intro reserved allocation laterAllocation memory laterMemory relation held extension
      preservation
    exact ⟨held.1.transport (fun _ _ lookup => relation.heapAddressBelow lookup) extension
        preservation,
      fun premise member =>
        preserves premise member relation extension preservation (held.2 premise member)⟩

/--
**The comparison calls refine under the closure heap relation and premises one of which ties the
ghost.** For slices of the selected comparisons over `idsOf`, a module `P` that declares no
source extern of a comparison (`undeclared`) and the premises of `closureCallRunAt`, the typed
calls of the modeled externs refine over `functions selected idsOf` under
`EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory` and every premise
of `extra` (`CallsRefineAt`).
-/
theorem closureCallsRefineAt {selected : NatComparison → Bool}
    {idsOf : NatComparison → Identifiers}
    (slices : ∀ c : NatComparison, selected c = true → c.Slice program (idsOf c))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (tied : ∃ premise ∈ extra, ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        premise allocation state memory → memory.PreservesExistingBlocks laterMemory →
          ghost.Ties allocation state.heap laterMemory)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ c : NatComparison, Source.canonical d.name ≠ c.source) :
    CallsRefineAt
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      program runtime projectionIds P (functions selected idsOf) Source.Model.prim :=
  callsRefineAt_of_runs
    (fun c chosen => closureCallRunAt (slices c chosen) isScalar contracts preserves tied)
    undeclared

/--
`closureCallRunAt` at the one premise `MpzTied ghost entry` of a ghost with the frame law
(`MpzGhost.Framed.keepsPreserveTarget`, `MpzTied.of_preservesExistingBlocks`).
-/
theorem closureCallRunAt_mpzTied
    (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} (framed : ghost.Framed)
    (contracts : ContractLayer.Includes runtime ghost) {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim c.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ [MpzTied ghost entry], premise allocation sourceState memory)
      program runtime projectionIds (clight1DecFunction objectPointer ids)
      resultTyped [va, vb] state finalState result :=
  closureCallRunAt slice isScalar contracts
    (fun premise member => by
      rw [List.mem_singleton] at member
      subst member
      exact framed.keepsPreserveTarget entry)
    ⟨_, List.mem_singleton_self _, fun _ _ _ _ _ relation tied preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation tied (BlockAllocation.Extends.refl _)
        preserved).2⟩
    step typed

/-- The tie of a ghost is an entry premise kept by the source erasure of a heap object with no
target write (`KeepsErase`): every object of the later heap is the object at its address in the
earlier heap, and the memory is the same. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.keepsErase (ghost : MpzGhost)
    (entry : BlockAllocation) : KeepsErase (MpzTied ghost entry) := by
  intro _ _ _ source _ address _ _ _ tied
  refine tied.of_readings (fun _ _ _ => rfl) (fun candidate found later => ⟨found, ?_, rfl⟩)
  by_cases same : candidate = address
  · subst same
    simp [CertiLean.Runtime.State.eraseObject] at later
  · simpa [CertiLean.Runtime.State.eraseObject,
      CertiLean.Runtime.Heap.erase_other _ _ _ same] using later

/-- The tie of a framed ghost is an entry premise kept by the free of a range of a block that holds
no object of the source heap (`KeepsFree`): the block of every object differs from the freed one,
so the free keeps the ghost's reading of it. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.keepsFree
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    KeepsFree (MpzTied ghost entry) := by
  intro _ _ _ _ _ _ _ _ _ _ avoids freedEquation tied
  exact tied.of_readings
    (fun _ _ lookup =>
      framed.agrees (Memory.State.free_agreesAt_of_ne (avoids lookup) freedEquation))
    (fun _ found lookup => ⟨found, lookup, rfl⟩)

/-- The tie reads the source state only through its heap: it holds at every state with the same
heap, the law `heaps` of the counted closure runs asks of every premise of `extra`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.MpzTied.of_heap_eq {ghost : MpzGhost}
    {entry allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (tied : MpzTied ghost entry allocation state memory)
    (heap_eq : later.heap = state.heap) : MpzTied ghost entry allocation later memory := by
  unfold MpzTied at tied ⊢
  rw [heap_eq]
  exact tied

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

namespace CertiLean.EndToEnd.Closing.Input

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {input : Input}

/--
**The contract primitives refine under the invariant of the counted closure runs.** For premises
`extra` that survive target activity that preserves every existing block (`preserves`) and a ghost
with the frame law (`framed`), the primitive calls of the contract route without `Int.ofNat`
(the comparisons of `NatComparison` among them) refine over
`input.contractFunctionsTied links selection false intIds` under `CountsReady 0`,
`EmbeddedClosureHeapRelation allocation.embedding code state.heap memory` and every premise of
`MpzTied ghost entry :: extra`: `CalleeEntryReady.countedPrimitivesRefineAt_of`, whose tie is that of
the head premise (`MpzTied.of_preservesExistingBlocks`) and whose preservation law carries the
closure heap relation by `EmbeddedClosureHeapRelation.transport` and each premise by its own law.
-/
theorem CalleeEntryReady.closurePrimitivesRefineAt (ready : input.CalleeEntryReady)
    (links : List (Lean.Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {code : Lean.Name → Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    CallsRefineAt (WithCounts 0 fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
          ∀ premise ∈ MpzTied ghost entry :: extra, premise allocation state memory)
      input.program (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
      (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call := by
  have keeps : ∀ premise ∈ MpzTied ghost entry :: extra, KeepsPreserveTarget premise :=
    List.forall_mem_cons.mpr ⟨framed.keepsPreserveTarget entry, preserves⟩
  exact ready.countedPrimitivesRefineAt_of links linked (isScalar.lift _)
    (ContractLayer.includes_extend _ _) sliced
    (fun _ _ _ _ _ relation held preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation (held.2 _ (List.Mem.head _))
        (BlockAllocation.Extends.refl _) preserved).2)
    (fun _ _ _ _ _ _ held relation extension preserved =>
      ⟨held.1.transport (fun _ _ lookup => relation.heapAddressBelow lookup) extension preserved,
        fun premise member => keeps premise member relation extension preserved
          (held.2 premise member)⟩)

end CertiLean.EndToEnd.Closing.Input
