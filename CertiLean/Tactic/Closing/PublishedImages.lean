/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.Cold
public import CertiLean.EndToEnd.Closing.Once.Initial
public import CertiLean.EndToEnd.Closing.StoredReader
public import CertiLean.Simulation.Claim.ImageList
public import CertiLean.Simulation.Concrete.Heap.Boundary
public import CertiLean.Simulation.Concrete.Heap.Covered.Image
public import CertiLean.Source.Ownership.MarkTotal

/-! # Publishing constructor images in once cells

`HeapImage.markClosed` and `HeapImage.markStart` place a well-formed constructor image above a
memory, relate its root and give a persistence walk over it. `PublishedImages` states that for any
well-formed image and root, the slot store, the mark walk and the two cell stores give a memory
where the cell is warm and a postcondition holds. `OnceImageRuns` takes `OnceRunsAt` as the
postcondition and `OnceImageReturns` the return of a nullary reader. `OnceImageRuns.of_checked`
proves the first from an object type, `cellsDefinedCheck` and a `OnceCallRefines` claim for every
typed value, and `OnceImageRuns.getter` derives the second for a nullary body recognized by
`readsStored`. No initializer is shown to compute the image.
-/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant

/-- An image contains only constructors, so every child enumerated by the
persistence walk is one of the fields already checked by image placement. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.markClosed
    {image : HeapImage} (wf : image.WellFormed) : image.source.MarkClosed := by
  intro a o lookup counted
  obtain ⟨children, rule, present⟩ := HeapImage.source_childrenPresent wf a o lookup
  rcases image.source_cascadeHeap a o lookup with zero | ⟨_, _, _, _, _, payload⟩
  · exact (counted zero).elim
  · exact ⟨children, by rw [payload] at rule ⊢; exact rule, present⟩

/-- Place the constructor graph above an existing memory, preserving every
reserved block. The same setup works for eager globals and once cells. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.markStart
    {initial : Memory.State} {reserved : Block → Prop}
    (valid : ∀ b, reserved b → initial.validBlock b)
    {image : HeapImage} {root : ImageValue} (wf : image.WellFormed)
    (live : root.WellFormed image.length) :
    ∃ allocation state,
      MarkState dispatcherIds reserved allocation 0 image.source (image.target initial).1 ∧
      allocation.ValueRelation root.source (root.target (image.target initial).2) ∧
      CertiLean.Runtime.MarkPersistent root.source image.source state := by
  have rooted : PresentValue image.source root.source := by
    cases root with
    | tagged => trivial
    | ref => exact HeapImage.source_isSome live rfl
  obtain ⟨allocation, boundary, _, values, avoids⟩ :=
    HeapBoundary.of_heapImage dispatcherIds image wf initial (headroom := 0) (by decide)
  have relation : AllocationStateRelation dispatcherIds reserved allocation image.source (image.target initial).1 :=
    { boundary.relation with
      avoidsReserved := fun addr below mem => avoids addr below (valid _ mem) }
  have objects := HeapImage.sourceFrom_heap
    (P := fun o => ∃ fields us bytes, o.payload = .constructor fields us bytes)
    (fun _ _ => ⟨_, _, _, rfl⟩) image CertiLean.Runtime.State.empty
    (fun _ _ lookup => by cases lookup)
  have start := MarkState.of_constructors relation boundary.counts (fun a o h _ => objects a o h)
  obtain ⟨state, run⟩ := (HeapImage.markClosed wf).exists_mark
    relation.sourceWellFormed.heapBelowNext rooted
  exact ⟨allocation, state, start, values root live, run⟩

/-- The initial object is supplied as a constructor image, including all
its shared subobjects. This claim constructs a published world for any such
result. It makes no assertion that an initializer computes that particular image. -/
def PublishedImages (program : CheckedProgram) (name : Name) (slotIdent cellIdent : Clight.Ident)
    (post : SourceValue → (Block → Prop) → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∃ initial, Global.initialMemory program.input = some initial ∧
    ∀ (image : HeapImage) (root : ImageValue), image.WellFormed → root.WellFormed image.length →
      let reserved := fun b => ∃ id, (Global.ofProgram program.input).findSymbol id = some b
      let placed := (image.target initial).1
      let target := root.target (image.target initial).2
      ∃ allocation state slot cell stored marked published released,
        CertiLean.Runtime.MarkPersistent root.source image.source state ∧
        (Global.ofProgram program.input).findSymbol slotIdent = some slot ∧
        (Global.ofProgram program.input).findSymbol cellIdent = some cell ∧
        placed.store .int64 slot 0 target = some stored ∧
        MarkPersistentMemoryRun program.input [target] stored [] marked ∧
        marked.store .int32 cell 0 (.int 1) = some published ∧
        published.store .int32 cell 4 (.int 0) = some released ∧
        released.load .int64 slot 0 = some target ∧
        AllocationStateRelation dispatcherIds reserved allocation state released ∧
        allocation.ValueRelation root.source target ∧
        (∀ b, reserved b → released.validBlock b) ∧
        (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => root.source).Warm
          program.input reserved allocation released ∧
        post root.source reserved allocation state released

/-- Execute an arbitrary checked reader after the value of its cell is published. -/
def OnceImageRuns (program : CheckedProgram) (name : Name) (slotIdent cellIdent : Clight.Ident)
    (fn : Clight.Function) (decl : Decl .impure) (code : Code .impure) : Prop :=
  PublishedImages program name slotIdent cellIdent fun v =>
    OnceRunsAt program ⟨[(name, slotIdent, cellIdent)], fun _ => v⟩ fn decl code

/-- A nullary direct reader returns the root for every continuation. There is
no hypothesis about execution, arguments, casts, the heap or the cell. -/
def OnceImageReturns (program : CheckedProgram) (name : Name) (slotIdent cellIdent : Clight.Ident)
    (fn : Clight.Function) (decl : Decl .impure) : Prop :=
  PublishedImages program name slotIdent cellIdent fun v reserved allocation state memory =>
    ∀ caller locals temps k dst,
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved fn []
        caller locals temps k dst memory allocation (GeneratedValueType · decl.type) state v

/-- The slot and cell are fresh globals. Allocate the given image above the
global frontier, mark the complete graph, publish it and reuse the reader
certificate. Shared fields are allowed and no caller memory is assumed. -/
theorem OnceImageRuns.of_checked (input : Closing.Input)
    (name : Name) (type : Expr) (slotIdent cellIdent : Clight.Ident)
    (object : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(name, slotIdent, cellIdent)] (fun _ => .int64) = true)
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ [(name, type, slotIdent, cellIdent)], GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program ⟨[(name, slotIdent, cellIdent)], value⟩
        input.function input.declaration input.code) :
    OnceImageRuns input.program name slotIdent cellIdent input.function input.declaration
      input.code := by
  obtain ⟨initial, initialized⟩ := input.initialMemory_exists
  refine ⟨initial, initialized, ?_⟩
  intro image root wf live reserved placed target
  have valid : ∀ b, reserved b → initial.validBlock b :=
    fun _ ⟨_, symbol⟩ => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup initialized symbol
  obtain ⟨allocation, state, start, related, run⟩ := HeapImage.markStart valid wf live
  let statics : OnceStatics := ⟨[(name, slotIdent, cellIdent)], fun _ => root.source⟩
  have cold := (input.onceInitialWorld initialized).2 (statics := statics)
    (chunk := fun _ => .int64) allocation
    (fun _ _ => OnceStatics.chunkSize_slotChunk_le _) checked
  obtain ⟨slot, cell, hs, rs, hc, rc, unlocked, status⟩ :=
    cold (name, slotIdent, cellIdent) List.mem_cons_self
  rcases status with ⟨_, diff, _, ws, wc⟩ | ⟨_, _, impossible, _⟩
  · have isObject : CertiLean.Runtime.Value.IsObject root.source := by cases root <;> trivial
    change initial.validAccess (OnceStatics.slotChunk root.source) slot 0 .writable = true at ws
    rw [OnceStatics.slotChunk_of_isObject isObject] at ws
    have keeps := HeapImage.preservesExistingBlocks_target image initial
    have slotKeep := keeps.agrees slot (valid slot rs)
    have cellKeep := keeps.agrees cell (valid cell rc)
    obtain ⟨stored, marked, published, released, store, walk, publish, release, read, after, warm⟩ :=
      start.publish name (related) isObject (fun id _ found => ⟨id, found⟩)
        hs hc diff (by rw [← slotKeep.validAccess]; exact ws)
        (by rw [← cellKeep.validAccess]; exact wc)
        (by rw [← cellKeep.validAccess]; exact unlocked.2) run
    have typed : GeneratedValueType root.source type := by
      cases root with
      | tagged n => exact .tagged n _ object
      | ref i => exact .heap i _ object
    have reader := claim (fun _ => root.source) (by simpa using typed)
    have validAfter : ∀ b, reserved b → released.validBlock b := by
      intro b rb
      have next := after.relation.targetNext_eq.trans start.relation.targetNext_eq.symm
      unfold Memory.State.validBlock
      rw [next]
      exact keeps.validBlock (valid b rb)
    exact ⟨allocation, state, slot, cell, stored, marked, published, released,
      run, hs, hc, store, walk, publish, release, read, after.relation, related,
      validAfter, warm, reader.atWarm after.relation validAfter warm⟩
  · cases impossible

/-- Discharge the execution hypothesis of a published reader from its code
and signature. Marking the root supplies the persistent-read condition. -/
theorem OnceImageRuns.getter {program : CheckedProgram} {name : Name}
    {slot cell : Clight.Ident} {fn : Clight.Function} {decl : Decl .impure} {code : Code .impure}
    (run : OnceImageRuns program name slot cell fn decl code)
    (args : decl.params.toList = []) (params : fn.parameters = [])
    (ok : readsStored name code = true) :
    OnceImageReturns program name slot cell fn decl := by
  obtain ⟨initial, init, ready⟩ := run
  refine ⟨initial, init, ?_⟩
  intro image root wf live
  obtain ⟨a, s, sb, cb, stored, marked, published, released, mark, slotEq, cellEq, store, walk,
    publish, release, read, relation, related, valid, warm, proof⟩ := ready image root wf live
  exact ⟨a, s, sb, cb, stored, marked, published, released, mark, slotEq, cellEq, store, walk,
    publish, release, read, relation, related, valid, warm,
    proof.getter (name := name) (slot := slot) (cell := cell) List.mem_cons_self
      (CertiLean.Runtime.MarkPersistent.persistent mark) args params ok⟩

end CertiLean.EndToEnd
