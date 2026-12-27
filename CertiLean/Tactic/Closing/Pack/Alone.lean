/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.Sequence
public import CertiLean.Tactic.Closing.Pack.Path

/-! # Initializers that read no global

An initializer that reads no static and no cell runs the same way in every memory. `Alone` is its
run from any memory: one fresh object, with every existing block preserved. `Prefix.alone` makes
it a stage of any publication chain, at the runtime it was certified for and whatever the heap
already holds: the fresh object extends the world of the chain. `alone_replicate` gives `Alone`
from the array certificate of `Array.replicate n x` at a tagged `x`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

/-- `function`, with no argument, returns from every memory a pointer to one fresh block that
holds `object` with its count, and preserves every existing block. The representation of the
object depends on no other heap object. -/
def Alone (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (object : CertiLean.Runtime.HeapObject) : Prop :=
  let model := clightModel program runtime
  ∀ (memory : Memory.State) (caller : Clight.Function)
      (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
    ∃ (b : Block) (later : Memory.State) (traces : _),
      ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
        (.calling (.internal function) [] (.call (some dst) caller locals temps k) memory)
        traces (.executing caller .skip k locals (temps.set dst (.pointer b Offset.zero)) later) ∧
      memory.PreservesExistingBlocks later ∧
      memory.nextBlock.toNat ≤ b.toNat ∧ b.toNat < later.nextBlock.toNat ∧
      (∃ rc : Int32, DecRef.CountAt later b Offset.zero rc ∧
        object.header.references.Encodes rc) ∧
      later.validAccess .int32 b 0 .writable = true ∧
      ∀ allocation, Traversable allocation object later b

/-- A walk over tagged values changes nothing. -/
theorem markTagged {vs : List SourceValue} (tagged : ∀ v ∈ vs, ∃ n, v = .tagged n)
    (s : CertiLean.Runtime.State) : CertiLean.Runtime.MarkPersistentRun vs s [] s := by
  induction vs with
  | nil => exact .refl _ _
  | cons v vs ih =>
    obtain ⟨n, rfl⟩ := tagged v List.mem_cons_self
    exact .tail (.tagged _ _ _) (ih fun v h => tagged v (List.mem_cons_of_mem _ h))

variable {input : Input} {read : input.ObjectColdRead} {program : CheckedProgram}
  {ps globals : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat × Nat)}
  {path : Path}

/-- **The publication of the object of an initializer that reads no global**, after any stages
and at any runtime. The object is valid, counted, no constructor, and its fields are tagged. -/
theorem Prefix.alone {runtime : Concrete.Runtime.Interface}
    {object : CertiLean.Runtime.HeapObject} {fields : List SourceValue}
    (priorRun : Prefix program ps cs empty done globals arrays path)
    (same : input.program = program)
    (stage : Alone input.program runtime read.initFunction object)
    (good : object.Valid CertiLean.RuntimeLimits.lean64)
    (other : ∀ vs us bs, object.payload ≠ .constructor vs us bs)
    (fits : object.header.references.IncrementFits 0)
    (counted : object.header.references ≠ .uncounted)
    (children : object.payload.persistentChildren? = some fields)
    (tagged : ∀ v ∈ fields, ∃ n, v = .tagged n)
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (slot : read.entry ∈ cs)
    (fresh : apartCheck (done ++ entries globals) (read.name, read.slot, read.cell) = true) :
    Prefix program ps cs empty ((read.name, read.slot, read.cell) :: done) globals []
      (path.thenRun read runtime) := by
  subst same
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, -⟩
  obtain ⟨sb, cb, hs, hc, distinct, ws, wc, wl⟩ :=
    TaggedPublication.writable read initialized cells
  have slots := world.toWorld.slots slot
  have sr := slots.1 sb hs
  have cr := slots.2 cb hc
  intro caller locals temps k dst
  obtain ⟨b, later, traces, steps, existing, above, below, count, writable, walkable⟩ :=
    stage m caller locals temps k dst
  have notReserved : ¬ reserved b := fun h =>
    Nat.not_lt.mpr above (world.valid _ h)
  -- The fresh object extends the world of the chain.
  obtain ⟨next, ext, _, mapped, rel, pointer⟩ := world.relation.allocateFresh existing above below
    notReserved object good fun vs us bs => other vs us bs
  have atNew : next.embedding s.next = b := by rw [world.relation.sourceNext_eq, mapped]
  have onlyNew : ∀ a o, (s.allocate object).1.heap a = some o →
      o.header.references ≠ .uncounted → a = s.next ∧ o = object := by
    intro a o found nz
    by_cases new : a = s.next
    · subst a
      rw [CertiLean.Runtime.State.allocate_lookup] at found
      exact ⟨rfl, (Option.some.inj found).symm⟩
    · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ new] at found
      exact (nz (world.persistent _ _ found)).elim
  have start : MarkState dispatcherIds reserved next 0 (s.allocate object).1 later :=
    ⟨rel, world.counts.allocateAt world.relation ext existing (by rw [mapped]; exact count) fits
      (by rw [mapped]; exact writable), by
        intro a o found nz
        obtain ⟨rfl, rfl⟩ := onlyNew a o found nz
        rw [atNew]
        exact walkable next⟩
  have off : OffGlobals input.program.input next (s.allocate object).1 := by
    intro a o found nz id sym
    obtain ⟨rfl, rfl⟩ := onlyNew a o found nz
    rw [atNew] at sym
    exact Nat.not_lt.mpr above (world.access.valid _ ⟨id, sym⟩)
  have mark : CertiLean.Runtime.MarkPersistent (.heap s.next) (s.allocate object).1
      ((s.allocate object).1.replaceObject s.next (object.withReferences .uncounted)) :=
    .tail (.mark (CertiLean.Runtime.State.allocate_lookup s object) counted children)
      (by rw [List.append_nil]; exact markTagged (fun v h => tagged v (List.mem_reverse.mp h)) _)
  have frame : m.PreservesReservedBlocks reserved later :=
    ⟨existing.1, fun c rc => existing.2 c (world.valid c rc)⟩
  have slotPerm := world.access.permissions sb sr ⟨_, hs⟩
  have cellPerm := world.access.permissions cb cr ⟨_, hc⟩
  obtain ⟨stored, walked, published, released, store, walk, publish, release, loaded, ready, hot⟩ :=
    start.publishOffGlobals read.name (value := .heap s.next)
      pointer trivial off sr cr hs hc distinct
      (by rw [← (frame.agrees _ sr).validAccess, slotPerm]; exact ws)
      (by rw [← (frame.agrees _ cr).validAccess, cellPerm]; exact wc)
      (by rw [← (frame.agrees _ cr).validAccess, cellPerm]; exact wl) mark
  have persistent := CertiLean.Runtime.MarkPersistent.persistent mark
  have valid : ∀ c, reserved c → released.validBlock c := by
    intro c rc
    unfold Memory.State.validBlock
    rw [ready.relation.targetNext_eq, ← start.relation.targetNext_eq]
    exact frame.validBlock (world.valid c rc)
  have change := (Effect.of_stores store walk publish release).transition hs hc world.access ext
    frame (s := s) (fun a o h => markKeeps mark
      (by
        rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _
          (Nat.ne_of_lt (world.relation.sourceWellFormed.heapBelowNext a o h))]
        exact h)
      (world.persistent a o h)) existing.preservesReadOnlyBlocks
  refine ⟨_, later, traces, released, steps, ⟨sb, cb, stored, walked, published, hs, hc, store,
    walk, publish, release, loaded⟩, next, _, assign addr read.name s.next,
    world.advance slot change valid ready.relation ready.counts ?_,
    prior.advance change (fun p h => (world.separate _ slot p h).1) fresh persistent hot,
    fun _ h => nomatch h⟩
  intro a o found
  by_cases new : a = s.next
  · subst a
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, ↓reduceIte,
      Option.some.injEq] at found
    subst found
    rfl
  · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, new,
      ↓reduceIte] at found
    rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ new] at found
    exact world.persistent _ _ found

/-- `Array.replicate n x` at a tagged `x` returns one fresh array from every memory, by the array
certificate of the initializer run from an empty source heap. -/
theorem alone_replicate {init : Input} {n tag : Nat} (exec : Replicated.Literal init n tag)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (claim : CountedArrayModuleCallRefines init.program [init.declaration]
      init.function init.declaration init.code) (ghost : MpzGhost) :
    Alone init.program (arrayRuntime init.program ghost) init.function
      (Source.Model.arrayObject n (Replicated.elements n tag)) := by
  intro memory caller locals temps k dst
  obtain ⟨final, run, restored⟩ := exec
  have sim := claim ghost [] TaggedPublication.source (Source.Model.enter TaggedPublication.source)
    (.heap 0) final (by rw [empty]; exact .nil) (by rw [empty]; rfl) run
  rw [restored, empty] at sim
  obtain ⟨target, later, next, traces, steps, ext, frame, relation, ties, related, _⟩ :=
    sim (fun b => memory.validBlock b) (BlockAllocation.entry memory.nextBlock) memory []
      caller locals temps k dst
      (AllocationStateRelation.ofInitialSource (fun _ below => absurd below (Nat.not_lt_zero _))
        rfl _)
      (Replicated.initialTie init.program _ _) (fun _ h => h) .nil (by rw [noArgs]; exact .nil)
  have found : (Replicated.allocated n tag).heap 0 =
      some (Source.Model.arrayObject n (Replicated.elements n tag)) := rfl
  have bound := relation.heapAddressBelow found
  obtain ⟨values, array, slots⟩ := ties.1.1 0 _ _ _ _ found rfl
  obtain ⟨count, _, writable⟩ := ties.2 trivial 0 _ found
  cases related.representation
  refine ⟨next.embedding 0, later, traces, steps, ⟨frame.1, frame.2⟩, ?_, ?_, count,
    writable (by intro h; cases h), ?_⟩
  · exact ext.fresh (Nat.le_refl _) bound
  · rw [relation.targetNext_eq]
    exact next.embedding.maps_below bound
  · intro allocation
    refine .inr (.inl ⟨_, _, _, values, rfl, array, fun i he hv => ?_⟩)
    have eq : (Replicated.elements n tag)[i] = .tagged tag := List.getElem_replicate _
    have old := slots i he hv
    rw [eq] at old ⊢
    generalize values[i] = word at old ⊢
    obtain ⟨representation, _⟩ := old
    cases representation with
    | tagged _ fits => exact ⟨.tagged _ fits, trivial⟩

/-- What the kernel checks of the initializer `init` of the cell read by `read`, which returns
`Array.replicate n x` at the tagged value `tag` of `x`. -/
structure Replicates (input init : Input) (read : input.ObjectColdRead) (n tag : Nat) : Prop where
  same : init.program = input.program
  function : init.function = read.initFunction
  noParams : init.declaration.params.toList = []
  noArgs : init.function.parameters = []
  cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
    [(read.name, read.slot, read.cell)] (fun _ => .int64) = true
  exec : Replicated.Literal init n tag
  certified : CountedArrayModuleCallRefines init.program [init.declaration]
    init.function init.declaration init.code

/-- A replicated array of tagged elements is published at any point of a chain, for every
length, element and program. It ends the run of pushes. -/
theorem Prefix.replicate {init : Input} {n tag : Nat}
    (priorRun : Prefix program ps cs empty done globals arrays path)
    (same : input.program = program) (stage : Replicates input init read n tag)
    (slot : read.entry ∈ cs)
    (fresh : apartCheck (done ++ entries globals) (read.name, read.slot, read.cell) = true)
    (ghost : MpzGhost) :
    Prefix program ps cs empty ((read.name, read.slot, read.cell) :: done) globals []
      (path.thenRun read (arrayRuntime input.program ghost)) := by
  have alone := alone_replicate stage.exec stage.noParams stage.noArgs stage.certified ghost
  rw [stage.same, stage.function] at alone
  have tagged : ∀ v ∈ Replicated.elements n tag, ∃ k, v = .tagged k := fun _ h =>
    ⟨tag, List.eq_of_mem_replicate h⟩
  refine priorRun.alone same alone ?_ (fun _ _ _ h => by cases h)
    (show 1 + 0 < 2 ^ 31 by decide) (fun h => by cases h) rfl tagged stage.cells slot fresh
  refine Source.Model.ArrayOp.arrayObject_valid (Nat.le_of_eq List.length_replicate) ?_
  intro v h
  obtain ⟨_, rfl⟩ := tagged v h
  trivial

end CertiLean.EndToEnd.Closing.Pack
