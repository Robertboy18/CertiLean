/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Once.Initial
public import CertiLean.EndToEnd.Closing.Published
public import CertiLean.EndToEnd.Evaluation.Cached.Internal
public import CertiLean.Tactic.Certify.Cached.Graph
public import CertiLean.Tactic.Certify.Cached.Arrays

/-! # Publishing a replayed graph in a checked once cell -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open CertiLean.Runtime (State HeapObject)

variable {extended : Bool} {s : State} {a : BlockAllocation} {m : Memory.State}
  {input : Closing.Input} {r : input.ObjectColdRead} {i : Nat}

/-- The selected root denotes a persistent object, even in a sparse heap. -/
theorem Graph.persistent (ok : Graph.rooted extended s i = true) (lt : i < s.next) :
    ∃ o, s.heap i = some o ∧ o.header.references = .uncounted := by
  have valid := List.all_eq_true.mp (Graph.checked ok) i (List.mem_range.mpr lt)
  cases found : s.heap i with
  | none =>
    have enabled : extended = true := by simpa [Graph.slot, found] using valid
    simp [Graph.rooted, enabled, found] at ok
  | some o =>
    refine ⟨o, rfl, ?_⟩
    cases count : o.header.references <;> simp [found, Graph.slot, Graph.nodeWith, count] at valid ⊢

/-- Allocate the replayed heap above the caller's blocks. The caller can be
the actual initial memory of the checked program. -/
theorem Graph.place (ok : Graph.checkWith extended s = true) (below : s.HeapBelowNext)
    (initial : Memory.State) :
    ∃ a m, initial.PreservesExistingBlocks m ∧
      HeapHeld .all (fun _ => .int 0) True initial.validBlock a s m := by
  obtain ⟨a, m, _, kept, held⟩ :=
    Graph.construct (PlacedGraph.builder (fun _ => .int 0) .witness initial extended)
      ok s.next (Nat.le_refl _)
  have same : (Graph.first s s.next).heap = s.heap := by
    funext j
    by_cases h : j < s.next
    · simp [Graph.first, h]
    · simp only [Graph.first, ite_eq_right h]
      cases found : s.heap j with
      | none => rfl
      | some o => exact (h (below j o found)).elim
  refine ⟨a, m, kept, held.sourceNext_eq, held.targetNext_eq, ⟨below, ?_⟩,
    held.avoidsReserved, held.reservedValid, ?_⟩
  · intro j o found
    exact held.wellFormed.validObjects j o (by rwa [same])
  · intro j o found
    exact held.objects j o (by rwa [same])

/-- The persistence walk will read a zero count at the actual root block. -/
private theorem count_zero {res : Block → Prop}
    (held : HeapHeld .all (fun _ => .int 0) True res a s m)
    (ok : Graph.rooted extended s i = true) (lt : i < s.next) :
    m.load .int32 (a.embedding i) 0 = some (.int 0) := by
  obtain ⟨o, found, persistent⟩ := Graph.persistent ok lt
  obtain ⟨rc, load, encodes⟩ := (held.objects i o found).counts.1
  rw [persistent] at encodes
  change rc = 0 at encodes
  subst rc
  exact load

/-- A slot, state or lock store keeps all blocks of the replayed heap. -/
theorem kept_store {res : Block → Prop} {b : Block}
    {chunk : Clight.MemoryChunk} {off : Nat} {v : Value} {last : Memory.State}
    (held : HeapHeld .all (fun _ => .int 0) True res a s m)
    (reserved : res b) (store : m.store chunk b off v = some last) :
    HeapHeld .all (fun _ => .int 0) True res a s last := by
  refine held.step (.refl _) rfl held.sourceNext_eq
    ((Memory.State.nextBlock_store store).trans held.targetNext_eq) held.wellFormed ?_
  intro j o found
  have within : j < a.sourceNext := held.sourceNext_eq ▸ held.wellFormed.heapBelowNext j o found
  exact .inl ⟨found, Memory.State.store_agreesAt_of_ne
    (fun eq => held.avoidsReserved j within (eq ▸ reserved)) store⟩

/-- All warm callers with the given layout. The initializers need not run
inside the call. The caller can choose the entire embedding and other memory. -/
def ReadyWith (layout : BlockAllocation → State → Memory.State → Prop)
    (r : input.ObjectColdRead) (s : State) (i : Nat) (m : Memory.State) : Prop :=
  ∃ a slot cell, layout a s m ∧ i < a.sourceNext ∧
    (Global.ofProgram input.program.input).findSymbol r.slot = some slot ∧
    (Global.ofProgram input.program.input).findSymbol r.cell = some cell ∧
    m.validBlock slot ∧ m.validBlock cell ∧
    m.load .int32 cell 0 = some (.int 1) ∧
    m.load .int64 slot 0 = some (.pointer (a.embedding i) Offset.zero)

/-- A warm slot and the ordinary constructor, string and object-array
observations. This permits callers with no scalar-array evidence. -/
def Ready (r : input.ObjectColdRead) (s : State) (i : Nat) (m : Memory.State) : Prop :=
  ReadyWith Placed r s i m

/-- A placement and publication witness from the real global image. This
does not identify placement with execution of the generated C initializers. -/
def Published (r : input.ObjectColdRead) (s : State) (i : Nat) (released : Memory.State) : Prop :=
  ∃ initial a m slot cell stored published,
    Global.initialMemory input.program.input = some initial ∧
    initial.PreservesExistingBlocks m ∧
    HeapHeld .all (fun _ => .int 0) True initial.validBlock a s m ∧
    i < a.sourceNext ∧ slot ≠ cell ∧
    (Global.ofProgram input.program.input).findSymbol r.slot = some slot ∧
    (Global.ofProgram input.program.input).findSymbol r.cell = some cell ∧
    m.store .int64 slot 0 (.pointer (a.embedding i) Offset.zero) = some stored ∧
    MarkPersistentMemoryRun input.program.input [.pointer (a.embedding i) Offset.zero] stored []
      stored ∧
    stored.store .int32 cell 0 (.int 1) = some published ∧
    published.store .int32 cell 4 (.int 0) = some released

/-- The publication relation asks only for placement and actual stores. Their
effects imply the state and slot loads required by the warm reader. -/
theorem Published.arrays {released : Memory.State} (posted : Published r s i released) :
    ReadyWith ArraysPlaced r s i released := by
  obtain ⟨_, a, _, slot, cell, _, _, init, _, held, lt, diff, hs, hc,
    store, _, set, unlock⟩ := posted
  have vs := Global.initialMemory_findSymbol_validBlock
    input.programCertificate.definitionNamesNodup init hs
  have vc := Global.initialMemory_findSymbol_validBlock
    input.programCertificate.definitionNamesNodup init hc
  have last := kept_store (kept_store (kept_store held vs store) vc set) vc unlock
  refine ⟨a, slot, cell, ArraysPlaced.of_all last, lt, hs, hc,
    last.reservedValid _ vs, last.reservedValid _ vc, ?_, ?_⟩
  · rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0)
      unlock (by decide), Memory.State.load_store_same set]
    rfl
  · have rel : a.ValueRelation (.heap i) (.pointer (a.embedding i) Offset.zero) :=
      EmbeddedValueRelation.heap_iff.mpr ⟨lt, rfl⟩
    rw [← (Memory.State.store_agreesAt_of_ne diff unlock).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne diff set).load .int64 0,
      Memory.State.load_store_same store,
      OnceStatics.decode_encode_int64_of_object rel.representation trivial]

/-- A caller with a published heap satisfies the warm condition of every
ordinary getter, even one that never reads a scalar array. -/
theorem Published.ready {released : Memory.State} (posted : Published r s i released) :
    Ready r s i released := by
  obtain ⟨a, slot, cell, placed, rest⟩ := posted.arrays
  exact ⟨a, slot, cell, placed.objects, rest⟩

/-- Read the published object through the same slot and decode it in the final memory. -/
theorem Ready.total {label dest tmp : Clight.Ident} {skip : Bool}
    {A : Type} {d : Decoder A} {x : A}
    (warm : Ready r s i m) (getter : Getter r label dest tmp skip)
    (decoded : d.run (source s (.heap i)) = some x) (rt : Runtime.Interface) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (callsFrom input.program rt m)
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x) := by
  obtain ⟨a, slot, cell, placed, lt, hs, hc, vs, vc, ready, cached⟩ := warm
  exact getter.total rt hs hc vs vc ready cached fun _ kept =>
    Decoder.readback dispatcherIds placed (EmbeddedValueRelation.heap_iff.mpr ⟨lt, rfl⟩)
      decoded kept

/-- The warm scope is inhabited. Allocate the checked graph and perform the
slot, persistence, state and lock steps of once publication. -/
theorem publish (ok : Graph.rooted extended s i = true) (below : s.HeapBelowNext) (lt : i < s.next)
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(r.name, r.slot, r.cell)] (fun _ => .int64) = true)
    (claim : OnceCallRefines input.program ⟨[(r.name, r.slot, r.cell)], fun _ => .heap i⟩
      input.function input.declaration input.code) :
    ∃ m, Published r s i m := by
  obtain ⟨initial, init⟩ := input.initialMemory_exists
  obtain ⟨a, m, kept, held⟩ := Graph.place (Graph.checked ok) below initial
  let statics : OnceStatics := ⟨[(r.name, r.slot, r.cell)], fun _ => .heap i⟩
  have cold := (input.onceInitialWorld init).2 (statics := statics)
    (chunk := fun _ => .int64) a (fun _ _ => OnceStatics.chunkSize_slotChunk_le _) checked
  obtain ⟨slot, cell, hs, _, hc, _, unlocked, status⟩ :=
    cold (r.name, r.slot, r.cell) List.mem_cons_self
  rcases status with ⟨_, diff, _, ws, wc⟩ | ⟨_, _, impossible, _⟩
  · have vs := Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup init hs
    have vc := Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup init hc
    have keeps := kept.agrees slot vs
    have keepc := kept.agrees cell vc
    have within : i < a.sourceNext := held.sourceNext_eq ▸ lt
    have related : a.ValueRelation (.heap i) (.pointer (a.embedding i) Offset.zero) :=
      EmbeddedValueRelation.heap_iff.mpr ⟨within, rfl⟩
    obtain ⟨stored, published, released, store, mark, set, unlock, _, _⟩ :=
      claim.publishPersistentStores (held.relation dispatcherIds) held.reservedValid
        related trivial (held.avoidsReserved i within) (count_zero held ok lt)
        hs hc vs vc diff (by rw [← keeps.validAccess]; exact ws)
        (by rw [← keepc.validAccess]; exact wc)
        (by rw [← keepc.validAccess]; exact unlocked.2)
    exact ⟨released, initial, a, m, slot, cell, stored, published, init, kept, held,
      within, diff, hs, hc, store, mark, set, unlock⟩
  · cases impossible

end CertiLean.EndToEnd.Cached
