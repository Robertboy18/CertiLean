/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Cells
public import CertiLean.EndToEnd.Closing.Route.CellPublication

/-!
# Publishing a freshly allocated thunk or reference

The ordinary persistent walk has no rule for a counted thunk or reference.
This separate relation checks a single fresh object in a sequential startup.
It visits the non-null child, using the ordinary walk there. It describes no
subsequent thunk evaluation, reference access or concurrent mutation.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellPublication

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model

/-- Replace just the reference count of the newly allocated cell. -/
def freeze (s : CertiLean.Runtime.State) (a : SourceAddress) (k : CellKind) (x : SourceValue) :=
  s.replaceObject a ((k.object x).withReferences .uncounted)

/-- A source publication. The additional rule covers a fresh, single-owner
cell with a child that is already persistent. -/
inductive Mark : SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop where
  | ordinary {v s t} (run : CertiLean.Runtime.MarkCell v s t) : Mark v s t
  | fresh {a s k x} (kind : k ≠ CellKind.finished) (object : x.IsObject)
      (lookup : s.heap a = some (k.object x)) (last : a + 1 = s.next)
      (fixed : s.Persistent x)
      (tail : CertiLean.Runtime.MarkPersistent x (freeze s a k x) (freeze s a k x)) :
      Mark (.heap a) s (freeze s a k x)

/-- Freezing the new header preserves persistence at every old address. -/
theorem freeze_preserves {s : CertiLean.Runtime.State} {v : SourceValue}
    (a : SourceAddress) (k : CellKind) (x : SourceValue) (old : s.Persistent v) :
    (freeze s a k x).Persistent v := by
  intro b equal
  obtain ⟨o, here, uncounted⟩ := old b equal
  by_cases same : b = a
  · subst b
    exact ⟨_, CertiLean.Runtime.Heap.insert_self .., rfl⟩
  · exact ⟨o, by simpa [freeze, CertiLean.Runtime.State.replaceObject,
      CertiLean.Runtime.Heap.insert, same] using here, uncounted⟩

/-- Publication keeps every earlier persistent object. -/
theorem Mark.preserves {v x : SourceValue} {s t : CertiLean.Runtime.State}
    (run : Mark v s t) (old : s.Persistent x) : t.Persistent x := by
  cases run with
  | ordinary h => exact h.preserves_persistent old
  | fresh => exact freeze_preserves _ _ _ old

/-- The ordinary walk visits the child and pops it without descending. -/
theorem visit {x : SourceValue} {s : CertiLean.Runtime.State}
    (obj : x.IsObject) (fixed : s.Persistent x) : CertiLean.Runtime.MarkPersistent x s s := by
  cases x with
  | scalar => contradiction
  | tagged => exact .tail (.tagged ..) (.refl ..)
  | heap a =>
    obtain ⟨_, read, count⟩ := fixed a rfl
    exact .tail (.persistent read count) (.refl ..)

/-- Actual allocations admit the new rule, independent of the prior state. -/
theorem Mark.of_make {s t : CertiLean.Runtime.State} {v : SourceValue}
    {k : CellKind} {vs : List SourceValue}
    (kind : k ≠ .finished) (step : RefOp.Step (.make k) vs s t v)
    (old : ∀ x, RefOp.Args k vs x → t.Persistent x) : ∃ later, Mark v t later := by
  obtain ⟨x, args, object, allocated⟩ := step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
  refine ⟨_, .fresh kind object (s.allocate_lookup _) rfl (old x args) ?_⟩
  exact visit object (freeze_preserves _ _ _ (old x args))

/-- Field reads at the tag and offsets of the pinned Lean 4.37 runtime.
A thunk pushes its closure at byte 16 and then its value at byte 8,
skipping nulls. A reference has one field at byte 8. -/
def Child (k : CellKind) (m n : Memory.State) (b : Block) (word : Value) : Prop :=
  SpecialHeader k.tag m b ∧ word ≠ .long 0 ∧
    match k with
    | .delayed => n.load .int64 b 16 = some word ∧ n.load .int64 b 8 = some (.long 0)
    | .forced => n.load .int64 b 16 = some (.long 0) ∧ n.load .int64 b 8 = some word
    | .ref => n.load .int64 b 8 = some word
    | .finished => False

/-- Memory effects of a separate startup walk, including the old walk
on the one non-null child. The extra step cannot mark a global block. -/
inductive MemoryMark (input : Clight.ProgramInput) :
    SourceValue → Value → Memory.State → Memory.State → Prop where
  | ordinary {v w m n} (steps : MarkCellMemory input v w m n) : MemoryMark input v w m n
  | fresh {a b m n t k word} (count : m.load .int32 b 0 = some (.int 1))
      (heap : ∀ id, (Global.ofProgram input).findSymbol id ≠ some b)
      (child : Child k m n b word) (store : m.store .int32 b 0 (.int 0) = some n)
      (rest : MarkPersistentMemoryRun input [word] n [] t) :
      MemoryMark input (.heap a) (.pointer b Offset.zero) m t

/-- The counted heap invariant supplies the child and both nullable
fields after the count store, including the unused field of a thunk. -/
theorem childAt {k : CellKind} {x : SourceValue} {w : BlockAllocation}
    {m n : Memory.State} {b : Block}
    (store : m.store .int32 b 0 (.int 0) = some n)
    (kind : k ≠ .finished) (object : x.IsObject)
    (fields : ContainerBlock w (k.object x).payload m b) :
    ∃ word, w.ValueRelation x word ∧ Child k m n b word := by
  have at8 : n.load .int64 b 8 = m.load .int64 b 8 :=
    Memory.State.load_store_other_same_block store (.inl (by decide))
  have at16 : n.load .int64 b 16 = m.load .int64 b 16 :=
    Memory.State.load_store_other_same_block store (.inl (by decide))
  cases k with
  | delayed =>
    obtain ⟨header, empty, word, rel, read⟩ := fields
    exact ⟨_, rel, header, rel.representation.ne_null object, at16.trans read, at8.trans empty⟩
  | forced =>
    obtain ⟨header, ⟨word, rel, read⟩, empty⟩ := fields
    exact ⟨_, rel, header, rel.representation.ne_null object, at16.trans empty, at8.trans read⟩
  | ref =>
    obtain ⟨header, word, rel, read⟩ := fields
    exact ⟨_, rel, header, rel.representation.ne_null object, at8.trans read⟩
  | finished => contradiction

variable {input : Clight.ProgramInput} {ids : ProjectionHeaderClight.Identifiers}
  {reserve : Block → Prop} {room : Nat} {need : RouteConfig} {codes : Name → Value}
  {strings : Prop} {ghost : MpzGhost} {entry w : BlockAllocation}
  {s t : CertiLean.Runtime.State} {m : Memory.State}

/-- The ordinary memory walk pops a related tagged or persistent child. -/
theorem pop {x : SourceValue} {word : Value}
    (held : TieHeld ids reserve room (RouteTie need codes strings ghost entry) w s m)
    (object : x.IsObject) (fixed : s.Persistent x) (rel : w.ValueRelation x word) :
    MarkPersistentMemoryRun input [word] m [] m := by
  cases x with
  | scalar => contradiction
  | tagged n =>
    cases rel.representation with
    | tagged _ fits =>
      refine .tail (.scalar ?_) (.refl ..)
      unfold taggedWord
      simp only [UInt64.toNat_ofNat']
      omega
  | heap a =>
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp rel
    obtain ⟨_, found, zero⟩ := fixed a rfl
    obtain ⟨⟨rc, read, encodes⟩, -⟩ := held.counts _ _ found
    rw [zero] at encodes
    obtain rfl : rc = 0 := encodes
    exact .tail (.persistent read) (.refl ..)

/-- Clear the root count and expose its child. The rest of the walk
can inspect an already persistent child or visit a new one. -/
theorem clear {a : SourceAddress} {k : CellKind} {x : SourceValue} {word : Value}
    (framed : ghost.Framed) (drops : need.drops = true)
    (held : TieHeld ids reserve room (RouteTie need codes strings ghost.headed entry) w s m)
    (ready : need.MarkReady input w [.heap a] s)
    (rel : w.ValueRelation (.heap a) word)
    (kind : k ≠ .finished) (object : x.IsObject) (found : s.heap a = some (k.object x)) :
    ∃ n child, w.ValueRelation x child ∧
      (∀ t, MarkPersistentMemoryRun input [child] n [] t → MemoryMark input (.heap a) word m t) ∧
      TieHeld ids reserve room (RouteTie need codes strings ghost.headed entry) w (freeze s a k x) n ∧
      m.PreservesReservedBlocks reserve n := by
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp rel
  have counted : (k.object x).header.references ≠ .uncounted := by simp [CellKind.object]
  obtain ⟨heap, _⟩ := ready (.root List.mem_cons_self) found counted
  obtain ⟨⟨rc, read, encodes⟩, _, writable⟩ := held.counts _ _ found
  change CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) rc at encodes
  obtain rfl : rc = 1 := Int32.toInt_inj.mp encodes.2
  obtain ⟨n, store⟩ := m.store_exists_of_validAccess _ _ _ (.int 0) (writable counted)
  obtain ⟨child, related, fields⟩ := childAt store kind object
    ((held.tied.released drops).2 _ _ found ⟨1, rfl⟩)
  have next := RouteTie.recount framed.headed held found (.inl rfl) (rc := 0) rfl trivial store
  refine ⟨n, child, related, fun _ => .fresh read heap fields store, next, ?_⟩
  refine ⟨?_, fun b inside => Memory.State.store_agreesAt_of_ne (fun same => ?_) store⟩
  · rw [Memory.State.nextBlock_store store]
    exact Nat.le_refl _
  · exact held.relation.heapBlock_not_reserved found (by rw [← same]; exact inside)

/-- A checked source publication has matching memory steps in the same
allocation, preserving the tie and every reserved block. -/
theorem walk {v : SourceValue} {word : Value}
    (framed : ghost.Framed) (drops : need.drops = true)
    (held : TieHeld ids reserve room (RouteTie need codes strings ghost.headed entry) w s m)
    (ready : need.MarkReady input w [v] s)
    (rel : w.ValueRelation v word) (run : Mark v s t) :
    ∃ n, MemoryMark input v word m n ∧
      TieHeld ids reserve room (RouteTie need codes strings ghost.headed entry) w t n ∧
      m.PreservesReservedBlocks reserve n := by
  cases run with
  | ordinary mark =>
    cases v with
    | scalar =>
      obtain rfl : t = s := mark
      exact ⟨m, .ordinary rfl, held, .refl _ _⟩
    | tagged | heap =>
      obtain ⟨n, steps, later, same⟩ := RouteTie.markPersistent framed held ready rel mark
      exact ⟨n, .ordinary steps, later, same⟩
  | @fresh a _ k x kind object found last fixed _ =>
    obtain ⟨n, child, related, marked, next, kept⟩ :=
      clear framed drops held ready rel kind object found
    exact ⟨n, marked _ (pop next object (freeze_preserves _ _ _ fixed) related), next, kept⟩

end CertiLean.EndToEnd.CellPublication
