/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellPublication.Fresh
public import CertiLean.EndToEnd.Closing.Route.IOPublication
public import CertiLean.Tactic.Certify.Route.Arrays
public import CertiLean.Simulation.Concrete.Main.Result

/-! # Installing a fresh reference returned in an IO result

An unshared success result holds the reference, whose child is a fresh
constructor with tagged fields. The slot receives the reference. The walk
clears the reference count and then visits the child before the release
of the IO wrapper. This is an explicit memory effect, separate from the
generated-main rule for scalar arguments.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean CertiLean.Runtime
open CertiLean.Source.Model
open CellPublication

/-- A freshly allocated, single-owner constructor whose object fields
are tagged. A random generator has two such fields. -/
def record (tag : Nat) (xs : List Nat) : HeapObject :=
  ⟨⟨.singleThreaded 1, tag, xs.length⟩, .constructor (xs.map Value.tagged) [] []⟩

/-- An unshared successful IO result containing the new reference. -/
def success (a : Address) : HeapObject :=
  ⟨⟨.singleThreaded 1, 0, 1⟩, .constructor [.heap a] [] []⟩

/-- The shape at return, including the allocation order. The result
may be a reused wrapper older than both fresh objects. -/
structure Returned (s : State) (r a b : Address) (tag : Nat) (xs : List Nat) : Prop where
  wrapper : s.heap r = some (success a)
  root : s.heap a = some (CellKind.ref.object (.heap b))
  child : s.heap b = some (record tag xs)
  older : r < b
  next : b + 1 = a
  last : a + 1 = s.next

/-- The two objects after marking. -/
def marked (s : State) (a b : Address) (tag : Nat) (xs : List Nat) : State :=
  (freeze s a .ref (.heap b)).replaceObject b ((record tag xs).withReferences .uncounted)

variable {s : State} {r a b : Address} {tag : Nat} {xs : List Nat}

/-- Tagged fields leave the heap unchanged, in any stack order. -/
private theorem visitTags (xs : List Nat) (s : State) :
    MarkPersistentRun (xs.map Value.tagged) s [] s := by
  induction xs with
  | nil => exact .refl ..
  | cons n xs ih => exact .tail (.tagged ..) ih

/-- The object immediately preceding the reference is the fresh child
also immediately after the reference's count store. -/
theorem Returned.after_root (shape : Returned s r a b tag xs) :
    (freeze s a .ref (.heap b)).heap b = some (record tag xs) := by
  have diff : b ≠ a := Nat.ne_of_lt (shape.next ▸ Nat.lt_succ_self b)
  simpa [freeze, State.replaceObject, Heap.insert, diff] using shape.child

/-- Once the root is cleared the ordinary walk can mark its child. -/
theorem Returned.visit (shape : Returned s r a b tag xs) :
    MarkPersistent (.heap b) (freeze s a .ref (.heap b)) (marked s a b tag xs) := by
  refine .tail (.mark (children := xs.map Value.tagged) shape.after_root (by simp [record]) rfl) ?_
  rw [List.append_nil, ← List.map_reverse]
  exact visitTags ..

/-- Releasing the unshared result visits the now persistent reference
and frees only the wrapper. -/
theorem Returned.release (shape : Returned s r a b tag xs) :
    SynchronousRelease [.heap r] (marked s a b tag xs) []
      ((marked s a b tag xs).eraseObject r) := by
  have prior := shape.older
  have order : b < a := shape.next ▸ Nat.lt_succ_self b
  have ra : r ≠ a := Nat.ne_of_lt (Nat.lt_trans prior order)
  have rb : r ≠ b := Nat.ne_of_lt prior
  have ab : a ≠ b := (Nat.ne_of_lt order).symm
  have wrapper : (marked s a b tag xs).heap r = some (success a) := by
    simpa [marked, freeze, State.replaceObject, Heap.insert, ra, rb] using shape.wrapper
  refine .tail (.final (children := [.heap a]) wrapper .singleThreaded rfl) ?_
  have root : ((marked s a b tag xs).eraseObject r).heap a =
      some ((CellKind.ref.object (.heap b)).withReferences .uncounted) := by
    simp [marked, freeze, State.eraseObject, Heap.erase, State.replaceObject,
      Heap.insert, Ne.symm ra, ab]
  exact .tail (.uncounted root rfl) (.refl ..)

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

variable {ids : ProjectionHeaderClight.Identifiers} {reserve : Block → Prop}
  {need : RouteConfig} {codes : Name → Concrete.Value} {strings : Prop} {ghost : MpzGhost}
  {entry start w : BlockAllocation} {m : Memory.State} {input : Clight.ProgramInput}

/-- The actual tag and pointer reads of the emitted guard and payload
projection follow from the constructor invariant at the wrapper. -/
theorem Returned.read (shape : Returned s r a b tag xs)
    (held : AllocationStateRelation ids reserve w s m) :
    GeneratedMain.Representation.Result ids (.pointer (w.embedding r) Offset.zero) m
      (.ok (.pointer (w.embedding a) Offset.zero)) := by
  have layout := (held.constructors r _ [.heap a] [] [] shape.wrapper rfl).layout
  obtain ⟨word, related, read⟩ := layout.objectFieldRead 0 (.heap a) rfl
  obtain rfl := ValueRelation.heap_iff.mp related
  exact ⟨_, _, rfl, layout.validBlock, layout.tagRead, read,
    related.canonicalFor_objectPointer trivial ids.objectType Clight.noAttr⟩

/-- If the root's ordinary walk has no heap-valued children, no other
heap address can occur in its reachability relation. -/
private theorem only_root {o : HeapObject} {y : Address}
    (lookup : s.heap a = some o)
    (leaf : ∀ children, o.payload.persistentChildren? = some children →
      ∀ b, CertiLean.Runtime.Value.heap b ∉ children)
    (reached : MarkReach s.heap [.heap a] y) : y = a := by
  induction reached with
  | root inside => exact CertiLean.Runtime.Value.heap.inj (List.mem_singleton.mp inside)
  | child _ read pushed member same =>
    subst same
    cases lookup.symm.trans read
    exact (leaf _ pushed _ member).elim

/-- A leaf outside the reserved global blocks can be marked. -/
private theorem flatReady {o : HeapObject}
    (held : AllocationStateRelation ids reserve w s m)
    (grown : start.Extends w)
    (fresh : start.sourceNext ≤ a)
    (globals : ∀ id block, (Global.ofProgram input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (lookup : s.heap a = some o) (permitted : need.Marks o.payload)
    (leaf : ∀ children, o.payload.persistentChildren? = some children →
      ∀ b, CertiLean.Runtime.Value.heap b ∉ children) :
    need.MarkReady input w [.heap a] s := by
  refine RouteNeeds.MarksFrom.markReady ?_ grown (fun _ _ => held.heapAddressBelow) globals
  intro y obj reached read _
  obtain rfl := only_root lookup leaf reached
  cases lookup.symm.trans read
  exact ⟨fresh, permitted⟩

/-- Clear the reference, visit the fresh child, and keep the world and
the contents of all reserved storage through both count stores. -/
theorem Returned.walk (shape : Returned s r a b tag xs)
    (frame : ghost.Framed) (drops : need.drops = true)
    (grown : start.Extends w)
    (fresh : start.sourceNext ≤ b)
    (globals : ∀ id block, (Global.ofProgram input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (held : TieHeld ids reserve 0 (RouteTie need codes strings ghost.headed entry) w s m) :
    ∃ n, MemoryMark input (.heap a) (.pointer (w.embedding a) Offset.zero) m n ∧
      TieHeld ids reserve 0 (RouteTie need codes strings ghost.headed entry) w (marked s a b tag xs) n ∧
      m.PreservesReservedBlocks reserve n := by
  have newer : start.sourceNext ≤ a := shape.next ▸ Nat.le_succ_of_le fresh
  have root := flatReady (need := need) held.relation grown newer globals shape.root trivial
    (fun _ eq => nomatch eq)
  have rel : w.ValueRelation (.heap a) (.pointer (w.embedding a) Offset.zero) :=
    EmbeddedValueRelation.heap_iff.mpr ⟨held.relation.heapAddressBelow shape.root, rfl⟩
  obtain ⟨n, child, related, cleared, next, kept⟩ :=
    CellPublication.clear (x := .heap b) frame drops held root rel (by decide : CellKind.ref ≠ .finished)
      trivial shape.root
  have ready := flatReady (need := need) next.relation grown fresh globals shape.after_root trivial (by
    intro children pushed c
    cases pushed
    simp)
  obtain ⟨last, steps, tied, preserved⟩ :=
    RouteTie.markPersistent frame next ready related shape.visit
  exact ⟨last, cleared last steps, tied, kept.trans preserved⟩

/-- The successful path's memory effects in statement order. The IO
result test and projection read the same result before the store. -/
def Stores (ids : ProjectionHeaderClight.Identifiers) (input : Clight.ProgramInput)
    (w : BlockAllocation) (r a : Address) (slot : Block) (m n : Memory.State) : Prop :=
  let word := Concrete.Value.pointer (w.embedding a) Offset.zero
  GeneratedMain.Representation.Result ids (.pointer (w.embedding r) Offset.zero) m (.ok word) ∧
    ∃ stored frozen,
      m.store .int64 slot 0 word = some stored ∧
      MemoryMark input (.heap a) word stored frozen ∧
      DecRefRuntimeLayer.Release frozen (w.embedding r) n

/-- Starting with a writable slot and a returned IO result, the concrete
guard, projection, store, persistent walk and wrapper release have the
stated effects. The pointer survives the release, and no other global
is disturbed. -/
theorem Returned.install {slot : Block} (shape : Returned s r a b tag xs)
    (frame : ghost.Framed) (drops : need.drops = true)
    (grown : start.Extends w)
    (fresh : start.sourceNext ≤ b)
    (globals : ∀ id block, (Global.ofProgram input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (inside : reserve slot)
    (writable : m.validAccess .int64 slot 0 .writable = true)
    (held : TieHeld ids reserve 0 (RouteTie need codes strings ghost.headed entry) w s m) :
    ∃ n, Stores ids input w r a slot m n ∧
      TieHeld ids reserve 0 (RouteTie need codes strings ghost.headed entry) w
        ((marked s a b tag xs).eraseObject r) n ∧
      n.load .int64 slot 0 = some (.pointer (w.embedding a) Offset.zero) ∧
      m.PreservesReservedBlocks (fun block => reserve block ∧ block ≠ slot) n := by
  let word := Concrete.Value.pointer (w.embedding a) Offset.zero
  obtain ⟨stored, store⟩ := m.store_exists_of_validAccess _ _ _ word writable
  have saved := held.storeReserved (RouteTie.step (projectionIds := ids) frame.headed).jump
    inside store
  obtain ⟨frozen, walk, next, keeps⟩ := shape.walk frame drops grown fresh globals saved
  obtain ⟨n, released, steps⟩ := (RouteTie.releasesObjects frame drops) next.relation
    ⟨next.counts, next.tied⟩ shape.release
  have kept := keeps.trans steps.frame
  refine ⟨n, ⟨shape.read held.relation, stored, frozen, store, walk, released⟩,
    ⟨steps.relation, steps.tied.1, steps.tied.2⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [← (kept.agrees slot inside).load, Memory.State.load_store_same store]
    exact congrArg some (OnceStatics.decode_encode_slotChunk (value := .heap a)
      (blocks := w.embedding.toBlock) (target := word) (ValueRelation.heap_iff.mpr rfl))
  · exact (Memory.State.nextBlock_store store) ▸ kept.frontierMonotone
  · intro block other
    exact (Memory.State.store_agreesAt_of_ne other.2 store).trans (kept.agrees block other.1)

end CertiLean.EndToEnd.IOPublication
