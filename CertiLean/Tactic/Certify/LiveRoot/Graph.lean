/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Link
public import CertiLean.Tactic.Certify.CheckedTable.Persistent
public import CertiLean.Source.Claim.RefCall

/-!
# Caller-supplied object graphs for external pointer slots

A caller can bring an arbitrary graph of runtime objects, including
references and uncounted nodes. Changing the count of one node here is
a representation construction. It makes no assertion about what a
particular module initializer or recursive publication walk does.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (CellKind)
open CertiLean.Runtime (HeapObject)

/-- Start from the reader's own static heap. Ordinary allocations may
alternate with zero-count stores to individual objects in the caller graph. -/
inductive Graph (codes : Name → Value) (start : CertiLean.Runtime.State) :
    CertiLean.Runtime.State → Prop
  | empty : Graph codes start start
  | more {s t} (prior : Graph codes start s) (graph : HeapGraph.Extended codes s t) :
      Graph codes start t
  | uncounted {s a obj count} (prior : Graph codes start s)
      (found : s.heap a = some obj) (single : obj.header.references = .singleThreaded count) :
      Graph codes start (s.replaceObject a (obj.withReferences .uncounted))

variable {codes : Name → Value} {start s : CertiLean.Runtime.State} {w : BlockAllocation}
  {m : Memory.State} {reserved : Block → Prop} {layout : RouteNeeds} {strings : Prop}

/-- A reference may contain any previously constructed object or immediate. -/
theorem Graph.ref {v : SourceValue} (prior : Graph codes start s) (child : GraphValue s v) :
    Graph codes start (s.allocate (CellKind.ref.object v)).1 ∧
      GraphValue (s.allocate (CellKind.ref.object v)).1 (.heap s.next) := by
  have object : v.IsObject := by cases child <;> trivial
  refine ⟨.more prior (.ordinary .empty (.cell (children := [v]) .empty _
    (CellKind.ref.valid object) rfl rfl ?_)), .pointer (s.allocate_lookup _)⟩
  intro _ h
  cases List.mem_singleton.mp h
  exact child

/-- An imported reference with an uncounted header has a graph at the
same address. The operation that subsequently uses it must independently
satisfy the source semantics of that operation. -/
theorem Graph.uncountedRef {v : SourceValue} (prior : Graph codes start s)
    (child : GraphValue s v) :
    let obj := CellKind.ref.object v
    let next := (s.allocate obj).1.replaceObject s.next (obj.withReferences .uncounted)
    Graph codes start next ∧ next.Persistent (.heap s.next) := by
  refine ⟨.uncounted (prior.ref child).1 (s.allocate_lookup _) rfl, ?_⟩
  intro _ eq
  cases eq
  exact ⟨_, CertiLean.Runtime.Heap.insert_self .., rfl⟩

/-- Place every caller graph, keeping the reserved blocks of all tables
and the digit assignments of the original allocation. -/
theorem Graph.realize (graph : Graph codes start s)
    (held : HeapHeld layout codes strings reserved w start m) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld layout codes strings reserved later s memory := by
  induction graph with
  | empty => exact ⟨_, _, .refl _, rfl, .refl _ _, held⟩
  | more _ more ih =>
    obtain ⟨_, _, ext, same, kept, h⟩ := ih
    obtain ⟨_, _, next, digits, preserve, after, _⟩ := more.realize h
    exact ⟨_, _, ext.trans next, digits.trans same, kept.trans preserve, after⟩
  | uncounted _ found single ih =>
    obtain ⟨_, _, ext, same, kept, h⟩ := ih
    obtain ⟨_, _, preserve, after, _⟩ := h.makePersistent found single
    exact ⟨_, _, ext, same, kept.trans preserve, after⟩

/-- A change outside the heap preserves the held objects and their world. -/
theorem frame {later : Memory.State} (held : HeapHeld layout codes strings reserved w s m)
    (front : m.nextBlock = later.nextBlock)
    (kept : ∀ b, m.validBlock b → ¬ reserved b → m.AgreesAt later b) :
    HeapHeld layout codes strings reserved w s later := by
  refine held.step (.refl _) rfl held.sourceNext_eq (front.symm.trans held.targetNext_eq)
    held.wellFormed fun a o found => .inl ⟨found, kept _ (held.objects a o found).valid ?_⟩
  exact held.avoidsReserved _ (held.sourceNext_eq ▸ held.wellFormed.heapBelowNext _ _ found)

/-- A caller supplies a live object. The graph determines its concrete
pointer and the memory store to the external slot. -/
theorem install {slot : Block} {a : SourceAddress}
    (held : HeapHeld layout codes strings reserved w s m)
    (inside : reserved slot)
    (writable : m.validAccess .int64 slot 0 .writable = true)
    (root : s.Persistent (.heap a)) :
    ∃ later, m.store .int64 slot 0 (.pointer (w.embedding a) Offset.zero) = some later ∧
      later.load .int64 slot 0 = some (.pointer (w.embedding a) Offset.zero) ∧
      HeapHeld layout codes strings reserved w s later := by
  obtain ⟨_, found, _⟩ := root _ rfl
  obtain ⟨isObject, _, relation⟩ := (GraphValue.pointer found).word held
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp relation
  obtain ⟨_, store⟩ := m.store_exists_of_validAccess _ _ _
    (.pointer (w.embedding a) Offset.zero) writable
  refine ⟨_, store, ?_, frame held (Memory.State.nextBlock_store store).symm ?_⟩
  · rw [Memory.State.load_store_same store]
    exact congrArg some (OnceStatics.decode_encode_int64_of_object relation.representation isObject)
  · intro b _ outside
    exact Memory.State.store_agreesAt_of_ne (fun eq => outside (eq.symm ▸ inside)) store

end CertiLean.EndToEnd.LiveRoot
