/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Cached.Memory
public import CertiLean.Tactic.Certify.Route.Object

/-! # Reading the represented graph at its actual root pointer -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open CertiLean.Runtime (State HeapObject Text)

/-- A getter inspects constructor fields, arrays and strings. The graph
does not need the writability or release invariants of an updating call. -/
def layout : RouteNeeds where
  drops := false
  closures := false
  tags := false
  scalars := true
  arrays := true

/-- Each source object has its representation at its assigned block. -/
abbrev Placed (a : BlockAllocation) (s : State) (m : Memory.State) : Prop :=
  AtBlocks (ObjectHeld layout (fun _ => .int 0) True) a s m

variable {a : BlockAllocation} {s : State} {m : Memory.State}
  {v : SourceValue} {cv : Value} {ids : ProjectionHeaderClight.Identifiers}

/-- Allocating and freeing the call frames keeps the graph in place. -/
theorem placed_later (holds : Placed a s m) {later : Memory.State}
    (kept : m.PreservesExistingBlocks later) : Placed a s later := by
  intro addr obj found
  have held := holds addr obj found
  exact held.transport (.refl a) rfl kept.frontierMonotone (kept.agrees _ held.valid)

/-- Reading an object field or an array element follows the same edge in
the two heaps. No condition on sharing between distinct paths is needed. -/
private theorem readEdge_of_child (ids : ProjectionHeaderClight.Identifiers)
    {b : Block} {o : HeapObject} {e : Edge}
    (held : ObjectHeld layout (fun _ => .int 0) True a o m b)
    (ok : child o e = some v) :
    ∃ w, readEdge ids m b e = some w ∧ a.ValueRelation v w := by
  cases e with
  | field i =>
    cases payload : o.payload <;> simp only [child, payload] at ok <;> try contradiction
    have obj := held.constructor ids _ _ _ payload
    obtain ⟨word, rel, load⟩ := obj.layout.objectFieldRead i v ok
    exact ⟨word, load, rel, obj.objectFieldsAllocated i v ok⟩
  | element i =>
    cases payload : o.payload <;> simp only [child, payload] at ok <;> try contradiction
    split at ok <;> try contradiction
    next lt =>
      obtain ⟨ws, block, words⟩ := (held.reads rfl).1 _ _ _ payload
      have within : i < ws.length := block.2.1.symm ▸ lt
      obtain ⟨short, rfl⟩ := List.getElem?_eq_some_iff.mp ok
      exact ⟨_, block.2.2.1 i within, words i short within⟩

/-- Successful source paths reach related words by Clight loads. -/
theorem walk_of_follow (ids : ProjectionHeaderClight.Identifiers)
    (placed : Placed a s m) (root : a.ValueRelation v cv)
    {p : Path} {field : SourceValue} (ok : follow s v p = some field) :
    ∃ value, walk ids m cv p = some value ∧ a.ValueRelation field value := by
  induction p generalizing field with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact ⟨cv, rfl, root⟩
  | cons e p ih =>
    rw [follow] at ok
    obtain ⟨word, prev, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨target, path, related⟩ := ih prev
    cases word with
    | heap addr =>
      change (s.heap addr).bind (fun obj => child obj e) = some field at next
      obtain ⟨obj, found, childAt⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
      obtain ⟨w, edge, holds⟩ := readEdge_of_child ids (placed addr obj found) childAt
      exact ⟨w, by simp [walk, path, edge], holds⟩
    | tagged | scalar => contradiction

/-- `lean_box` is reversible on the supported range of immediate naturals. -/
private theorem observe_tagged {n : Nat}
    (fits : n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64) :
    observe m (.long (taggedWord n)) .head = some (.tagged n) := by
  change n < 2 ^ 63 at fits
  have bound : 2 * n + 1 < UInt64.size := by unfold UInt64.size; omega
  simp only [observe, taggedWord, UInt64.toNat_ofNat_of_lt' bound]
  rw [ite_eq_left (by omega), show (2 * n + 1) / 2 = n by omega]

/-- Recover the tag, array length, string or scalar field from one block. -/
private theorem inspect_heap {addr : Nat} {r : Read} {piece : Piece}
    (placed : Placed a s m) (ok : inspect s (.heap addr) r = some piece) :
    observe m (.pointer (a.embedding addr) Offset.zero) r = some piece := by
  simp only [inspect] at ok
  obtain ⟨obj, found, read⟩ := Option.bind_eq_some_iff.mp ok
  have held := placed addr obj found
  cases r with
  | head =>
    cases payload : obj.payload <;> simp only [payload] at read <;> try contradiction
    obtain rfl := Option.some.inj read
    have ctor := (held.constructor dispatcherIds _ _ _ payload).layout
    have load := ctor.tagRead
    unfold Memory.dereference at load
    simp [observe, load, UInt32.toNat_ofNat_of_lt' ctor.tagFits]
  | size =>
    cases payload : obj.payload <;> simp only [payload] at read <;> try contradiction
    obtain rfl := Option.some.inj read
    obtain ⟨_, array, _⟩ := (held.reads rfl).1 _ _ _ payload
    obtain ⟨_, size, _, bound, fit⟩ := array.1
    have small := UInt64.toNat_ofNat_of_lt' (n := _) (show _ < UInt64.size from
      Nat.lt_of_le_of_lt bound (by unfold arrayDataOffset at fit; omega))
    simp [observe, size, small]
  | text =>
    cases payload : obj.payload <;> simp only [payload] at read <;> try contradiction
    obtain ⟨str, same, holds⟩ := ((held.reads rfl).2 trivial).1 _ _ _ _ payload
    rw [← same, Text.ofBytes?_stringRuntimeBytes] at read
    obtain rfl := Option.some.inj read
    simp [observe, stringAt_of_holds (str := str) holds, Text.of]
  | elements _ => cases obj.payload <;> contradiction
  | word count i =>
    cases payload : obj.payload <;> simp only [payload] at read <;> try contradiction
    next fields words bytes =>
      split at read <;> try contradiction
      next eq =>
        subst count
        obtain ⟨w, found, rfl⟩ := Option.map_eq_some_iff.mp read
        have load := (held.scalars rfl _ _ _ payload).usizeRead i w found
        simp at load
        simp [observe, load]
  | byte count i =>
    cases payload : obj.payload <;> simp only [payload] at read <;> try contradiction
    next fields words bytes =>
      split at read <;> try contradiction
      next eq =>
        subst count
        obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.mp read
        have load := (held.scalars rfl _ _ _ payload).scalarRead i b found
        simp at load
        simp [observe, load]
  | flag count =>
    cases payload : obj.payload <;> simp only [payload] at read <;> try contradiction
    next fields words bytes =>
      cases words <;> cases bytes <;> try contradiction
      next b rest =>
        change (if fields.length = count then boolean b.toNat else none) = _ at read
        split at read <;> try contradiction
        next eq =>
          subst count
          have load := (held.scalars rfl _ _ _ payload).scalarRead 0 b rfl
          simp at load
          simp [observe, load, read]

/-- Readback commutes with each successful source observation. -/
theorem observe_of_inspect {r : Read} {piece : Piece}
    (placed : Placed a s m) (related : a.ValueRelation v cv)
    (ok : inspect s v r = some piece) : observe m cv r = some piece := by
  cases v with
  | heap addr =>
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact inspect_heap placed ok
  | tagged n =>
    cases r <;> try contradiction
    simp only [inspect] at ok
    split at ok <;> try contradiction
    next fits =>
      obtain rfl := Option.some.inj ok
      rw [related.representation.target_unique (.tagged n fits)]
      exact observe_tagged fits
  | scalar => contradiction

/-- A single source decoding gives the same result on the returned word
in any memory preserving the caller's objects. -/
theorem Decoder.readback {A : Type} {d : Decoder A} {x : A}
    (ids : ProjectionHeaderClight.Identifiers)
    (placed : Placed a s m) (root : a.ValueRelation v cv)
    (decoded : d.run (source s v) = some x) {last : Memory.State}
    (kept : m.PreservesExistingBlocks last) :
    (d.result ids).holds last x cv := by
  apply d.keeps _ decoded
  intro p r piece read
  obtain ⟨field, path, ok⟩ := Option.bind_eq_some_iff.mp read
  have stable := placed_later placed kept
  obtain ⟨word, walk, rel⟩ := walk_of_follow ids stable root path
  exact Option.bind_eq_some_iff.mpr ⟨word, walk, observe_of_inspect stable rel ok⟩

end CertiLean.EndToEnd.Cached
