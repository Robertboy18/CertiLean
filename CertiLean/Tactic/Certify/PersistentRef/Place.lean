/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Graph
public import CertiLean.Tactic.Certify.LiveRoot.Graph

/-! # Writable reference slots during publication

A newly allocated cell has the representation of a counted container.
When its header becomes persistent, the payload at byte eight stays
writable. Publishing the pointer changes only a reserved block.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef

open Lean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

variable {start s : CertiLean.Runtime.State} {o : CertiLean.Runtime.HeapObject}
  {codes : Name → Value} {w : BlockAllocation} {m out : Memory.State}
  {need : RouteNeeds} {strings : Prop} {reserved : Block → Prop}

/-- Zeroing the count moves the full cell from the counted container
invariant to the explicit representation for persistent references. -/
theorem Slots.mark {a : SourceAddress} {n : Nat}
    (slots : Slots w s m) (held : HeapHeld need codes strings reserved w s m)
    (drops : need.drops = true) (cells : need.cells = true)
    (found : s.heap a = some o) (single : o.header.references = .singleThreaded n)
    (store : m.store .int32 (w.embedding a) 0 (.int 0) = some out) :
    Slots w (s.replaceObject a (o.withReferences .uncounted)) out := by
  intro b x lookup rc old full
  by_cases eq : b = a
  · subst b
    have same := Option.some.inj ((CertiLean.Runtime.Heap.insert_self ..).symm.trans lookup)
    subst x
    change o.payload = .ref (some old) at full
    have item := held.objects _ _ found
    have ctr := (item.released drops).2 ⟨n, by rw [single]; rfl⟩
    rw [full] at ctr
    exact store_count ctr (item.cells cells (by rw [single]; exact nofun) _ full) store
  · have was : s.heap b = some x :=
      (CertiLean.Runtime.Heap.insert_other _ _ _ _ eq).symm.trans lookup
    have same := (PreservesPersistent.share (replacement := o.withReferences .uncounted)
      held found single store).stable was rc
    exact represented.transport (.refl _) same (slots _ _ was) rc old full

/-- Placing the caller's whole graph preserves each prior reference and
adds the cells whose headers were made persistent during construction. -/
theorem Slots.place (slots : Slots w start m)
    (held : HeapHeld need codes strings reserved w start m)
    (drops : need.drops = true) (cells : need.cells = true)
    (graph : LiveRoot.Graph codes start s) :
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld need codes strings reserved later s memory ∧ Slots later s memory := by
  induction graph with
  | empty => exact ⟨_, _, .refl _, rfl, .refl _ _, held, slots⟩
  | more _ more ih =>
    obtain ⟨_, _, ext, same, kept, h, prior⟩ := ih
    obtain ⟨_, _, next, digits, preserve, after, stable, _⟩ := more.realizeKeeping h
    exact ⟨_, _, ext.trans next, digits.trans same, kept.trans preserve, after,
      prior.extend h next stable (earlier more)⟩
  | uncounted _ found single ih =>
    obtain ⟨_, _, ext, same, kept, h, prior⟩ := ih
    obtain ⟨_, store, preserve, after, _⟩ := h.makePersistent found single
    exact ⟨_, _, ext, same, kept.trans preserve, after,
      prior.mark h drops cells found single store⟩

/-- A change confined to reserved blocks cannot alter any reference. -/
theorem Slots.frame (slots : Slots w s m)
    (held : HeapHeld need codes strings reserved w s m)
    (kept : ∀ b, m.validBlock b → ¬ reserved b → m.AgreesAt out b) : Slots w s out := by
  refine AtBlocks.ofAgreesAt represented.transport slots rfl fun a o found =>
    kept _ (held.objects a o found).valid ?_
  exact held.avoidsReserved _ (held.sourceNext_eq ▸ held.wellFormed.heapBelowNext _ _ found)

end CertiLean.Tactic.Certify.PersistentRef
