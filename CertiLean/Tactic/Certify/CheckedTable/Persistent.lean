/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Built.Graph

/-!
# The zero count store for a runtime root

This is a fact about heap representation at one object. Publication of
a closed term and any marks on its children remain separate obligations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- Store zero at the count of a single-threaded object. Its payload and
all reserved blocks survive, as do the storage facts of the scalar arrays. -/
theorem HeapHeld.makePersistent
    {need : RouteNeeds} {codes : Lean.Name → Value} {strings : Prop}
    {reserved : Block → Prop} {a : BlockAllocation} {s : CertiLean.Runtime.State}
    {m : Memory.State} {address : SourceAddress} {obj : CertiLean.Runtime.HeapObject}
    {before : Nat} (h : HeapHeld need codes strings reserved a s m)
    (found : s.heap address = some obj) (single : obj.header.references = .singleThreaded before) :
    ∃ later, m.store .int32 (a.embedding address) 0 (.int 0) = some later ∧
      Memory.State.PreservesReservedBlocks reserved m later ∧
      HeapHeld need codes strings reserved a
        (s.replaceObject address (obj.withReferences .uncounted)) later ∧
      ∀ {held counted}, ScalarFact held → PayloadPart held counted a s m →
        PayloadPart held counted a
          (s.replaceObject address (obj.withReferences .uncounted)) later := by
  obtain ⟨later, store⟩ := m.store_exists_of_validAccess .int32
    (a.embedding address) 0 (.int 0)
    ((h.objects address obj found).counts.2.2 (by rw [single]; exact nofun))
  have after := h.recount (references := .uncounted) (rc := 0) found
    (.inl rfl) rfl trivial store
  refine ⟨later, store, ⟨?_, ?_⟩, after, fun fact part =>
    PayloadPart.recount fact.reads part (h.relation dispatcherIds) found store
      fun _ => by rw [single]; exact nofun⟩
  · rw [h.targetNext_eq, after.targetNext_eq]
    exact Nat.le_refl _
  · intro b inside
    refine Memory.State.store_agreesAt_of_ne ?_ store
    intro eq
    exact h.avoidsReserved _ (h.sourceNext_eq ▸ h.wellFormed.heapBelowNext _ _ found)
      (eq ▸ inside)

end CertiLean.CompCert.V318.Concrete.Runtime
