/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Certify.StringCall
public import CertiLean.EndToEnd.Contract.PayloadHeaderDrops

/-! # Preserving string contents across reference counting and release -/

@[expose] public section

namespace CertiLean.Tactic.Certify.StringCall
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

/-- A source reference count change preserves the payload. The paired target
operation either writes the count word only or leaves memory unchanged. -/
private theorem StringTie.count {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {rc : CertiLean.Runtime.RefCount}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (effect : memory = later ∨ ∃ word, memory.store .int32 (allocation.embedding a) 0 word = some later) :
    StringTie allocation (state.replaceObject a (o.withReferences rc)) later := by
  apply tie.replace relation found
  · intro block different
    rcases effect with rfl | ⟨_, store⟩
    · exact Memory.State.AgreesAt.refl _ _
    · exact Memory.State.store_agreesAt_of_ne different store
  · intro size capacity length bytes payload
    obtain ⟨text, encoded, held⟩ := tie a o size capacity length bytes found payload
    refine ⟨text, encoded, ?_⟩
    rcases effect with rfl | ⟨_, store⟩
    · exact held
    · exact CertiLean.Source.Claim.stringRep_holds_store_count store held

/-- Freeing a block after erasing its object leaves every surviving string
intact. Distinct live addresses map to distinct blocks below the frontier. -/
theorem StringTie.keepsRelease : KeepsRelease StringTie := by
  intro ids reserved allocation source memory freed address object low high
    relation found released tie a o size capacity length bytes lookup payload
  obtain ⟨ne, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some lookup
  obtain ⟨text, encoded, held⟩ := tie a o size capacity length bytes old payload
  have different : allocation.embedding a ≠ allocation.embedding address :=
    fun eq => ne (allocation.embedding.injective_below
      (relation.heapAddressBelow old) (relation.heapAddressBelow found) eq)
  exact ⟨text, encoded, stringRep_holds_ofAgreesAt held
    (Memory.State.free_agreesAt_of_ne different released)⟩

/-- All counted steps preserve the representation of every live string.
A constructor write cannot introduce a new string at the updated address. -/
theorem StringTie.dropsKeeps (ids : ProjectionHeaderClight.Identifiers) :
    DropsKeeps ids StringTie := by
  refine ⟨StringTie.keeps ids, ?_, ?_, ?_, StringTie.keepsRelease,
    fun relation extension preserved tie => tie.preserveTarget relation preserved extension⟩
  · intro _ _ _ _ _ _ _ _ _ _ relation _ step effect tie
    cases step with
    | taggedChecked =>
      have same : _ = _ := effect
      subst same
      exact tie
    | heap found =>
      simp only [IncrementTarget] at effect
      obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
      · exact tie.count relation found (.inr ⟨_, stored⟩)
      · exact tie.count relation found (.inl rfl)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ relation found _ ctor _ store tie
    obtain ⟨_, _, _, payload⟩ := ctor
    exact tie.replace relation found (fun _ ne => Memory.State.store_agreesAt_of_ne ne store)
      fun _ _ _ _ string => by rw [payload] at string; contradiction
  · intro _ _ _ _ _ _ _ _ _ _ relation step effect tie
    cases step with
    | heap found _ =>
      obtain ⟨_, _, _, _, store⟩ := effect
      exact tie.count relation found (.inr ⟨_, store⟩)

/-- A counted string read needs both its bytes and the release header.
The combined invariant is preserved through every counted step. -/
theorem StringTie.withScalarHeaders (ids : ProjectionHeaderClight.Identifiers) :
    DropsKeeps ids (fun allocation source memory =>
      StringTie allocation source memory ∧
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory) :=
  (StringTie.dropsKeeps ids).and
    (PayloadHeaders.dropsKeeps ids fun _ _ _ _ => CertiLean.Runtime.Payload.ScalarOf.not_constructor)

end CertiLean.Tactic.Certify.StringCall
