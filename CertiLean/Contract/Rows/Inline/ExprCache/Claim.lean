/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.ExprCache.Projection
public import CertiLean.Contract.Rows.Inline.ExprCache.Projection
public import CertiLean.Contract.Rows.Inline.ExprCache.Image
public import CertiLean.Contract.Rows.Inline.Step

/-!
# The header row for `Lean.Expr.data`

The computed field is part of the expression's representation. The row
proves the C read for every expression with that representation, at
every object address and with any trailing scalar bytes. A concrete
constructor heap for `bvar 0` witnesses that the premises hold together.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ExprCache

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC

/-- An expression with one object slot, the tagged natural 0. -/
def image : HeapImage :=
  [{ tag := 0, objectFields := [.tagged 0], scalarBytes := bytes (Lean.Expr.bvar 0).data }]

theorem image_valid : image.WellFormed := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, trivial⟩
  · intro v present
    obtain rfl := List.mem_singleton.mp present
    exact Nat.zero_lt_succ _
  · change 0 + 8 < CertiLean.RuntimeLimits.lean64.maxCtorScalarBytes
    decide

/-- The constructed image contains the expression with its computed field. -/
theorem image_rep : Represents.Is image.source (Lean.Expr.bvar 0) (.heap 0) := by
  refine ⟨0, _, [.tagged 0], [], rfl, rfl, rfl, rfl, ?_⟩
  rw [List.append_nil]
  rfl

/-- Non-vacuity does not require reducing the opaque hash of the expression. -/
theorem covered (sound : code.Sound) : Covers step tie code := by
  obtain ⟨p, present⟩ := Code.exists_in sound.names sound.placed
  obtain ⟨w, relation, held⟩ := HeapImage.exists_scalarHeap EndToEnd.dispatcherIds
    image_valid Memory.empty
  have allocated := relation.heapAddressBelow (address := 0)
    (object := (image.head (by decide)).sourceObject [.tagged 0]) rfl
  exact ⟨p, EndToEnd.dispatcherIds, Sample.ghost, Sample.allocation, _, w, _, [.heap 0],
    image.source, image.source, _, [.pointer (w.embedding 0) Offset.zero], present,
    inferInstance, ⟨.bvar 0, _, rfl, image_rep, rfl, rfl⟩, relation, scalar_iff.mpr held,
    fun _ no => no.elim, .cons (EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩) .nil,
    fun _ => .cons rfl .nil⟩

/-- Read the first word after the object slots of any represented expression. -/
@[inline_row Lean.Expr.data]
theorem refines : Refines (.of (.calls Lean.Expr.data) step within) tie code := by
  have sound : code.Sound := ⟨by decide +kernel, by decide +kernel, by simp [code]⟩
  refine refines_of_reads keeps (fun ⟨_, _, _, _, same, _⟩ => same) ?_
    sound.foreign (covered sound)
  rintro p rt ids ghost program _ _ _ s t result ⟨e, v, rfl, represented, rfl, rfl⟩
    reserved allocation mem values relation held related
  cases related with | cons arg tail =>
  cases tail
  exact ⟨_, project program relation held represented arg, .uint64 _, trivial⟩

end CertiLean.Tactic.Header.Inline.ExprCache
