/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Header.NumberTie
import CertiLean.Runtime.Contract.Increment

/-!
# A runtime call that consumes one MPZ argument

The argument is a leaf. Dropping its last reference erases exactly one
object. A surviving argument gets the same encoded count in both models.
Every other object and every reserved block is unchanged.
-/

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime (HeapObject RefCount ReferenceDecrement)

variable {ghost : MpzGhost} {m m' : Memory.State} {block : Block}
  {s kept : CertiLean.Runtime.State} {addr : CertiLean.Runtime.Address}
  {object : HeapObject} {i : Int}

/-- Matching source and target counts suffice for the runtime's release rule. -/
theorem Count.ready {refs : RefCount} (count : Count refs m block) :
    Contract.CountReady m (.pointer block Offset.zero) :=
  let ⟨rc, read, _, writable⟩ := count
  ⟨_, rc, rfl, read, writable⟩

/-- If a released object survives, the encoded count is the new logical
count. Persistent and saturated objects can keep their original word. -/
private theorem surviving
    (lookup : s.heap addr = some object) (mpz : object.payload = .mpz i)
    (count : Count object.header.references m block)
    (drop : ReferenceDecrement (.heap addr) 1 true false none s kept)
    (released : Contract.Releases ghost m (.pointer block Offset.zero) m')
    {later : HeapObject} (live : kept.heap addr = some later) :
    Count later.header.references m' block ∧ ghost.mpzOf m' block = ghost.mpzOf m block := by
  obtain ⟨rc, read, encodes, writable⟩ := count
  obtain ⟨_, rc', eq, read', outcome⟩ := released
  cases eq
  obtain rfl := read.unique read'
  obtain ⟨next, word, step, encoded, rfl⟩ :=
    drop.leaf_survives lookup (by rw [mpz]; rfl) encodes live
  rw [step] at outcome
  obtain ⟨changed, same⟩ := outcome
  refine ⟨⟨word, ?_, encoded, ?_⟩, same block⟩
  · rcases changed with ⟨rfl, rfl⟩ | ⟨-, stored⟩
    · exact read
    · exact DecRef.CountAt.of_store stored
  · intro nonzero
    have ne : rc ≠ 0 := by
      intro zero
      rw [zero, CertiLean.Runtime.RcModel.decRef_zero] at step
      exact nonzero (Option.some.inj step).symm
    rcases changed with ⟨-, rfl⟩ | ⟨-, stored⟩
    · exact writable ne
    · rw [Memory.State.validAccess_store stored]
      exact writable ne

/-- A source decrement and a runtime release at the corresponding MPZ block
give the next allocation relation, the updated MPZ tie and the caller frame. -/
theorem Tied.release {consumes : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {entry a : BlockAllocation} {reserved : Block → Prop}
    (framed : ghost.Framed) (consume : consumes)
    (relation : AllocationStateRelation ids reserved a s m)
    (tied : Tied consumes ghost entry a s m)
    (lookup : s.heap addr = some object) (mpz : object.payload = .mpz i)
    (drop : ReferenceDecrement (.heap addr) 1 true false none s kept)
    (released : Contract.Releases ghost m (.pointer (a.embedding addr) Offset.zero) m') :
    AllocationStateRelation ids reserved a kept m' ∧ Tied consumes ghost entry a kept m' ∧
      m.PreservesReservedBlocks reserved m' := by
  have survivingHere := fun {later} (live : kept.heap addr = some later) =>
    surviving lookup mpz (tied.2 consume lookup mpz) drop released live
  have elsewhere : ∀ ⦃candidate later⦄, kept.heap candidate = some later → candidate ≠ addr →
      s.heap candidate = some later ∧ m.AgreesAt m' (a.embedding candidate) := by
    intro candidate later live ne
    have old : s.heap candidate = some later := by
      rwa [← drop.leaf_other lookup (by rw [mpz]; rfl) ne]
    exact ⟨old, released.agreesAt fun eq =>
      ne (a.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow lookup) eq)⟩
  refine ⟨?_, ⟨⟨tied.1.1, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨?_, released.nextBlock_eq.trans relation.targetNext_eq, ?_, relation.avoidsReserved, ?_⟩
    · cases drop with
      | genericHeap _ release => exact release.preserves_next.trans relation.sourceNext_eq
    · cases drop with
      | genericHeap _ release => exact release.preserves_wellFormed _ _ _ _ relation.sourceWellFormed
    · intro candidate later fields words bytes live ctor
      have ne : candidate ≠ addr := by
        intro eq
        subst candidate
        obtain ⟨before, old, same⟩ := drop.payloads live
        obtain rfl := Option.some.inj (lookup.symm.trans old)
        cases (mpz.symm.trans (same.trans ctor))
      obtain ⟨old, agree⟩ := elsewhere live ne
      exact (relation.constructors candidate later fields words bytes old ctor).ofAgreesAt
        released.nextBlock_eq agree
  · intro candidate later j below live payload
    obtain ⟨before, old, same⟩ := drop.payloads live
    rw [← tied.1.2 below old (same.trans payload)]
    by_cases here : candidate = addr
    · subst candidate
      exact (survivingHere live).2
    · exact framed.agrees (elsewhere live here).2
  · intro _ candidate later j live payload
    by_cases here : candidate = addr
    · subst candidate
      exact (survivingHere live).1
    · obtain ⟨old, agree⟩ := elsewhere live here
      exact (tied.2 consume old payload).agrees agree
  · refine ⟨by rw [released.nextBlock_eq]; exact Nat.le_refl _, ?_⟩
    intro block reservedBlock
    exact released.agreesAt fun eq => relation.heapBlock_not_reserved lookup (eq ▸ reservedBlock)

end CertiLean.Tactic.Header.NumberExternal
