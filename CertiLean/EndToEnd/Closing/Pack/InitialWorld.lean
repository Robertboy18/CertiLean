/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushWorld
public import CertiLean.EndToEnd.Certify.ArrayPersistent.StaticEmpty
public import CertiLean.EndToEnd.Closing.Pack.World

/-! Construct the initial source heap from the program's static globals. -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush

/-- Install one empty array view at its actual source address. Other
roots remain opaque. Pointer aliases see the same array view. -/
def view (empty a : SourceAddress) : CertiLean.Runtime.HeapObject :=
  if a = empty then (CertiLean.Source.Model.arrayObject 0 []).withReferences .uncounted
  else CertiLean.Runtime.HeapObject.groundString ""

/-- Both views use the persistent count. -/
theorem view_zero (empty a : SourceAddress) : (view empty a).header.references = .uncounted := by
  unfold view
  split <;> rfl

/-- The source model validates empty arrays and opaque tokens. -/
theorem view_valid (empty a : SourceAddress) : (view empty a).Valid CertiLean.RuntimeLimits.lean64 := by
  unfold view
  split
  · exact CertiLean.Runtime.HeapObject.withReferences_valid _ _
      (CertiLean.Source.Model.ArrayOp.arrayObject_valid (Nat.zero_le _)
        (by simp [CertiLean.Runtime.allObjectValues])) trivial
  · exact CertiLean.Runtime.HeapObject.groundString_valid _

/-- The pointers used in Clight for a list of emitted global names. -/
def ids (names : List (Name × String)) : Pointers :=
  names.map fun e => (e.1, LP64ClightContext.sourceIdentifier e.2)

/-- Load the initial world, with a checked empty array at the root `empty` when there is one.
No heap, array readback or caller-warm assumptions are needed. -/
theorem boot (input : Input) (names : List (Name × String)) (cells : Cells)
    (empty : Option (Name × String)) (fuel : Nat)
    (key : (empty.all fun e => names.contains e) = true)
    (read : input.groundReadCheck names = true)
    (apart : input.cellsApartCheck names cells = true)
    (checked : ∀ e ∈ names, (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel e.2).isSome = true)
    (valid : (empty.all fun e =>
      emptyPointer input.programCertificate.surfaceUnit.items e.2) = true) :
    ∃ address reserved initial w s,
      World input.program (ids names) cells address reserved initial w s initial ∧
      ∀ e ∈ empty, Image w s initial (address e.1) 0 [] := by
  obtain ⟨m, initialized, reserved, w, address, pool⟩ :=
    input.staticPool names cells fuel read apart checked
  -- Without an empty array, `view` is taken at the allocation bound and every root is opaque.
  let center := (empty.map fun e => address e.1).getD w.sourceNext
  let s := GroundStatics.initialSourceOf w.sourceNext (view center)
  -- The initial source heap has exactly the addresses below the allocation bound.
  have present : ∀ a o, s.heap a = some o → a < w.sourceNext ∧ o = view center a := by
    intro a o h
    by_cases below : a < w.sourceNext
    · exact ⟨below, Option.some.inj (h.symm.trans (GroundStatics.initialSourceOf_heap below))⟩
    · simp [s, GroundStatics.initialSourceOf, below] at h
  refine ⟨address, reserved, m, w, s, ⟨initialized, pool.placed, pool.reserve, ?_, pool.valid,
    ⟨?_, fun _ _ _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c mem p ptr
    obtain ⟨e, member, rfl⟩ := List.mem_map.mp ptr
    obtain ⟨diff, distinct⟩ := Input.of_cellsApartCheck apart c mem e member
    exact ⟨diff, (distinct _ (.inl rfl)).1, (distinct _ (.inr rfl)).1⟩
  · rintro b ⟨id, sym⟩
    exact Global.initialMemory_findSymbol_validBlock input.programCertificate.definitionNamesNodup
      initialized sym
  · apply AllocationStateRelation.ofInitialObjects pool.relation.avoidsReserved
      pool.relation.targetNext_eq.symm (fun _ _ => view_valid _ _)
    intro a _ _ _ _ eq
    unfold view at eq
    split at eq <;> cases eq
  · intro a o eq
    obtain ⟨below, rfl⟩ := present a o eq
    obtain ⟨rc, load, encoded⟩ := (pool.counts a (CertiLean.Runtime.HeapObject.groundString "")
      (GroundStatics.initialSource_heap (text := fun _ => "") below)).1
    rw [view_zero]
    exact ⟨⟨rc, load, encoded⟩, trivial, fun nz => (nz rfl).elim⟩
  · intro a o eq
    rw [(present a o eq).2, view_zero]
  · intro p h
    obtain ⟨_, _, _, below, _⟩ := pool.placed p h
    exact ⟨_, GroundStatics.initialSourceOf_heap below⟩
  · intro e mem
    have at_center : center = address e.1 := by
      simp only [center, Option.mem_def.mp mem, Option.map_some, Option.getD_some]
    have found : (e.1, LP64ClightContext.sourceIdentifier e.2) ∈ ids names :=
      List.mem_map_of_mem
        (f := fun e : Name × String => (e.1, LP64ClightContext.sourceIdentifier e.2))
        (List.contains_iff_mem.mp ((Option.all_eq_true _ _).mp key e mem))
    obtain ⟨_, sym, _, below, load⟩ := pool.placed _ found
    have arr := emptyPointer_readable input.programCertificate initialized
      ((Option.all_eq_true _ _).mp valid e mem) sym load
    refine ⟨?_, (fun _ h => nomatch h), [], arr, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    have eq : s.heap (address e.1) = some (view center (address e.1)) :=
      GroundStatics.initialSourceOf_heap (objects := view center) (address := address e.1) below
    rw [eq, at_center]
    simp only [view, ↓reduceIte]

end CertiLean.EndToEnd.Closing.Pack
