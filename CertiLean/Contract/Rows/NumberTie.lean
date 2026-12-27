/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Number
public import CertiLean.Contract.ObjectTie
public import CertiLean.Contract.Rows.Nat.External
public import CertiLean.Simulation.Concrete.Heap.Counts

/-!
# Reference counts for consuming number operations

A program that can consume a number needs the count of its MPZ objects
to match the source. Borrowing operations need only the usual MPZ tie.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NumberExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime (HeapObject RefCount)

/-- The count is the source count, and a nonzero count can be updated. -/
def Count (rc : RefCount) (memory : Memory.State) (block : Block) : Prop :=
  ∃ word, DecRef.CountAt memory block Offset.zero word ∧ rc.Encodes word ∧
    (word ≠ 0 → memory.validAccess .int32 block 0 .writable = true)

/-- A count is unchanged when its block has the same contents and permissions. -/
theorem Count.agrees {rc : RefCount} {m m' : Memory.State} {b : Block}
    (count : Count rc m b) (same : m.AgreesAt m' b) : Count rc m' b := by
  obtain ⟨word, read, encoding, writable⟩ := count
  refine ⟨word, ?_, encoding, ?_⟩
  · unfold DecRef.CountAt at read ⊢
    rwa [← same.load]
  · rwa [← same.validAccess .int32 0 .writable]

/-- Only MPZ objects have their counts read on this route. -/
def Counts (consumes : Prop) (a : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  consumes → ∀ ⦃addr object i⦄, s.heap addr = some object → object.payload = .mpz i →
    Count object.header.references m (a.embedding addr)

/-- The MPZ tie, with count agreement when a consuming callee is defined. -/
def Tied (consumes : Prop) (ghost : MpzGhost) (entry a : BlockAllocation)
    (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  MpzTied ghost entry a s m ∧ Counts consumes a s m

variable {consumes : Prop} {ids : ProjectionHeaderClight.Identifiers}
  {ghost : MpzGhost} {entry a a' : BlockAllocation} {s : CertiLean.Runtime.State}
  {m m' : Memory.State} {reserved : Block → Prop}

/-- Counts already checked by a counted caller supply precisely the extra invariant. -/
theorem Counts.of_ready {room : Nat} (ready : CountsReady room a s m) :
    Counts consumes a s m := by
  intro _ addr object _ lookup _
  obtain ⟨⟨word, read, encoding⟩, _, writable⟩ := ready addr object lookup
  refine ⟨word, read, encoding, fun nonzero => writable ?_⟩
  intro persistent
  rw [persistent] at encoding
  exact nonzero encoding

/-- Local stores, freed local frames and constructor allocations preserve the
counts of all MPZ objects. A newly allocated constructor cannot be an MPZ. -/
theorem Counts.keeps (consumes : Prop) (ids : ProjectionHeaderClight.Identifiers) :
    TieKeeps ids (Counts consumes) := by
  let held (o : HeapObject) (m : Memory.State) (b : Block) :=
    consumes → ∀ ⦃i⦄, o.payload = .mpz i → Count o.header.references m b
  have view : Counts consumes = ObjectTie held := by
    funext a s m
    exact propext ⟨fun check _ _ found use _ payload => check use found payload,
      fun check use _ _ _ found payload => check found use payload⟩
  rw [view]
  apply ObjectTie.keeps
  · intro o m b out check same use i payload
    exact (check use payload).agrees same
  · intro info fields m b _ i payload
    cases payload

/-- The count requirement composes with the ghost's usual frame laws. -/
theorem Tied.keeps (consumes : Prop) (route : ghost.Route entry)
    (ids : ProjectionHeaderClight.Identifiers) :
    TieKeeps ids (Tied consumes ghost entry) :=
  (route.framed.keeps ids entry).and (Counts.keeps consumes ids)

/-- A fresh number carries a writable initial count of one. This is the
allocation rule for both natural and signed results. -/
theorem Tied.grows [ghost.Route entry] {object : HeapObject} {i : Int}
    (holding : object.payload = .mpz i)
    (initial : object.header.references = .singleThreaded 1)
    (relation : AllocationStateRelation ids reserved a s m)
    (tied : Tied consumes ghost entry a s m)
    (extension : a.Extends a') (laterNext : a'.sourceNext = a.sourceNext + 1)
    (preserved : m.PreservesExistingBlocks m')
    (reading : ghost.mpzOf m' (a'.embedding a.sourceNext) = some i)
    (count : DecRef.CountAt m' (a'.embedding a.sourceNext) Offset.zero 1)
    (writable : m'.validAccess .int32 (a'.embedding a.sourceNext) 0 .writable = true) :
    Tied consumes ghost entry a' (s.allocate object).1 m' := by
  refine ⟨NatArithRun.mpzTied_grows holding relation tied.1 extension laterNext preserved reading, ?_⟩
  intro use addr later j lookup payload
  by_cases fresh : addr = s.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    cases lookup
    rw [relation.sourceNext_eq, initial]
    exact ⟨1, count, ⟨by decide, rfl⟩, fun _ => writable⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ fresh] at lookup
    exact (Counts.keeps consumes ids).preserve tied.2 relation extension preserved use lookup payload

/-- The same invariant supplies the existing natural-number external proof. -/
theorem Tied.natural (consumes : Prop) [route : ghost.Route entry] :
    NatExternal.CallInvariant ids ghost entry (Tied consumes ghost entry) where
  tie := fun _ _ _ holds => holds.1
  keeps := fun _ _ _ _ _ _ rel tied ext preserved =>
    (Tied.keeps consumes route ids).preserve tied rel ext preserved
  grows := fun _ _ _ _ _ _ _ rel tied ext next preserved reading count writable =>
    Tied.grows rfl rfl rel tied ext next preserved reading count writable

end CertiLean.Tactic.Header.NumberExternal
