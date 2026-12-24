/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Route.Bytes

/-! # Counted writes of byte arrays -/

namespace CertiLean.Tactic.Certify.ByteWrite

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (HeapObject State Address)
open CertiLean.Source.Model.ByteWriteOp (buffer)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {base a later : BlockAllocation} {s final : State} {m out : Memory.State}

/-- Combine the actual count with the two parts of the payload invariant.
A zero count requires no write or release permission. -/
theorem layout (reads : need.bytes = true) (writes : need.byteWrites = true)
    (held : WithCounts 0 (RouteTie need code strings ghost base) a s m) :
    Tied ghost base a s m := by
  refine ⟨held.2.byteArrays reads, ?_⟩
  intro addr obj found n c xs _ payload
  obtain ⟨rc, count, enc⟩ := (held.1 addr obj found).1
  obtain ⟨tag, cap, fits⟩ := held.2.byteSpace writes _ _ found nofun n c xs payload
  have owner (nz : rc ≠ 0) : ByteOwner m (a.embedding addr) c :=
    held.2.byteOwner writes _ _ found (fun _ persistent => nz (by rwa [persistent] at enc))
      n c xs payload
  exact ⟨rc, enc, count, tag, cap, fits, fun h => (owner h).allocation,
    fun h => (owner h).free, fun h => (owner h).write⟩

/-- With `drops` enabled, `Released` excludes multi-threaded counts. With it disabled,
copying a buffer can leave a multi-threaded survivor, for example at −1 after a push at −2. -/
private theorem allowed {obj : HeapObject} (held : obj.Released true true true true true) :
    obj.header.references = .uncounted ∨ obj.header.references.SingleOrStuck :=
  held.imp_right fun h => h.imp_right fun ⟨k, single, _⟩ => ⟨k, single⟩

/-- The representation of a surviving destination supplies every part of the tie
at that address. A counted survivor keeps the permissions of its original allocation. -/
private theorem fresh {addr : Address} {obj : HeapObject} {n c : Nat} {xs : List UInt8}
    (valid : final.WellFormed RuntimeLimits.lean64) (tie : Tied ghost base later final out)
    (found : final.heap addr = some obj) (mark : obj.header.other = 1)
    (payload : obj.payload = .scalarArray 1 n c xs)
    (released : need.drops = true →
      obj.header.references = .uncounted ∨ obj.header.references.SingleOrStuck) :
    RouteTie.Fresh need code strings ghost later obj out (later.embedding addr) := by
  obtain ⟨rc, enc, buf⟩ := tie.2 found mark payload
  have ok := valid.validObjects _ _ found
  rw [HeapObject.Valid, payload] at ok
  obtain ⟨h, p⟩ := obj
  dsimp only at payload
  subst p
  exact freshBuffer ok.2.1 enc buf (tie.1 _ _ found _ _ _ rfl) released

/-- Erase the destination before transporting the untouched heap. Reinsert a survivor
using its final representation and, on a copy, also insert the newly allocated buffer. -/
theorem EditFrame.route {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    (frame : EditFrame a s final m out) (framed : ghost.Framed)
    (rel : AllocationStateRelation ids reserved a s m) (ext : a.Extends later)
    (frontier : m.nextBlock.toNat ≤ out.nextBlock.toNat)
    (valid : final.WellFormed RuntimeLimits.lean64)
    (held : RouteTie need code strings ghost base a s m) (tie : Tied ghost base later final out) :
    RouteTie need code strings ghost base later final out := by
  obtain ⟨dst, o, found, mark, changed, same⟩ := frame
  have erased : RouteTie need code strings ghost base later (s.eraseObject dst) out :=
    RouteTie.keepsJump framed (rel.eraseObject dst) rfl ext frontier (fun _ _ live =>
      have ⟨apart, old⟩ := State.eraseObject_heap_some live
      same _ _ old apart) (RouteTie.keepsErase framed rel found held)
  have restore {obj : HeapObject}
      (ready : RouteTie.Fresh need code strings ghost later obj out (later.embedding dst)) :
      RouteTie need code strings ghost base later (s.replaceObject dst obj) out :=
    RouteTie.keepsInsert false (funext fun addr => by
      by_cases eq : addr = dst <;>
        simp [State.replaceObject, State.eraseObject, CertiLean.Runtime.Heap.insert,
          CertiLean.Runtime.Heap.erase, eq]) ready erased
  cases changed with
  | reuse cap zs =>
    apply restore
    apply fresh valid tie (CertiLean.Runtime.Heap.insert_self ..) mark rfl
    exact fun on => allowed (obj := o) ((held.released on).1 _ _ found)
  | @move kept cap zs bytes drop =>
    obtain ⟨_, _, _, payload⟩ := bytes
    refine RouteTie.keepsInsert false (state := kept) (address := kept.next)
      (object := buffer cap zs) rfl (fresh valid tie (State.allocate_lookup ..) rfl rfl
        (fun _ => .inr (.inr ⟨1, rfl⟩))) ?_
    have leaf : o.payload.synchronousChildren? = some [] := by rw [payload]; rfl
    have apart : dst ≠ kept.next := by
      rw [drop.preserves_next]
      exact Nat.ne_of_lt (rel.sourceWellFormed.heapBelowNext _ _ found)
    have old := drop.leaf_state found leaf
    split at old
    · rwa [old]
    · next rc dec =>
      have live : (kept.allocate (buffer cap zs)).1.heap dst = some (o.withReferences rc) := by
        rw [State.allocate_preserves_lookup _ _ _ apart, old]
        exact CertiLean.Runtime.Heap.insert_self ..
      rw [old]
      apply restore
      apply fresh valid tie live mark payload
      intro on
      rcases ((held.released on).1 _ _ found).decrementNonfinal dec with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact allowed h
      · exact .inl rfl

/-- The write invariant carries both ownership counts and all the other enabled parts. -/
theorem routeRule (framed : ghost.Framed) (reads : need.bytes = true)
    (writes : need.byteWrites = true) :
    EditRule ghost base (WithCounts 0 (RouteTie need code strings ghost base)) where
  tied := layout reads writes
  keeps rel ext frontier valid frame held tie :=
    ⟨frame.afterCopy.counts rel ext held.1 tie,
      frame.route framed rel ext frontier valid held.2 tie⟩
  empty := keepsBuffer framed

/-- Allocation and read calls require only their original contracts. -/
theorem routeSubset : ∀ ⦃e⦄, e ∈ routeEntries → e ∈ entries := by
  intro e member
  rcases List.mem_cons.mp member with rfl | member
  · exact entry_mem .empty
  rcases List.mem_cons.mp member with rfl | member
  · exact entry_mem .getBang
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp member
  exact entry_mem (.read op)

end CertiLean.Tactic.Certify.ByteWrite
