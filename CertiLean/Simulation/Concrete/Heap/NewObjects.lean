/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Heap.NewObject

/-! # The new objects of one call

A C function allocates the objects of its answer in an order of its own, for example a parent before its
children. The heap of the model gets them one by one, children first. So the new addresses go to their
blocks all at once, and the objects then enter the heap at this world and at the memory after the call.

* `BlockAllocation.extendTo`: the world with the next addresses at the given new blocks, in any order.
* `PartialHeap`: the state while the objects enter the heap. `PartialHeap.start` is the state before the first one,
  `PartialHeap.insert` adds one object at its block, and `PartialHeap.finish` gives the relation of the states
  (`AllocationStateRelation`) once every new address has its object.

All results hold for every world, state, memory and tie with the laws `KeepsJumpUp` and `KeepsInsert`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace BlockAllocation

variable {w : BlockAllocation} {bs : List Block} {next : Block}

/-- **The world with the next addresses at the blocks `bs`**: the first new address at the first block, and
so on. The blocks are at or above the frontier of `w` and under the new frontier `next`, in any order, and no
two of them are equal. -/
def extendTo (w : BlockAllocation) (bs : List Block) (next : Block)
    (bound : w.targetNext.toNat ≤ next.toNat) (distinct : bs.Nodup)
    (new : ∀ b ∈ bs, w.targetNext.toNat ≤ b.toNat ∧ b.toNat < next.toNat) : BlockAllocation where
  sourceNext := w.sourceNext + bs.length
  targetNext := next
  digits := w.digits
  embedding :=
    have block {a : SourceAddress} (young : ¬ a < w.sourceNext) (below : a < w.sourceNext + bs.length) :
        ∃ inside : a - w.sourceNext < bs.length, bs.getD (a - w.sourceNext) next = bs[a - w.sourceNext] :=
      have inside : a - w.sourceNext < bs.length :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt young) below
      ⟨inside, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]⟩
    { toBlock := fun a => if a < w.sourceNext then w.embedding a else bs.getD (a - w.sourceNext) next
      maps_below := fun {a} below => by
        split
        next old => exact Nat.lt_of_lt_of_le (w.embedding.maps_below old) bound
        next young =>
          obtain ⟨inside, eq⟩ := block young below
          rw [eq]
          exact (new _ (List.getElem_mem inside)).2
      injective_below := fun {a c} left right same => by
        split at same <;> split at same
        next old young => exact w.embedding.injective_below old young same
        next old young =>
          obtain ⟨inside, eq⟩ := block young right
          have below := w.embedding.maps_below old
          have above := (new _ (List.getElem_mem inside)).1
          rw [eq] at same
          rw [same] at below
          exact absurd above (Nat.not_le_of_lt below)
        next young old =>
          obtain ⟨inside, eq⟩ := block young left
          have below := w.embedding.maps_below old
          have above := (new _ (List.getElem_mem inside)).1
          rw [eq] at same
          rw [← same] at below
          exact absurd above (Nat.not_le_of_lt below)
        next first second =>
          obtain ⟨_, eq⟩ := block first left
          obtain ⟨_, eq'⟩ := block second right
          rw [eq, eq'] at same
          have index := (List.Nodup.getElem_inj distinct).mp same
          exact (Nat.add_sub_cancel' (Nat.le_of_not_lt first)).symm.trans
            ((congrArg (w.sourceNext + ·) index).trans (Nat.add_sub_cancel' (Nat.le_of_not_lt second))) }

section

variable {bound : w.targetNext.toNat ≤ next.toNat} {distinct : bs.Nodup}
  {new : ∀ b ∈ bs, w.targetNext.toNat ≤ b.toNat ∧ b.toNat < next.toNat}

/-- A new address is at its block of the list. -/
theorem extendTo_new {i : Nat} {b : Block} (found : bs[i]? = some b) :
    (w.extendTo bs next bound distinct new).embedding (w.sourceNext + i) = b := by
  show (if w.sourceNext + i < w.sourceNext then _ else bs.getD (w.sourceNext + i - w.sourceNext) next) = b
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, found, Option.getD_some]

/-- The world with new addresses extends the earlier one. -/
theorem extendTo_extends : w.Extends (w.extendTo bs next bound distinct new) where
  sourceBound := Nat.le_add_right _ _
  targetBound := bound
  toBlock_eq := fun old => ite_eq_left old
  fresh := fun {a} above below => by
    have inside : a - w.sourceNext < bs.length := Nat.sub_lt_left_of_lt_add above below
    have eq := extendTo_new (bound := bound) (distinct := distinct) (new := new)
      (List.getElem?_eq_getElem inside)
    rw [Nat.add_sub_cancel' above] at eq
    exact eq ▸ (new _ (List.getElem_mem inside)).1

end

end BlockAllocation

/-- Two ties that survive a new object survive it together, under both conditions. -/
theorem KeepsInsert.and
    {fresh other : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsInsert fresh good) (keepsSecond : KeepsInsert other second) :
    KeepsInsert (fun w o m b => fresh w o m b ∧ other w o m b) fun w s m => good w s m ∧ second w s m :=
  fun _ _ _ _ _ _ heap_eq both held => ⟨keeps heap_eq both.1 held.1, keepsSecond heap_eq both.2 held.2⟩

/-- **The state while the new objects of a call enter the heap.** The world `w` and the memory `m` are those
after the call. The heap of `s` has the objects added so far, and the next one goes to the address `s.next`,
whose block is known already. -/
structure PartialHeap (ids : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) (w : BlockAllocation)
    (s : CertiLean.Runtime.State) (m : Memory.State) : Prop where
  wellFormed : s.WellFormed CertiLean.RuntimeLimits.lean64
  constructors : EmbeddedConstructorHeapRelation ids w.embedding s.heap m
  tied : good w s m

namespace PartialHeap

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w : BlockAllocation}
  {s : CertiLean.Runtime.State} {m : Memory.State}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **Before the first object**: the state of the call, at the world and the memory after it. The call keeps
every block that was there. -/
theorem start {later : BlockAllocation} {out : Memory.State} (jump : KeepsJumpUp good)
    (rel : AllocationStateRelation ids reserved w s m) (held : good w s m) (ext : w.Extends later)
    (kept : m.PreservesExistingBlocks out) : PartialHeap ids good later s out where
  wellFormed := rel.sourceWellFormed
  constructors := EmbeddedConstructorHeapRelation.transport rel.constructors
    (fun _ _ found => rel.heapAddressBelow found) ext kept
  tied := jump rel rfl ext kept.frontierMonotone
    (fun _ _ found => kept.agrees _ (rel.heapBlockValid found)) held

/-- **One new object** enters the heap at the block of the next address. A constructor must be at its block
as the relation of the heaps asks, and the tie must accept the object. -/
theorem insert {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    (keeps : KeepsInsert fresh good) (filling : PartialHeap ids good w s m)
    {object : CertiLean.Runtime.HeapObject} (valid : object.Valid CertiLean.RuntimeLimits.lean64)
    (block : ∀ fields sizes area, object.payload = .constructor fields sizes area →
      EmbeddedConstructorBlockRelation ids w.embedding object.header fields sizes area m
        (w.embedding s.next))
    (accepted : fresh w object m (w.embedding s.next)) :
    PartialHeap ids good w (s.allocate object).1 m where
  wellFormed := CertiLean.Runtime.State.allocate_wellFormed s object filling.wellFormed valid
  constructors := fun address found fields sizes area lookup payload => by
    rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
    · exact block _ _ _ payload
    · exact filling.constructors _ _ _ _ _ old payload
  tied := keeps rfl accepted filling.tied

/-- **After the last object** the states are related again. -/
theorem finish (filling : PartialHeap ids good w s m) (full : s.next = w.sourceNext)
    (frontier : m.nextBlock = w.targetNext) (avoids : w.embedding.Avoids reserved) :
    AllocationStateRelation ids reserved w s m :=
  ⟨full, frontier, filling.wellFormed, avoids, filling.constructors⟩

end PartialHeap

end CertiLean.CompCert.V318.Concrete.Runtime
