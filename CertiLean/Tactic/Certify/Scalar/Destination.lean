/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Tie
public import CertiLean.Runtime.RefCount.Leaf

/-!
# Transport across a buffer edit

An in-place store and a copying update can both change the old
destination. First transport the other objects. Reinsert the destination
if it survives, using its final count, payload and permissions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteTie

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Runtime (Address State HeapObject ReferenceDecrement)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {base a later : BlockAllocation} {s kept : State} {dst : Address} {o : HeapObject}
  {m out : Memory.State} {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}

/-- Move the tie for every other object to the final memory and allocation. -/
theorem withoutDestination (framed : ghost.Framed)
    (rel : AllocationStateRelation ids reserved a s m) (ext : a.Extends later)
    (frontier : m.nextBlock.toNat ≤ out.nextBlock.toNat)
    (held : RouteTie need code strings ghost base a s m) (found : s.heap dst = some o)
    (same : ∀ q obj, s.heap q = some obj → q ≠ dst → m.AgreesAt out (a.embedding q)) :
    RouteTie need code strings ghost base later (s.eraseObject dst) out :=
  keepsJump framed (rel.eraseObject dst) rfl ext frontier (fun _ _ live =>
    have ⟨apart, old⟩ := State.eraseObject_heap_some live
    same _ _ old apart) (keepsErase framed rel found held)

/-- A fresh representation of the replacement suffices to restore the tie. -/
theorem reinsert (erased : RouteTie need code strings ghost base later (s.eraseObject dst) out)
    {obj : HeapObject} (ready : Fresh need code strings ghost later obj out (later.embedding dst)) :
    RouteTie need code strings ghost base later (s.replaceObject dst obj) out :=
  keepsInsert false (funext fun addr => by
    by_cases eq : addr = dst <;>
      simp [State.replaceObject, State.eraseObject, CertiLean.Runtime.Heap.insert,
        CertiLean.Runtime.Heap.erase, eq]) ready erased

/-- A copying edit consumes one reference to a leaf. If the old buffer
survives, the new allocation cannot shadow it. -/
theorem afterCopy (erased : RouteTie need code strings ghost base later (s.eraseObject dst) out)
    {obj : HeapObject} (valid : s.WellFormed RuntimeLimits.lean64)
    (found : s.heap dst = some o) (leaf : o.payload.synchronousChildren? = some [])
    (drop : ReferenceDecrement (.heap dst) 1 true false none s kept)
    (new : Fresh need code strings ghost later obj out (later.embedding kept.next))
    (survives : ∀ rc, (kept.allocate obj).1.heap dst = some (o.withReferences rc) →
      Fresh need code strings ghost later (o.withReferences rc) out (later.embedding dst)) :
    RouteTie need code strings ghost base later (kept.allocate obj).1 out := by
  refine keepsInsert false (state := kept) (address := kept.next) (object := obj) rfl new ?_
  have apart : dst ≠ kept.next := by
    rw [drop.preserves_next]
    exact Nat.ne_of_lt (valid.heapBelowNext _ _ found)
  have old := drop.leaf_state found leaf
  split at old
  · rwa [old]
  · next rc dec =>
    have live : (kept.allocate obj).1.heap dst = some (o.withReferences rc) := by
      rw [State.allocate_preserves_lookup _ _ _ apart, old]
      exact CertiLean.Runtime.Heap.insert_self ..
    rw [old]
    exact erased.reinsert (survives rc live)

end CertiLean.CompCert.V318.Concrete.Runtime.RouteTie
