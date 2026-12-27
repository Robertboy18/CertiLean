/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Table.Rules

import all CertiLean.Runtime.Box

/-!
# Boxing a scalar returned by a read

A wide scalar occupies a fresh constructor with no object fields. It cannot
be a large integer or a scalar array. In particular, an optional read can
allocate the box for its payload before allocating the option itself.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ScalarTable

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Tactic.Certify

/-- Adding an object whose payload is a constructor never adds an obligation
for either the MPZ representation or the read-only scalar array payload. -/
private theorem fresh {ids : ProjectionHeaderClight.Identifiers}
    {k : ScalarKind} {ghost : MpzGhost} (framed : ghost.Framed)
    {reserved : Block → Prop} {entry before after : BlockAllocation}
    {s : CertiLean.Runtime.State} {m m' : Memory.State}
    {o : CertiLean.Runtime.HeapObject} {fields usize scalar}
    (ctor : o.payload = .constructor fields usize scalar)
    (tied : Tied k ghost entry before s m)
    (rel : AllocationStateRelation ids reserved before s m)
    (ext : before.Extends after) (same : m.PreservesExistingBlocks m') :
    Tied k ghost entry after (s.allocate o).1 m' := by
  have old := (framed.keeps ids entry).preserve tied.1 rel ext same
  refine ⟨⟨old.1, ?_⟩, ByteArrayCall.PayloadTie.allocate
    (ScalarArrayCall.held_agrees k) tied.2 rel same ext ?_⟩
  · intro a obj n below found payload
    by_cases h : a = s.next
    · subst h
      rw [CertiLean.Runtime.State.allocate_lookup] at found
      cases found
      rw [ctor] at payload
      cases payload
    · rw [CertiLean.Runtime.State.allocate_preserves_lookup s _ a h] at found
      exact old.2 below found payload
  · intro _ _ _ eq
    rw [ctor] at eq
    cases eq

/-- Tagged inputs leave the heap intact. For all four wide types, preserve
the two representations through the fresh constructor allocation. -/
theorem boxes (k : ScalarKind) {ghost : MpzGhost} {entry : BlockAllocation}
    {ids : ProjectionHeaderClight.Identifiers} (framed : ghost.Framed) :
    LocatedRecursiveWith.KeepsBox ids (Tied k ghost entry) true := by
  intro type input result reserved before after s t m m' _ step tied rel ext same
  generalize type.expr = ty at step
  cases step with
  | uint8 | uint16 | uint32 =>
    exact ((framed.keeps ids entry).and (ScalarArrayCall.keeps k ids)).preserve tied rel ext same
  | uint64 | usize | float | float32 =>
    exact fresh framed rfl tied rel ext same

end CertiLean.EndToEnd.ScalarTable
