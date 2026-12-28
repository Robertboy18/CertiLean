/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushArea
public import CertiLean.Tactic.Certify.Scalar.Destination

/-!
# Scalar pushes inside a counted program

A growing array may be shared with the caller. In the copying case the
caller can still observe the old array, so the count and the representation
of each surviving buffer are restored separately.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (Address HeapObject State)
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Model.ScalarPush (Step payload buffer)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {base a later : BlockAllocation} {s final : State} {m out : Memory.State}

/-- The saved count, capacity and live elements suffice for all the route
requirements of a binary64 buffer. An uncounted array can be read without
requiring any write permissions. -/
private theorem fresh {addr : Address} {obj : HeapObject} {c : Nat}
    {xs : List ScalarKind.float.Element} (valid : final.WellFormed RuntimeLimits.lean64)
    (tie : ObjectTie (Writable .float) later final out) (found : final.heap addr = some obj)
    (mark : obj.header.other = ScalarKind.float.width) (data : obj.payload = payload .float c xs) :
    RouteTie.Fresh need code strings ghost later obj out (later.embedding addr) := by
  obtain ⟨rc, enc, buf, held⟩ := tie found mark _ _ data
  have ok := valid.validObjects _ _ found
  rw [HeapObject.Valid, data] at ok
  obtain ⟨h, p⟩ := obj
  dsimp only at data
  subst p
  have tag := ok.2.1
  refine {
    released := fun _ => .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .scalarArray,
      .inr (.inl ⟨rfl, _, _, _, _, rfl⟩)⟩))))
    scalarHeaders := ?_
    others := fun _ _ block => ?_
    floatArrays := fun _ _ _ _ eq => by cases eq; rwa [ScalarKind.elements_bytes] }
  · rintro _ _ (⟨_, _, _, _, _, eq⟩ | ⟨rfl, _⟩ | ⟨_, _, _, eq, _⟩) counted
    · cases eq
    · exact buf.special (ByteWrite.encoded_ne_zero enc counted)
    · cases eq
  · obtain ⟨_, word⟩ := buf.tag
    rw [tag]
    exact .ofHeaderWord block (by decide) word
      (extractBitfield_setHeaderTagOther _ _ _ (by decide))

/-- Every other live object survives since its embedded address differs
from the argument of the push. Repair the edited block and, on a copy,
the newly allocated block. -/
theorem route {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {vs : List CertiLean.Runtime.Value} {args : List Value} {v : CertiLean.Runtime.Value}
    (framed : ghost.Framed) (rel : AllocationStateRelation ids reserved a s m)
    (ext : a.Extends later) (frontier : m.nextBlock.toNat ≤ out.nextBlock.toNat)
    (valid : final.WellFormed RuntimeLimits.lean64) (held : RouteTie need code strings ghost base a s m)
    (tie : ObjectTie (Writable .float) later final out) (step : Step .float vs s final v)
    (related : a.ArgumentsRelation vs args)
    (agree : ∀ b, m.validBlock b → args.head? ≠ some (.pointer b Offset.zero) → m.AgreesAt out b) :
    RouteTie need code strings ghost base later final out := by
  obtain ⟨dst, o, c, xs, x, rfl, found, mark, data, changed⟩ := step
  have same (q obj) (old : s.heap q = some obj) (apart : q ≠ dst) :
      m.AgreesAt out (a.embedding q) := by
    apply agree _ (rel.heapBlockValid old)
    cases related with
    | cons hv _ =>
      cases (EmbeddedValueRelation.heap_iff.mp hv).2
      intro eq
      have eq' : a.embedding q = a.embedding dst := by
        injection Option.some.inj eq with h
        exact h.symm
      exact apart (a.embedding.injective_below (rel.heapAddressBelow old)
        (rel.heapAddressBelow found) eq')
  have erased := RouteTie.withoutDestination framed rel ext frontier held found same
  cases changed with
  | reuse one room =>
    exact erased.reinsert (fresh valid tie (CertiLean.Runtime.Heap.insert_self ..) mark rfl)
  | move shared room drop =>
    have leaf : o.payload.synchronousChildren? = some [] := by rw [data]; rfl
    exact erased.afterCopy rel.sourceWellFormed found leaf drop
      (fresh valid tie (State.allocate_lookup ..) rfl rfl)
      (fun _ live => fresh valid tie live mark data)

end CertiLean.Tactic.Certify.ScalarPush
