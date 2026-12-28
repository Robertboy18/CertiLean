/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Empty
public import CertiLean.Tactic.Certify.Directory.Table

/-!
# The empty directory result in counted memory

An empty read returns a fresh IO result pointing at the runtime's existing
empty array. The old array is at a fixed block of the entry world. The call
checks its zero reference count, array header, size and capacity. The path
is the only argument of the external C declaration.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.DirectoryRead

/-- The external call allocates the successful result around the slot, preserving all old blocks. -/
def EmptyCall (slot : Block) (path : String) : Contract.Outcomes := fun ghost args memory v out =>
  Contract.ReadsParams ghost memory row.visible args [.text path] ∧
    DecRef.CountAt memory slot Offset.zero 0 ∧ Source.Claim.ArrayFields memory slot 0 0 ∧
    Contract.Returned ghost [.pointer slot Offset.zero] wrapper memory v out

/-- Each empty response supplies another part of the same declaration. -/
def complete (slot : Block) (gives : Source.Model.ForeignAnswers) : Contract.Entry :=
  { entry gives with
    rule := fun ghost args m v out =>
      (entry gives).rule ghost args m v out ∨
        ∃ path, Empty gives path ∧ EmptyCall slot path ghost args m v out
    parts := fun part =>
      (entry gives).parts part ∨ ∃ path, Empty gives path ∧ part = EmptyCall slot path }

/-- Only the result wrapper needs room in the heap. -/
theorem wrapper_fits : wrapper.Fits :=
  ⟨by decide, by decide, by decide, rfl, trivial, trivial⟩

variable {root : SourceAddress} {initial : BlockAllocation}
  {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {gives : Source.Model.ForeignAnswers}
  {args : List SourceValue} {s t : CertiLean.Runtime.State} {v : SourceValue}

/-- A single empty response has the same path argument at both levels.
Every physical allocation permitted for the wrapper preserves the entire counted tie. -/
theorem empty_refines (framed : ghost.Framed) [route : ghost.headed.Route initial]
    (below : root < initial.sourceNext) (arrays : need.arrays = true) (used : strings)
    (step : EmptyStep root gives args s t v) :
    EntryRefines (WithCounts 0 (RouteTie need code strings ghost.headed initial)) ids
      (complete (initial.embedding root) gives) ghost.headed (presentBy row.dropped args) s t v := by
  obtain ⟨path, arg, world, rfl, read, given, found, out⟩ := step
  apply EntryRefines.of_part (e := complete (initial.embedding root) gives)
    (part := EmptyCall (initial.embedding root) path)
    (.inr ⟨path, given, rfl⟩)
  intro reserved w m words rel held live related
  let slot := initial.embedding root
  have same : w.embedding root = slot := held.2.mpz.1.toBlock_eq below
  have relatedRoot : w.ValueRelation (.heap root) (.pointer slot Offset.zero) :=
    BlockAllocation.ValueRelation.transport held.2.mpz.1
      (EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩)
  have reads : Source.Model.ForeignCall.Reads s row.params [arg, world] [arg] [.text path] :=
    ⟨arg, [world], rfl, [], .text path, [], rfl, rfl, ⟨.inl ⟨path, rfl⟩, read⟩, world, [], rfl, rfl, rfl, rfl⟩
  have on : ForeignCalls.supports need row = true := by
    change (true && true && true && (false || need.arrays) && true && true) = true
    rw [arrays]
    rfl
  have law := ForeignCalls.laws (need := need) (code := code) (strings := strings)
    (base := initial) framed
  have access := ForeignCalls.access (code := code) (base := initial) framed on (fun _ => used)
  have input := ForeignCalls.readsParams rel (law.table.tie held.2).2 (fun h => access.tags h held.2)
    (fun h => access.tasks h held.2) (access.holds held.2) reads related
  obtain ⟨⟨rc, count, zero⟩, _⟩ := held.1 root _ found
  change rc = 0 at zero
  subst rc
  rw [same] at count
  obtain ⟨_, ⟨fields, _, _, _, _⟩, _⟩ := (held.2.reads arrays).1 root _ 0 0 [] found rfl
  rw [same] at fields
  have kept : wrapper.kept = [0] := rfl
  have shares : ForeignCalls.Shares w [.heap root] [.pointer slot Offset.zero] wrapper.kept := by
    intro i member
    rw [kept, List.mem_singleton] at member
    subst i
    exact ⟨trivial, relatedRoot⟩
  obtain ⟨word, result, _, returned, _⟩ :=
    Contract.exists_builds (args := [.pointer slot Offset.zero]) (fun _ => 0)
      route.framed wrapper (ForeignCalls.roomy law rel held.2) wrapper_fits
      (fun i member => by
        rw [kept, List.mem_singleton] at member
        subst i
        exact .inr ⟨_, _, rfl⟩)
  have ran : EmptyCall slot path ghost.headed words m word result := ⟨input, count, fields, returned⟩
  refine ⟨⟨word, result, .inr ⟨path, given, ran⟩, ran⟩, ?_⟩
  rintro word result ⟨_, _, _, _, allocated⟩
  obtain ⟨later, steps, ptr⟩ := ForeignCalls.returns law rel held live shares wrapper_fits allocated
  rw [out] at steps ptr
  exact ⟨later, steps, ptr⟩

/-- Each permitted response retains its own contract part. The foreign simulation
covers fresh results. Only an empty success needs the additional runtime slot. -/
theorem complete_refines (framed : ghost.Framed) [ghost.headed.Route initial]
    (below : root < initial.sourceNext) (arrays : need.arrays = true) (used : strings)
    (step : Step root gives args s t v) :
    EntryRefines (WithCounts 0 (RouteTie need code strings ghost.headed initial)) ids
      (complete (initial.embedding root) gives) ghost.headed (presentBy row.dropped args) s t v := by
  rcases step with fresh | empty
  · have on : ForeignCalls.supports need row = true := by
      change (true && true && true && (false || need.arrays) && true && true) = true
      rw [arrays]
      rfl
    intro reserved w m words rel held live related
    obtain ⟨part, is, ⟨word, out, rule, ran⟩, all⟩ :=
      refines framed on used fresh rel held live related
    refine ⟨part, .inl is, ⟨word, out, .inl rule, ran⟩, ?_⟩
    obtain ⟨inputs, answer, given, rfl⟩ := is
    exact fun word out actual => all word out ⟨⟨inputs, answer, given, actual.2⟩, actual.2⟩
  · exact empty_refines framed below arrays used empty

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
