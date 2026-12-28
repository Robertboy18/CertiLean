/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Storage

/-!
# Preserving the sharing reads across checked operations

Allocation, closure construction, field operations and reference-count
updates must keep the exact caller data used by the sharing routine.
Foreign answers can allocate byte arrays but cannot add an array of a
different scalar width.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {need : RouteConfig} {code : Name → Value} {ghost : MpzGhost}
  {initial w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {strings : Prop}

namespace Exact

/-- The extended invariant projects to the ordinary tie in every program. -/
theorem tied (held : Exact need code ghost initial w s m) :
    RouteTie need code strings ghost initial w s m :=
  { held.1 with
    reads := fun on => ⟨(held.1.reads on).1, fun _ => (held.1.reads on).2 trivial⟩ }

/-- A constructor or closure allocation cannot itself be a scalar array. -/
theorem keeps (ids : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    RouteKeeps ids code (AtBlocks Wide) :=
  AtBlocks.routeKeeps ids code wide_fact
    (fun ctor _ _ _ _ payload => nomatch ctor.symm.trans payload)
    (fun closure _ _ _ _ payload => nomatch closure.symm.trans payload)

/-- Ordinary body operations retain the combined heap invariant. -/
theorem step (framed : ghost.Framed) :
    KeepsRouteStep need.scalars ids code (Exact need code ghost initial) :=
  KeepsRouteStep.and (RouteTie.step (projectionIds := ids) framed) (keeps ids code).step

/-- Arithmetic on existing integers never invalidates an array block. -/
theorem arithmetic (framed : ghost.Framed) :
    TableKeeps ghost.headed initial (Exact need code ghost.headed initial) :=
  AtBlocks.tableKeeps wide_fact (fun _ _ _ _ => nofun) (RouteTie.tableKeeps framed)

/-- Releasing an owned subtree leaves exact loads at the remaining blocks. -/
theorem releases (framed : ghost.Framed) (drops : need.drops = true) :
    ReleasesObjects (WithCounts 0 (Exact need code ghost.headed initial)) :=
  .of_released
    (by intro ids; exact (step (ids := ids) framed.headed).decrement (ids := ids))
    (by intro ids; exact (step (ids := ids) framed.headed).release (ids := ids))
    (fun h => h.1.releasedTie drops) fun h => h.1.mpzHeaders

/-- The ordinary allocation laws lift to the exact invariant. Only
width-one arrays can be allocated by a foreign answer. -/
theorem laws (framed : ghost.Framed) :
    ForeignCalls.Laws ghost.headed initial
      (AtBlocks.Fresh Wide (fun w o m b => RouteTie.Fresh need code True ghost.headed w o m b true))
      (Exact need code ghost.headed initial) := by
  have laws := ForeignCalls.laws (need := need) (code := code) (strings := True)
    (base := initial) framed
  exact {
    insert := laws.insert.and AtBlocks.keepsInsert
    number := fun read => ⟨laws.number read, nofun⟩
    text := fun read => ⟨laws.text read, nofun⟩
    bytes := fun read => ⟨laws.bytes read, fun _ _ _ _ eq other => by cases eq; exact (other rfl).elim⟩
    record := fun fields => ⟨laws.record fields, nofun⟩
    array := fun block header fields => ⟨laws.array block header fields, nofun⟩
    external := fun made => ⟨laws.external made, nofun⟩
    task := fun pending started => ⟨laws.task pending started, nofun⟩
    promise := fun value made => ⟨laws.promise value made, nofun⟩
    table := arithmetic framed }

/-- Array lookup and string allocation remain available with exact
bytes. This file does not use ordinary array writes. -/
theorem arrays (framed : ghost.Framed) (noWrites : need.writes = false) :
    RouteTie.ArrayRules need strings (Exact need code ghost.headed initial) where
  arrays := fun _ _ on => by rw [noWrites] at on; contradiction
  releases := releases framed
  increment := by intro ids; exact (step (ids := ids) framed.headed).increment (ids := ids)
  reads := fun on _ _ _ h => (tied h).reads on
  strings := fun on _ =>
    letI : ObjectReading := .constant
    let law := RouteTie.stringLaws (code := code) (entry := initial) framed.headed on
      (show True from trivial)
    ⟨_, @StringLaws.mk .constant _ _
      (fun h => law.held h.1)
      (AtBlocks.alongAllocate wide_fact law.allocation)
      (fun alloc text => ⟨law.new alloc text, nofun⟩)⟩

end Exact

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
