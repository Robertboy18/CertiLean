/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Support
public import CertiLean.Tactic.Certify.Route.ByteEdit
public import CertiLean.Tactic.Certify.Route.StringWrites
public import CertiLean.Tactic.Certify.Fresh.BytesRoute

/-!
# Byte and string operations with persistent blocks
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (WaitOp ForeignAnswers)

variable {initial w : BlockAllocation} {s t : CertiLean.Runtime.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {snapshot m : Memory.State} {v : SourceValue} {word : Value} {a : SourceAddress}
  {ghost : MpzGhost} {code : Name → Value} {strings : Prop}
  {need : RouteConfig} {arguments : List SourceValue}
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

open CertiLean.Tactic.Certify.ByteWrite (EditRule EmptyBuffer)
open CertiLean.Source.Model (FreshBytesOp)

/-- A fresh byte buffer is distinct from every persistent block. -/
theorem emptyBuffer (facts : Preserved held) (framed : ghost.Framed) :
    KeepsAllocation EmptyBuffer (WithCounts 0 (Tie held need code strings ghost initial)) := by
  intro ids reserved a later s t m out obj rel insertion ext le same fresh tied
  have ordinary := Tactic.Certify.ByteWrite.keepsBuffer framed rel insertion ext le same fresh
    ⟨tied.1, tied.2.1⟩
  refine ⟨ordinary.1, ordinary.2, AtBlocks.keepsAllocation facts.fact.transport
    rel insertion ext le same ?_ tied.2.2⟩
  obtain ⟨_, rfl, _⟩ := fresh
  exact facts.counted nofun

/-- The byte
writer's frame contains the precise old object and stable loads everywhere else. -/
theorem byteEdit (facts : Preserved held) (framed : ghost.Framed) (reads : need.bytes = true)
    (writes : need.byteWrites = true) :
    EditRule ghost initial (WithCounts 0 (Tie held need code strings ghost initial)) where
  tied := fun h => Tactic.Certify.ByteWrite.layout (code := code) (strings := strings)
    reads writes ⟨h.1, h.2.1⟩
  keeps := by
    intro ids reserved a later s t m out rel ext le valid frame tied target
    have ordinary := (Tactic.Certify.ByteWrite.routeRule framed reads writes).keeps
      rel ext le valid frame ⟨tied.1, tied.2.1⟩ target
    refine ⟨ordinary.1, ordinary.2, ?_⟩
    intro addr obj found
    rcases frame.afterCopy _ _ found with ⟨_, _, _, _, payload⟩ | ⟨old, same⟩
    · exact facts.byteArray payload
    · rw [ext.toBlock_eq (rel.heapAddressBelow old)]
      exact facts.fact.transport ext same (tied.2.2 _ _ old)
  empty := facts.emptyBuffer framed

/-- Every freshly allocated or in-place written string has a counted header.
The caller's persistent block facts also survive the release of an old string. -/
theorem stringWrite (facts : Preserved held) (framed : ghost.Framed) (drops : need.drops = true)
    (arrays : need.arrays = true) (writing : need.stringWrites = true) (used : strings) :
    StringWriteLaws (AtBlocks.Fresh held (RouteTie.Fresh need code strings ghost))
      (Tie held need code strings ghost initial) := by
  have laws := RouteTie.stringWriteLaws (code := code) (entry := initial) framed drops arrays writing used
  exact {
    reads := fun h => laws.reads h.1
    capacity := fun h => laws.capacity h.1
    area := fun h => laws.area ⟨h.1, h.2.1⟩
    new := fun made => ⟨laws.new made, facts.counted nofun⟩
    allocation := AtBlocks.alongAllocate facts.fact laws.allocation
    replacement := AtBlocks.alongReplace facts.fact laws.replacement
    decrement := by intro ids; exact (facts.step (ids := ids) framed).decrement (ids := ids)
    release := by intro ids; exact (facts.step (ids := ids) framed).release (ids := ids) }

/-- String conversion and formatting use the ordinary string and byte
array projections and preserve persistent blocks on every release. -/
theorem freshBytes (facts : Preserved held) {op : FreshBytesOp} (framed : ghost.Framed) (drops : need.drops = true)
    (on : RouteTie.hasFreshBytes need op = true) (used : op = .encode → strings) :
    Tactic.Certify.FreshBytes.Laws op (Tie held need code strings ghost.headed initial) := by
  have old := RouteTie.freshBytesLaws (code := code) (base := initial) framed on used
  exact {
    releases := fun _ => facts.releases framed drops
    strings := fun eq _ _ _ h => old.strings eq h.1
    bytes := fun eq _ _ _ h => old.bytes eq h.1 }

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
