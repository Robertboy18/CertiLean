/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.PersistentStep
public import CertiLean.Tactic.Certify.Calls.Ref

/-! # Local facts carried by counted runtime tables

The predicate can inspect persistent blocks. Every ordinary body instruction
must preserve it, as must a reference update and a byte-array edit. Fresh
objects in the remaining operations have counted ownership.
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The block facts needed in addition to the ordinary runtime laws. -/
structure Preserved (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State →
    Block → Prop) : Prop extends OnPersistent held where
  keeps : ∀ ids code, RouteKeeps ids code (AtBlocks held)
  byteArray : ∀ ⦃w o m b n c contents⦄, o.payload = .scalarArray 1 n c contents → held w o m b
  reference : ∀ ⦃w o m b v⦄, o.payload = .ref v → ContainerBlock w o.payload m b →
    RefWrites o.payload m b → held w o m b

namespace Preserved

variable {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {initial : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}
  {ghost : MpzGhost} {code : Name → Value} {strings : Prop} {need : RouteConfig}

/-- Strengthen the ordinary invariant by requiring the extra facts for every block. -/
abbrev Tie (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (need : RouteConfig) (code : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (initial : BlockAllocation) :=
  Along held (RouteTie need code strings ghost initial)

/-- A counted body step keeps both conjuncts. -/
theorem step (facts : Preserved held) (framed : ghost.Framed) :
    KeepsRouteStep need.scalars ids code (Tie held need code strings ghost initial) :=
  KeepsRouteStep.and (RouteTie.step (projectionIds := ids) framed) (facts.keeps ids code).step

/-- Arithmetic headers allocate big integers with counted ownership. -/
theorem tableKeeps (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial] :
    TableKeeps ghost.headed initial (Tie held need code strings ghost.headed initial) :=
  AtBlocks.tableKeeps facts.fact (fun _ _ _ _ => facts.counted nofun) (RouteTie.tableKeeps framed)

/-- The strengthened tie supports release of arbitrary owned trees. -/
theorem releases (facts : Preserved held) (framed : ghost.Framed) (drops : need.drops = true) :
    ReleasesObjects (WithCounts 0 (Tie held need code strings ghost.headed initial)) :=
  .of_released
    (by intro ids; exact (facts.step (ids := ids) framed.headed).decrement (ids := ids))
    (by intro ids; exact (facts.step (ids := ids) framed.headed).release (ids := ids))
    (fun tied => tied.1.releasedTie drops) fun tied => tied.1.mpzHeaders

end Preserved

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks
