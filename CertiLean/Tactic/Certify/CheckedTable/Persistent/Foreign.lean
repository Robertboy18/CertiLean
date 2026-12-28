/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Support
public import CertiLean.Tactic.Certify.Fresh.Foreign

/-!
# Foreign replies with persistent blocks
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

open CertiLean.Source.Model (ForeignCall Shape)

/-- Every new object created by a foreign reply has a counted header.
The generic foreign-call proof therefore also preserves a local invariant
restricted to persistent objects. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.OnPersistent.laws
    {held fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (proof : AtBlocks.OnPersistent held) (laws : ForeignCalls.Laws ghost initial fresh good) :
    ForeignCalls.Laws ghost initial (AtBlocks.Fresh held fresh) (AtBlocks.Along held good) where
  insert := laws.insert.and AtBlocks.keepsInsert
  number := fun read => ⟨laws.number read, proof.counted nofun⟩
  text := fun read => ⟨laws.text read, proof.counted nofun⟩
  bytes := fun read => ⟨laws.bytes read, proof.counted nofun⟩
  record := fun fields => ⟨laws.record fields, proof.counted nofun⟩
  array := fun block header fields => ⟨laws.array block header fields, proof.counted nofun⟩
  external := by
    intro w m p cls shared made
    exact ⟨laws.external made, proof.counted (by cases shared <;> nofun)⟩
  task := fun pending started => ⟨laws.task pending started, proof.counted nofun⟩
  promise := by
    intro w m p shared b a value made
    exact ⟨laws.promise value made, proof.counted (by cases shared <;> nofun)⟩
  table := AtBlocks.tableKeeps proof.fact (fun _ _ _ _ => proof.counted nofun) laws.table

/-- Reading a foreign argument uses the original route projections.
Releasing or sharing the argument also preserves all persistent blocks. -/
theorem access (facts : Preserved held) {c : ForeignCall} (framed : ghost.Framed)
    (supported : ForeignCalls.supports need c = true)
    (drops : need.drops = true) (reads : c.reads Shape.isText = true → strings) :
    ForeignCalls.Access c (Tie held need code strings ghost.headed initial) := by
  have ordinary := ForeignCalls.access (code := code) (base := initial) framed supported reads
  exact {
    releases := fun _ => facts.releases framed drops
    shares := fun given => facts.toOnPersistent.share (ordinary.shares given)
    tags := fun yes _ _ _ h => ordinary.tags yes h.1
    tasks := fun yes _ _ _ h => ordinary.tasks yes h.1
    holds := fun h => ordinary.holds h.1 }

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
