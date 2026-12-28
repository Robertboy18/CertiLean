/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Support
public import CertiLean.Tactic.Certify.Route.Arrays

/-!
# Array calls with extra facts about persistent blocks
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

/-- New arrays and ordinary in-place array writes cannot alter the
representation of an old zero-count object. -/
theorem arrayLaws (facts : Preserved held) (framed : ghost.Framed) (drops : need.drops = true)
    (arrays : need.arrays = true) (writes : need.writes = true) :
    ArrayLaws (AtBlocks.Fresh held
      (fun w o m b => RouteTie.Fresh need code strings ghost w o m b true))
      (Tie held need code strings ghost initial) := by
  have laws := RouteTie.arrayLaws (code := code) (strings := strings) (entry := initial)
    framed drops arrays writes
  exact {
    keeps := (AtBlocks.alongReplace facts.fact
      (RouteTie.keepsReplacement framed true)).keepsWrite
    block := fun h => laws.block ⟨h.1, h.2.1⟩
    writable := fun h => laws.writable ⟨h.1, h.2.1⟩
    one := fun h => laws.one ⟨h.1, h.2.1⟩
    written := fun h lookup payload one tag written related =>
      ⟨laws.written ⟨h.1, h.2.1⟩ lookup payload one tag written related,
        facts.counted (fun fixed => nomatch one.symm.trans fixed)⟩
    increment := AtBlocks.increment facts.fact laws.increment
    decrement := by intro ids; exact (facts.step (ids := ids) framed).decrement (ids := ids)
    release := by intro ids; exact (facts.step (ids := ids) framed).release (ids := ids)
    allocation := AtBlocks.alongAllocate facts.fact laws.allocation
    freeable := fun h => laws.freeable h.1
    new := fun made slots related => ⟨laws.new made slots related, facts.counted nofun⟩ }

/-- The ordinary array dispatcher also covers all array operations in
the presence of persistent blocks. -/
theorem arrays (facts : Preserved held) (framed : ghost.Framed) :
    RouteTie.ArrayRules need strings (Tie held need code strings ghost.headed initial) where
  arrays := fun d a w => ⟨_, facts.arrayLaws framed.headed d a w⟩
  releases := facts.releases framed
  increment := by intro ids; exact (facts.step (ids := ids) framed.headed).increment (ids := ids)
  reads := fun on _ _ _ h => h.1.reads on
  strings := fun on used =>
    letI : ObjectReading := .constant
    let laws := RouteTie.stringLaws (code := code) (entry := initial) framed.headed on used
    ⟨_, @StringLaws.mk .constant _ _
      (fun h => laws.held h.1)
      (AtBlocks.alongAllocate facts.fact laws.allocation)
      (fun alloc text => ⟨laws.new alloc text, facts.counted nofun⟩)⟩

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
