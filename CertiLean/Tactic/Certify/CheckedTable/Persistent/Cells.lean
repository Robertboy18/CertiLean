/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Support
public import CertiLean.Tactic.Certify.Calls.Ref

/-!
# Ordinary cell operations with persistent blocks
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

open CertiLean.Source.Model (RefOp)

/-- A reference write establishes the block property for the updated payload. -/
theorem writable (facts : Preserved held)
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (old : Tactic.Certify.RefCall.Writable fresh good) :
    Tactic.Certify.RefCall.Writable (AtBlocks.Fresh held fresh)
      (AtBlocks.Along held good) :=
  ⟨fun h => old.1 h.1,
    fun valid payload block writes =>
      ⟨old.2 valid payload block writes, facts.reference payload block writes⟩⟩

/-- The cell, reference and thunk operations use the normal access
conditions. An operation which shares an argument carries the extra facts. -/
theorem supports (facts : Preserved held) {op : RefOp} (framed : ghost.Framed)
    (on : Tactic.Certify.RefCall.has need op = true) :
    Tactic.Certify.RefCall.Supports (AtBlocks.Fresh held
      (fun a o m p => RouteTie.Fresh need code strings ghost.headed a o m p true))
      (Tie held need code strings ghost.headed initial) op := by
  have old := Tactic.Certify.RefCall.supports (code := code) (strings := strings)
    (base := initial) framed on
  cases op with
  | token => trivial
  | make k =>
    intro a m out v word object value made
    exact ⟨old object value made, facts.counted nofun⟩
  | get => exact fun _ _ _ h => old h.1
  | take => exact facts.writable old
  | put | swap => exact ⟨facts.writable old.1, facts.toOnPersistent.share old.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
