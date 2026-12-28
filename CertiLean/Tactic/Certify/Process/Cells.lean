/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Blocks
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Cells

/-!
# Cell operations in callers with selected task blocks
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (WaitOp ForeignAnswers)
open CertiLean.Source.Model.FixedTask
open Contract.WaitCall

variable {slots : Slots} {initial w : BlockAllocation} {s t : CertiLean.Runtime.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {snapshot m : Memory.State} {v : SourceValue} {word : Value} {a : SourceAddress}
  {ghost : MpzGhost} {code : Name → Value} {strings : Prop}
  {need : RouteConfig} {arguments : List SourceValue} {focus : Block → Prop}

open CertiLean.Source.Model (RefOp)

/-- Updating a counted reference cannot create a persistent task. -/
theorem writable {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (old : Tactic.Certify.RefCall.Writable fresh good) :
    Tactic.Certify.RefCall.Writable (AtBlocks.Fresh (Holds focus) fresh)
      (AtBlocks.Along (Holds focus) good) :=
  (preserved focus).writable old

/-- The cell, reference and thunk operations use the normal access
conditions. An operation which shares an argument carries the extra facts. -/
theorem supports {op : RefOp} (framed : ghost.Framed)
    (on : Tactic.Certify.RefCall.has need op = true) :
    Tactic.Certify.RefCall.Supports (AtBlocks.Fresh (Holds focus)
      (fun a o m p => RouteTie.Fresh need code strings ghost.headed a o m p true))
      (Tie focus need code strings ghost.headed initial) op :=
  (preserved focus).supports framed on

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
