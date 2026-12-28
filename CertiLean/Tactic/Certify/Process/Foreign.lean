/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Blocks
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Foreign

/-!
# Foreign replies in callers with persistent tasks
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

open CertiLean.Source.Model (ForeignCall Shape)

/-- Reading a foreign argument uses the original route projections.
Releasing or sharing the argument also preserves the selected task blocks. -/
theorem access {c : ForeignCall} (framed : ghost.Framed)
    (supported : ForeignCalls.supports need c = true)
    (drops : need.drops = true) (reads : c.reads Shape.isText = true → strings) :
    ForeignCalls.Access c (Tie focus need code strings ghost.headed initial) :=
  (preserved focus).access framed supported drops reads

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
