/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Blocks
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Arrays

/-!
# Persistent task invariants for array calls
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

/-- New arrays and ordinary in-place array writes cannot alter the
representation of a selected finished task. -/
theorem arrayLaws (framed : ghost.Framed) (drops : need.drops = true)
    (arrays : need.arrays = true) (writes : need.writes = true) :
    ArrayLaws (AtBlocks.Fresh (Holds focus)
      (fun w o m b => RouteTie.Fresh need code strings ghost w o m b true))
      (Tie focus need code strings ghost initial) :=
  (preserved focus).arrayLaws framed drops arrays writes

/-- The ordinary array dispatcher also covers all array operations in
the presence of persistent task slots. -/
theorem arrays (framed : ghost.Framed) :
    RouteTie.ArrayRules need strings (Tie focus need code strings ghost.headed initial) :=
  (preserved focus).arrays framed

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
