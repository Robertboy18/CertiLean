/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Blocks
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Buffers

/-!
# Preserving task representations through byte and string operations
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

open CertiLean.Tactic.Certify.ByteWrite (EditRule EmptyBuffer)
open CertiLean.Source.Model (FreshBytesOp)

/-- A fresh byte buffer is distinct from every task block. -/
theorem emptyBuffer (framed : ghost.Framed) :
    KeepsAllocation EmptyBuffer (WithCounts 0 (Tie focus need code strings ghost initial)) :=
  (preserved focus).emptyBuffer framed

/-- An edited or replaced buffer cannot be a finished task. The byte
writer's frame contains the precise old object and stable loads everywhere else. -/
theorem byteEdit (framed : ghost.Framed) (reads : need.bytes = true)
    (writes : need.byteWrites = true) :
    EditRule ghost initial (WithCounts 0 (Tie focus need code strings ghost initial)) :=
  (preserved focus).byteEdit framed reads writes

/-- Every freshly allocated or in-place written string has a counted header.
The caller's selected task facts also survive the release of an old string. -/
theorem stringWrite (framed : ghost.Framed) (drops : need.drops = true)
    (arrays : need.arrays = true) (writing : need.stringWrites = true) (used : strings) :
    StringWriteLaws (AtBlocks.Fresh (Holds focus) (RouteTie.Fresh need code strings ghost))
      (Tie focus need code strings ghost initial) :=
  (preserved focus).stringWrite framed drops arrays writing used

/-- String conversion and formatting use the ordinary string and byte
array projections and preserve persistent blocks on every release. -/
theorem freshBytes {op : FreshBytesOp} (framed : ghost.Framed) (drops : need.drops = true)
    (on : RouteTie.hasFreshBytes need op = true) (used : op = .encode → strings) :
    Tactic.Certify.FreshBytes.Laws op (Tie focus need code strings ghost.headed initial) :=
  (preserved focus).freshBytes framed drops on used

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
