/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Buffers
public import CertiLean.Tactic.Certify.Process.Foreign
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Data

/-!
# Checking data calls over persistent task blocks
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CallFamily ForeignAnswers ForeignOp RuntimeTable)
open CertiLean.Tactic.Certify

variable {gives : ForeignAnswers} {need : RouteConfig} {program : CheckedProgram}
  {runtime : Runtime.Interface} {ghost : MpzGhost} {initial : BlockAllocation}
  {code : Name → Value} {focus : Block → Prop}

/-- Read the payload of each supplied byte array without touching
any other object. -/
theorem bytes :
    RouteTable.CallsAt (.fixed .bytes) need program runtime ghost gives
      (Tie focus need code (RouteStrings program) ghost initial) :=
  AtBlocks.Preserved.bytes

/-- Carry all byte edits using the actual destination frame. Readers
and fresh allocation can also be used without a writable buffer. -/
theorem writes (framed : ghost.Framed) :
    RouteTable.CallsAt (.fixed .writes) need program runtime ghost gives
      (Tie focus need code (RouteStrings program) ghost initial) :=
  (preserved focus).writes framed

/-- Operations on numbers retain the ordinary arithmetic and release laws. -/
theorem numbers (framed : ghost.Framed) [ghost.headed.Route initial] :
    RouteTable.CallsAt (.fixed .numbers) need program runtime ghost.headed gives
      (Tie focus need code (RouteStrings program) ghost.headed initial) :=
  (preserved focus).numbers framed

/-- String edits release and replace their inputs at the stronger tie. -/
theorem stringWrites (framed : ghost.Framed) :
    RouteTable.CallsAt (.fixed .stringWrites) need program runtime ghost gives
      (Tie focus need code (RouteStrings program) ghost initial) :=
  (preserved focus).stringWrites framed

/-- UTF-8 conversion, strings of characters and decimal formatting build
fresh objects while preserving the selected task blocks. -/
theorem conversions (framed : ghost.Framed) [ghost.headed.Route initial]
    (drops : need.drops = true) :
    RouteTable.CallsAt (.fixed .freshBytes) need program runtime ghost.headed gives
      (Tie focus need code (RouteStrings program) ghost.headed initial) :=
  (preserved focus).conversions framed drops

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
