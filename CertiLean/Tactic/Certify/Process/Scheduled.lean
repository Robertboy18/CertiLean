/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Cells
public import CertiLean.Tactic.Certify.Process.Foreign
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Scheduled

/-!
# Ordinary external calls at which other threads can act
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

/-- Reference operations share their source arguments before a write.
The additional local fact accompanies the original allocation, replacement
and update laws. -/
theorem refs (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) :
    RouteTable.CallsAt (.fixed .refs) need program runtime ghost.headed gives
      (Tie focus need code (RouteStrings program) ghost.headed initial) :=
  (preserved focus).refs framed on

/-- Every counted wait still uses the usual task headers, reads and
release conditions, with the extra fact surviving all schedules. -/
theorem waits (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) :
    RouteTable.CallsAt (.fixed .waits) need program runtime ghost.headed gives
      (Tie focus need code (RouteStrings program) ghost.headed initial) :=
  (preserved focus).waits framed on

/-- All ordinary foreign rows, including task starts and file reads,
can still use every supplied answer and interleaving. -/
theorem foreign (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) (op : ForeignOp) :
    RouteTable.CallsAt (.foreign op) need program runtime ghost.headed gives
      (Tie focus need code (RouteStrings program) ghost.headed initial) :=
  (preserved focus).foreign framed on op

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
