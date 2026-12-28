/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Cells
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Foreign
public import CertiLean.Tactic.Certify.Route.Externs

/-!
# Ordinary external calls at which other threads can act
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CallFamily ForeignAnswers ForeignOp RuntimeTable)
open CertiLean.Tactic.Certify

variable {gives : ForeignAnswers} {need : RouteConfig} {program : CheckedProgram}
  {runtime : Runtime.Interface} {ghost : MpzGhost} {initial : BlockAllocation}
  {code : Name → Value}
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Reference operations share their source arguments before a write.
The additional local fact accompanies the original allocation, replacement
and update laws. -/
theorem refs (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) :
    RouteTable.CallsAt (.fixed .refs) need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  intro unit available ids P primitives ctx caller R closed
  refine TableCallsRefineAt.beside (kind := .fixed .refs) Contract.RefCell.entry
    (fun {op _ _ _ _} run => Source.Model.RefOp.Step.reads (op := op) run)
    (EndToEnd.tableDefines .refs RefCall.callee available.nodup available.defined)
    available.contracts ?_ (fun _ _ _ _ _ _ => facts.toOnPersistent.survives framed on) closed
  intro op id fd named member vs s t v run
  have := Contract.RefCell.entry_exact (op := op)
  refine ⟨_, rfl, RuleRefines.each (e := Contract.RefCell.entry op) ?_⟩
  exact RefCall.refines (op := op)
    (AtBlocks.alongAllocate facts.fact (RouteTie.keepsAllocationWith framed.headed true))
    (facts.tableKeeps framed).increment
    (AtBlocks.alongReplace facts.fact (RouteTie.keepsReplacement framed.headed true))
    (facts.supports framed (available.enabled op id fd named member)) run

/-- Every counted wait still uses the usual task headers, reads and
release conditions, with the extra fact surviving all schedules. -/
theorem waits (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) :
    RouteTable.CallsAt (.fixed .waits) need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  intro unit available ids P primitives ctx caller R closed
  refine TableCallsRefineAt.beside (kind := .fixed .waits) Contract.WaitCall.entry
    (fun {op _ _ _ _} run => Source.Model.WaitOp.Step.reads (op := op) run)
    (EndToEnd.tableDefines .waits WaitCall.callee available.nodup available.defined)
    available.contracts ?_ (fun _ _ _ _ _ _ => facts.toOnPersistent.survives framed on) closed
  intro op _ _ _ _ _ _ _ _ run
  obtain ⟨drops, tasks, _⟩ := RouteNeeds.survives_iff.mp on
  have := Contract.WaitCall.entry_exact (op := op)
  exact ⟨_, rfl, RuleRefines.each (e := Contract.WaitCall.entry op)
    (WaitCall.refinesWith (op := op) (facts.step (ids := ids) framed.headed)
      (fun h => h.1.tasks tasks) (facts.releases framed drops) run)⟩

/-- All ordinary foreign rows, including task starts and file reads,
can still use every supplied answer and interleaving. -/
theorem foreign (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) (op : ForeignOp) :
    RouteTable.CallsAt (.foreign op) need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  intro unit available ids P primitives ctx caller R closed
  refine TableCallsRefineAt.beside (kind := .foreign op)
    (fun _ => Contract.foreignEntry gives op.1)
    (fun step => (Source.Model.ForeignCall.StepWith.frame step).1)
    (EndToEnd.familyDefines (.foreign op) (fun _ => ForeignCalls.callee op.1)
      available.nodup fun _ => available.defined) available.contracts ?_
    (fun _ _ _ _ _ _ => facts.toOnPersistent.survives framed on) closed
  intro which id fd named member vs s t v run
  exact ForeignCalls.call (facts.toOnPersistent.laws (ForeignCalls.laws framed))
    (facts.access framed (available.enabled which id fd named member)
      (RouteNeeds.survives_iff.mp on).1 (fun read => available.used which read id fd named member)) run

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
