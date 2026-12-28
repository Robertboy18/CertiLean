/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Scheduled
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Data
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Arrays

/-!
# Ordinary checked table operations through the strengthened tie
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

/-- Operations whose C declarations are outside this strengthened route.
The generator checks their absence, including unused C declarations. -/
def omitted : List RuntimeTable :=
  [.floats, .ip, .scalars, .names, .stringTests, .arrayMarks,
    .allocations, .owners, .promises]

/-- Resolve every spelling using that operation's actual table. -/
def unusedSymbols (omitted : List RuntimeTable) : List String :=
  omitted.flatMap fun kind => kind.all.map (CallFamily.fixed kind).symbol

/-- A checked absence in the program rules out the corresponding call
in each contained C unit. -/
theorem absent {omitted : List RuntimeTable} (unused : definesAny (unusedSymbols omitted) program = false)
    (kind : RuntimeTable) (other : kind ∈ omitted)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} :
    RouteTable.CallsAt (.fixed kind) need program runtime ghost gives good := by
  intro unit active ids P primitives ctx caller R closed
  refine TableCallsRefineAt.of_undefined ?_
  intro op id fd named member
  have listed : (CallFamily.fixed kind).symbol op ∈ unusedSymbols omitted :=
    List.mem_flatMap.mpr ⟨kind, other, List.mem_map_of_mem (kind.mem_all op)⟩
  exact not_mem_of_definesAny unused listed named
    (active.contains.mem member (.table ((CallFamily.fixed kind).symbol_mem_tableSymbols op) named))

/-- A returning panic increases the count of its default argument and
releases the message under the same invariant as the caller. -/
theorem panics (facts : Preserved held) (framed : ghost.Framed) :
    RouteTable.CallsAt (.fixed .panics) need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  intro unit active ids P primitives ctx caller R closed
  cases on : need.drops && need.arrays with
  | false =>
    exact .of_undefined fun op id fd named member =>
      Bool.false_ne_true (on.symm.trans (active.enabled op id fd named member))
  | true =>
    obtain ⟨drops, arrays⟩ := Bool.and_eq_true_iff.mp on
    exact PanicCall.callsRefineAt (reading := _) active.nodup active.defined active.contracts
      (by intro ids; exact (facts.step (ids := ids) framed.headed).increment (ids := ids))
      (facts.releases framed drops)
      (fun op id fd named member _ _ _ h =>
        ((h.1.reads arrays).2 (active.used op rfl id fd named member)).1) closed

/-- The same body invariant is available at every declared ordinary table
call, including operations in helpers and all interleaved foreign calls. -/
theorem tables (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) {skip : List RuntimeTable}
    (contains : ∀ k ∈ omitted, k ∈ skip)
    (unused : definesAny (unusedSymbols skip) program = false)
    (kind : CallFamily) :
    RouteTable.CallsAt kind need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  cases kind with
  | foreign op => exact facts.foreign framed on op
  | fixed kind =>
    cases kind with
    | bytes => exact bytes
    | writes => exact facts.writes framed.headed
    | numbers => exact facts.numbers framed
    | refs => exact facts.refs framed on
    | waits => exact facts.waits framed on
    | stringWrites => exact facts.stringWrites framed.headed
    | freshBytes => exact facts.conversions framed (RouteNeeds.survives_iff.mp on).1
    | panics => exact facts.panics framed
    | _ => exact absent unused _ (contains _ (by decide +kernel))

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
