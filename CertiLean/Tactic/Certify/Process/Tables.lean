/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Tables
public import CertiLean.Tactic.Certify.Process.Scheduled
public import CertiLean.Tactic.Certify.Process.Data
public import CertiLean.Tactic.Certify.Process.Arrays

/-!
# Ordinary checked table operations through the strengthened tie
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

/-- Operations whose C declarations are outside this strengthened route.
The generator checks their absence, including unused C declarations. -/
def omitted : List RuntimeTable :=
  [.floats, .ip, .scalars, .names, .panics, .stringTests, .arrayMarks,
    .allocations, .owners, .promises]

/-- Resolve every spelling using that operation's actual table. -/
def unusedSymbols : List String :=
  omitted.flatMap fun kind => kind.all.map (CallFamily.fixed kind).symbol

/-- A checked absence in the program rules out the corresponding call
in each contained C unit. -/
theorem absent (unused : definesAny unusedSymbols program = false)
    (kind : RuntimeTable) (other : kind ∈ omitted)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} :
    RouteTable.CallsAt (.fixed kind) need program runtime ghost gives good :=
  AtBlocks.Preserved.absent (omitted := omitted) unused kind other

/-- The same body invariant is available at every declared ordinary table
call, including operations in helpers and all interleaved foreign calls. -/
theorem tables (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) (unused : definesAny unusedSymbols program = false)
    (kind : CallFamily) :
    RouteTable.CallsAt kind need program runtime ghost.headed gives
      (Tie focus need code (RouteStrings program) ghost.headed initial) := by
  refine (preserved focus).tables framed on (skip := omitted) ?_ unused kind
  intro k present
  cases k <;> simp [AtBlocks.Preserved.omitted, omitted] at present ⊢

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
