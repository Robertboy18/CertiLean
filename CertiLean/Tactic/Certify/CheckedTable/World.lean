/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Applications
public import CertiLean.Tactic.Certify.Built.CallbackGraphs

/-!
# Supplying callbacks from independent certificates

A world can supply the whole closure premise for a checked file.
The caller provides a common code map and the placement of closed terms.
For methods without pointers or once cells the latter is automatic.
No execution of a method is an input here.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input} {value : Name → SourceValue}
  {base : MpzGhost → Runtime.Interface}
  {w : HeaderWorld file.need input.program base} {codes : Name → Value}

/-- Caller worlds that have the file's stored objects have those read by
the methods too. Both sets use the same allocation and reserved globals. -/
def SharedTables (file : File input) (value : Name → SourceValue)
    (w : HeaderWorld file.need input.program base) : Prop :=
  ∀ ⦃reserved allocation memory⦄, file.warm value reserved allocation memory →
    w.Tables reserved allocation memory

/-- A method without stored objects calls for no extra placement facts. -/
theorem SharedTables.of_empty
    (plain : ∀ ⦃f⦄, w.functions f → f.pointers = [] ∧ f.cells = []) :
    file.SharedTables value w := by
  intro reserved allocation memory _ f member
  obtain ⟨pointers, cells⟩ := plain member
  unfold RouteFunction.Tables
  rw [pointers, cells]
  exact Closing.tablesWarm_mono _ _ _ _ _ (fun _ => False.elim)
    (Closing.emptyTables _ _ _ allocation memory)

/-- The applied functions use their own certified bodies, including
their internal calls and nested applications at smaller depths. -/
theorem callbacksOfWorld (named : w.Named codes) (tables : file.SharedTables value w)
    (depth : Nat) :
    file.Callbacks value base codes (w.calls depth) depth :=
  w.closuresRun named (Closing.tablesWarm_transport _ _ _ _ _)
    (Closing.tablesWarm_mono _ _ _ _ _) tables depth

/-- Independent certificates can be combined with additional callbacks
whose declared executions also obey the counted route. -/
theorem callbacksWithWorld (named : w.Named codes) (tables : file.SharedTables value w)
    {foreign : Nat → SourceCalls}
    (other : ∀ depth, file.Callbacks value base codes (foreign depth) depth) (depth : Nat) :
    file.Callbacks value base codes (w.callsWith foreign depth) depth :=
  w.closuresRunWith named (Closing.tablesWarm_transport _ _ _ _ _)
    (Closing.tablesWarm_mono _ _ _ _ _) tables other depth

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
