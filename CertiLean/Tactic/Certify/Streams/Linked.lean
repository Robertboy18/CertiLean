/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Check
public import CertiLean.Tactic.Certify.CheckedTable.Linked

/-!
# Checking the enabled stream declarations

The caller file itself selects which of the three externs are declared.
The check compares those definitions with the getter prototypes. Their
declarations are independent of the runtime choice of thread-local slots.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

/-- The complete stream table for file layout and declaration checks. -/
def channels : List StreamChannel := [.stdin, .stdout, .stderr]

/-- Every stream channel is included in the check. -/
theorem all (ch : StreamChannel) : ch ∈ channels := by
  cases ch <;> simp [channels]

/-- A present definition enables its binding. The check will still reject
an internal function or a declaration with the wrong C prototype. -/
def enabled (program : CheckedProgram) (ch : StreamChannel) :=
  CheckedTable.enabled program StreamChannel.symbol ch

/-- A single evaluated equality checks every enabled definition. -/
def Matches (program : CheckedProgram) (slots : StreamChannel → Block) : Prop :=
  channels.map (CheckedTable.definition program StreamChannel.symbol) =
    channels.map (bindings slots (enabled program)).fundef

/-- A checked table lists the actual extern prototypes in the file. -/
theorem linked_of_check {program : CheckedProgram} (checked : ∀ slots, Matches program slots) :
    ∀ slots, Linked program slots (enabled program) :=
  fun slots => CheckedTable.linked_of_check (symbol := StreamChannel.symbol)
    (entry := entry slots) (used := enabled program) all (checked slots)

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
