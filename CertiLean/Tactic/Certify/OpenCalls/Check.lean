/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Run

/-!
# Finite interface checks

Check the table and the external declarations by reduction. These checks
involve neither the source relation of an import nor the runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

/-- Reject duplicate operation names and overrides of built-in semantics. -/
def available (items : List Import) : Bool :=
  ToClight.namesNodupCheck (items.map Import.name) &&
    items.all fun item => decide (item.name ∉ Source.primNames) &&
      decide (item.name ∉ CertiLean.Runtime.Primitives.tableNames)

/-- Build a table only after the complete name check succeeds. -/
def checked (items : List Import) (ok : available items = true) : Imports where
  items := items
  unique := ToClight.namesNodupCheck_iff.mp (Bool.and_eq_true_iff.mp ok).1
  fresh := by
    have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    intro item mem
    simpa using each item mem

/-- Verify the return type, parameter types and calling convention at the
program's actual lookup for each symbol. -/
def Imports.check (i : Imports) (program : CheckedProgram) : Bool :=
  i.items.all fun item =>
    (!item.unprototyped || item.arguments.isEmpty && item.dropped.all id) &&
      decide (functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier item.symbol) = some item.target)

/-- The lookup check covers every index that a body witness can use. -/
theorem Imports.linked_of_check (i : Imports) (program : CheckedProgram)
    (ok : i.check program = true) : i.Linked program :=
  fun op => of_decide_eq_true
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (i.get op) (List.get_mem _ op))).2

/-- Exclude every built-in table operation from the open table. -/
theorem Imports.not_builtin (i : Imports) (impl : i.Index → Implementation) :
    ∀ op, (i.table impl).name op ∉ CertiLean.Runtime.Primitives.tableNames :=
  fun op => (i.outside op).2

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
