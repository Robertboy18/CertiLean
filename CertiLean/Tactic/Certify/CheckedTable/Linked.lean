/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module


public import CertiLean.Tactic.Certify.CheckedTable.File

/-!
# Checking the external prototypes of a table

A single equality compares each file declaration found by C symbol
with the binding of the corresponding operation. The file need not
declare operations it does not enable.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {Op : Type} {program : CheckedProgram} {ops : List Op}

/-- The declaration selected by a file's actual LP64 identifier. -/
def definition (program : CheckedProgram) (symbol : Op → String) (op : Op) :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier (symbol op))

/-- Enable an operation exactly when the file declares its symbol. -/
def enabled (program : CheckedProgram) (symbol : Op → String) (op : Op) :=
  (definition program symbol op).isSome

/-- Every selected external definition has exactly the checked prototype.
The proof does not need a decidable equality on the operations. -/
theorem linked_of_check {symbol : Op → String} {entry : Op → Contract.Entry}
    {used : Op → Bool} (all : ∀ op, op ∈ ops)
    (checked : ops.map (definition program symbol) =
      ops.map (fun op => if used op then some (entry op).fundef else none)) :
    ∀ op, used op = true →
      (LP64ClightContext.sourceIdentifier (symbol op), .function (entry op).fundef) ∈
        program.input.definitions := by
  intro op on
  apply mem_of_functionAt
  have found := List.map_inj_left.mp checked op (all op)
  simpa only [definition, on, ↓reduceIte] using found

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
