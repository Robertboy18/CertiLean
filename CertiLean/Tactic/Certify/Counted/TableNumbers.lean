module

public import CertiLean.Tactic.Certify.Counted.Index

/-! # Table checks with proved identifier numbers -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EndToEnd

/-- Check the same function entries as `tablesCheck`, using a separate list of numbers. -/
def tablesNumberCheck (present : List TableKey) (entries : List (Clight.Ident × Clight.GlobDef))
    (numbers : List Nat) : Bool :=
  (entries.zip numbers).all fun (entry, n) => match entry.2 with
    | .function _ => (tableKeys n).all present.contains
    | _ => true

/-- Exact equality with the identifier projection guarantees that the zip
reaches every entry and checks the number of that entry. -/
theorem tablesCheck_of_numbers {present : List TableKey}
    {entries : List (Clight.Ident × Clight.GlobDef)} {numbers : List Nat}
    (same : (entries.map Prod.fst).map Clight.Positive.number = numbers)
    (checked : tablesNumberCheck present entries numbers = true) :
    tablesCheck present entries = true := by
  subst numbers
  rw [tablesNumberCheck, List.map_map, ← List.map_prod_left_eq_zip] at checked
  apply List.all_eq_true.mpr
  intro entry mem
  exact List.all_eq_true.mp checked _ (List.mem_map_of_mem mem)

/-- The calculated table keys serve the original program and definition check.
The kernel verifies the numbers of the strings and definitions separately. -/
theorem TableFunctions.of_numbers {input : Closing.Input} (inline : input.inlineClosure = true)
    (whole : FileAndWords input) {e : Evaluation} (same : input.evaluation = e)
    {present : List TableKey} {strings numbers : List Nat}
    (strings_eq : (e.lowered.stringGlobals.map Prod.fst).map Clight.Positive.number = strings)
    (numbers_eq : (e.lowered.definitions.map Prod.fst).map Clight.Positive.number = numbers)
    (checked : tablesNumberCheck present (e.lowered.stringGlobals ++ e.lowered.definitions)
      (strings ++ numbers) = true) : TableFunctions input.program present := by
  refine TableFunctions.of_check inline whole same (tablesCheck_of_numbers ?_ checked)
  rw [List.map_append, List.map_append, strings_eq, numbers_eq]

end CertiLean.CompCert.V318.Concrete.Runtime
