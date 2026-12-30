/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Heap.DeleteGuard
public import Lean.Elab.Term

/-! # Specializing a deletion rule to its original signature

The proofs with and without scalar reads share a body. At the original policy,
keep the original predicate names in the public statements. Lean checks the
specialized proofs against those statements by definitional equality.
-/

@[expose] public section

namespace CertiLean.Runtime.InPlaceAt

open Lean Elab Term

/-- Infer the type at `fieldReads := false` and fold just the two public
predicates. This keeps every other binder and its dependencies unchanged. -/
scoped elab "in_place_type% " rule:ident : term => do
  let decl ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo rule)
  let .forallE _ (.const ``DeleteReads _) body _ := decl.type
    | throwError "{rule} must start with the field-read switch"
  let mode := mkApp (mkConst ``DeleteReads.fields) (mkConst ``false)
  return (body.instantiate1 mode).replace fun e =>
    match e with
    | .app (.const ``InPlaceAtWith _) arg => if arg == mode then some (mkConst ``InPlaceAt) else none
    | .app (.const ``declsInPlaceWith _) arg => if arg == mode then some (mkConst ``declsInPlace) else none
    | _ => none

end CertiLean.Runtime.InPlaceAt
