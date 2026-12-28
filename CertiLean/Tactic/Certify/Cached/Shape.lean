/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Cached.Reader

/-! # Identifiers of a candidate lowered getter -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

/-- The identifiers and optional skip of a candidate lowered getter. They
are checked against the entire entry body when constructing `Getter`. -/
structure Shape where
  label : Clight.Ident
  dest : Clight.Ident
  tmp : Clight.Ident
  skip : Bool

/-- Read the label, local and call destination from the emitted statement. -/
def shape? (fn : Clight.Function) : Option Shape := do
  let .label label (.sequence (.sequence (.sequence _ (.call (some tmp) _ _))
    (.assign (.variable dest _) _)) tail) := fn.body | none
  return ⟨label, dest, tmp, match tail with | .sequence .. => true | _ => false⟩

/-- The initializer function at a candidate index. `ObjectColdRead` separately
requires a proof of the symbol lookup for this function. -/
def initializerAt? (input : Closing.Input) (index : Nat) : Option Clight.Function := do
  let (_, .function (.internal fn)) ← input.evaluation.lowered.definitions[index]? | none
  return fn

end CertiLean.EndToEnd.Cached
