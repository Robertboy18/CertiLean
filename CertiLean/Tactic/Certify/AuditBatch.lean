/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.MonadEnv
import all Lean.Util.CollectAxioms

/-! # One axiom traversal for a family of generated proofs -/

namespace CertiLean.Tactic.Axioms

open Lean

/-- Use the traversal that Lean 4.37 uses to export its axiom table. A single
state shares the recursive dependency checks across all names in this request.
No result is retained after the request or shared across environments. -/
public def together (env : Environment) (names : List Name) : Array Name :=
  let table := exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  CollectAxioms.runM (env.setExporting false) do
    let mut used := #[]
    for name in names do
      for ax in ← CollectAxioms.collectAndGet table.find? name do
        unless used.contains ax do used := used.push ax
    return used

end CertiLean.Tactic.Axioms
