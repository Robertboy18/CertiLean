/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Generate
public import CertiLean.Tactic.Certify.CheckedTable.Startup

/-!
# Specializing the checked file to the initialized heap
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Meta
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Read the actual scalar and storage switches from the initialization
configuration. Kernel conversion verifies the remaining filled switches. -/
def Prepared.coversFile (p : Prepared) (more : Expr) : MetaM Expr := do
  let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
  let flags := mkApp (mkConst ``RouteConfig.toRouteNeeds) more
  let field (name : Name) := mkApp (mkConst name) flags
  let proof := mkAppN (mkConst ``CheckedTable.File.extendsFilled)
    #[need, field ``RouteNeeds.scalars, field ``RouteNeeds.stringWrites, field ``RouteNeeds.floats,
      mkApp (mkConst ``RouteConfig.byteWrites) more, RunCheck.trueRefl, RunCheck.trueRefl]
  let expected := mkApp2 (mkConst ``RouteConfig.Extends) more need
  unless ← isDefEq (← inferType proof) expected do
    throwError "expected a filled initializer configuration covering the checked file"
  return proof

/-- Specialize a checked reader's graph proof to the file's own entries.
The same implication on storage switches serves fresh and installed code maps. -/
def Prepared.readerStep (p : Prepared) (ns rule : Name) (more ids : Expr) : MetaM Expr := do
  return mkAppN (mkConst rule)
    #[p.first, p.file, p.first, p.targets.askedE, mkConst (ns ++ `verified),
      more, ids, ← p.coversFile more]

end CertiLean.Tactic.Certify.TableRoute
