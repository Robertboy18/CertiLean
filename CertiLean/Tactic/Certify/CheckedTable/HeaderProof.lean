/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish

/-!
# The ordinary calls of a file with additional contracts

When the recorded program has header functions, keep the entire
selection of the ordinary counted route. Its function map uses only
those selected contracts, even if additional calls have been checked.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

namespace Prepared

/-- The default application relation for a file without closure calls. -/
def application (p : Prepared) : Expr :=
  let small := mkApp2 (mkConst ``CheckedTable.File.smallTags) p.first p.file
  mkApp (mkConst ``CertiLean.Runtime.Primitives.applyClosure)
    (mkApp (mkConst ``Source.Model.primsAt) small)

/-- Check the root's actual C function against the selected target map. -/
def lookup (p : Prepared) : MetaM Expr :=
  mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.Function)
    (mkApp (mkConst ``Closing.Input.function) p.first))

/-- Array stores with a runtime bounds check have a separate contract.
Keep the standard list unmodified when the file has no such store. -/
def ordinaryEntries (p : Prepared) (stores : Bool) : MetaM Expr :=
  if stores then Answers.appended #[p.targets.askedE, mkConst ``OwnedCall.entries]
  else pure p.targets.askedE

/-- Instantiate the table and function map at the selected contracts.
The recorded table prototypes and the kernel's test that none of the
definitions shadows a table name provide the file facts. -/
def headerProofAt (p : Prepared) (scope : CountedRoute.MapScope) (stores : Bool)
    (rt : Answers.Runtime) (gives defined : Expr) :
    MetaM (Expr × Expr) := do
  let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
  let excluded ← p.excludedAt stores
  let members := mkApp2 (mkConst ``CheckedTable.File.members) p.first p.file
  let inputs := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Closing.Input) p.first members
  let checked := mkAppN (mkConst ``ExternsReady.mk)
    #[gives, need, rt.program, rt.base, inputs, excluded,
      mkApp (rt.fact ``RouteRuntime.tables) RunCheck.trueRefl,
      mkApp (rt.fact ``RouteRuntime.arrays) RunCheck.trueRefl, defined,
      mkApp2 (mkConst ``declaresTable_eq_false) inputs CountedRoute.falseE]
  let tables := mkAppN (mkConst ``ExternsReady.unit)
    #[gives, need, rt.base, p.first, members, excluded, checked]
  let proof ← rt.asking rt.externs p.targets.askedE
  let ordinary := { rt with proof, asked := p.targets.askedE }
  let (map, _) ← p.targets.functionsFor scope (.ofRuntime ordinary) need gives excluded tables
    (← p.targets.notExtern)
  -- Restore the ownership family without excluding any call from body checking.
  let available ← if stores then do
      let excluded := mkApp2 (mkConst ``CheckedTable.File.excluded) p.first p.file
      pure <| mkAppN (mkConst ``StoreTables.checked)
        #[gives, need, rt.base, p.first, members, excluded, tables, RunCheck.trueRefl,
          ← rt.contracts (mkConst ``OwnedCall.entries)]
    else pure tables
  return (available, map)

/-- The table and header facts with the original body exclusions. -/
def headerProofFor (p : Prepared) (scope : CountedRoute.MapScope)
    (rt : Answers.Runtime) (gives defined : Expr) :
    MetaM (Expr × Expr) :=
  p.headerProofAt scope false rt gives defined

/-- The standard table and header facts at the ordinary counted invariant. -/
def headerProof (p : Prepared) (rt : Answers.Runtime) (gives defined : Expr) :
    MetaM (Expr × Expr) :=
  p.headerProofFor .ordinary rt gives defined

end Prepared

end CertiLean.Tactic.Certify.TableRoute
