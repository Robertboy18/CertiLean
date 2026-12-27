/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Owned

/-!
# The line route's claim of a body with owned releases or `cases` blocks, by spines

The counted route of `certilean` (`certifyClosure`, `Tactic/Certify/Counted.lean`) states
the claim of a line-route body at the inline-closure header that releases owned parameters, or
applies a closure before its `cases` part, by
`Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines`, whose body premise is
`ClosureCasesReadyOn … [] applies [] false spines` and whose claim is
`ModuleEntryClosureSpinesRefines … spines …`:

* `casesReadyWith type`: the body premise `ClosureCasesReadyOn … [] false spines` read as
  `ClosureCasesReadyWith`, its abbreviation at `spines = []`, so the route reads its arguments
  at the positions of `ClosureCasesReadyWith`; every other type unchanged (at spines, the type of
  the body theorem stays `ClosureCasesReadyOn …`);
* `noSpines`: the empty list of spines, the claim's argument when the body projects no field;
* `ownedOfSpines proof`: at no spine, the claim `ModuleEntryClosureOwnedRefines …` of a proof of
  `ModuleEntryClosureSpinesRefines … []` (`ModuleEntryClosureSpinesRefines.owned`), with its type.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The type `ClosureCasesReadyOn … paps applies kinded tails spines …` (28 arguments, the last
the exit mode) as `ClosureCasesReadyWith … paps applies …` (its arguments without `kinded`,
`tails`, `spines` and `contracts`), which is the same type at `kinded = []`, `tails = false`,
`spines = []` and `contracts = false`; any other type unchanged. -/
def casesReadyWith (type : Expr) : Expr :=
  if type.isAppOfArity ``ClosureCasesReadyOn 28 && type.getAppArgs[27]!.isConstOf ``Bool.false then
    mkAppN (mkConst ``ClosureCasesReadyWith)
      (type.getAppArgs.extract 0 17 ++ type.getAppArgs.extract 21 27)
  else type

/-- The empty list `[] : List (FVarId × List Nat)` of spines. -/
def noSpines : MetaM Expr := do
  mkListLit (← mkAppM ``Prod #[mkConst ``FVarId, ← mkAppM ``List #[mkConst ``Nat]]) []

/-- The proof `ModuleEntryClosureSpinesRefines.owned proof` of the claim
`ModuleEntryClosureOwnedRefines …` from a proof `proof` of `ModuleEntryClosureSpinesRefines … []`,
and that claim. -/
def ownedOfSpines (proof : Expr) : MetaM (Expr × Expr) := do
  let owned ← mkAppM ``ModuleEntryClosureSpinesRefines.owned #[proof]
  return (owned, ← instantiateMVars (← inferType owned))

end CertiLean.Tactic.Certify.Counted
