/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithDropsTail
public import CertiLean.Contract.Rows.Nat.ArithFieldsTail
public import CertiLean.Tactic.Certify.Route.NumberTail

/-! # Transport checked drops to the original dispatcher at reached heaps -/

public section

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.EndToEnd
open CertiLean.EndToEnd.Closing.Input
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Reuse the self-tail witness. All ordinary calls still have to pass
the body check after adding this module's own function to the map. -/
private def soloProof (a : Array Expr) : MetaM Expr := do
  let singleton ← mkListLit (mkConst ``Closing.Input) [a[0]!]
  let functions := mkAppN (mkConst ``contractModuleFunctionsNat)
    #[a[0]!, singleton, a[2]!, a[4]!, a[6]!, a[7]!, a[9]!]
  let env ← getEnv
  let checks := a[12]!.replace fun e => do
    let some n@(.str _ "body_ready") := e.constName? | none
    (env.find? n).bind (·.value? true)
  let replay := checks.replace fun e =>
    if e.isAppOf ``contractCellFunctions then some functions else none
  return mkAppN (mkConst ``CalleeEntryReady.soloNumbers)
    (a.extract 0 12 ++ #[replay] ++ a.extract 13 16 ++ #[← mkEqRefl a[11]!])

/-- Use the original statement's program, runtime and argument selection. -/
private def numberType (original runs : Expr) : MetaM Expr := do
  let pre := (← inferType runs).getAppArgs[8]!
  mkExpectedTypeHint runs (mkAppN original.getAppFn (original.getAppArgs.set! 8 pre))

/-- Reuse the checked callees, line checks and external table. A module
without tail calls can lack the two name checks. Decide them in the kernel. -/
def numberReplay (original proof : Expr) : MetaM Expr := do
  let (rule, a) := proof.getAppFnArgs
  if (rule == ``CalleeEntryReady.countedDropsNatArithTailCallRefines_linked && a.size == 17) ||
      (rule == ``CalleeEntryReady.deepSetsNatArithTailCallRefines_linked && a.size == 20) then
    return ← numberType original (← soloProof a)
  -- Locate the callee check in each public theorem. A field-set certificate
  -- and a big-result certificate use the same body and line checks.
  let (first, table, tails, lemma) ← match rule with
    | ``CalleeEntryReady.countedDropsNatAbsCallRefines =>
      pure (16, true, false, ``CalleeEntryReady.absNatNumbers)
    | ``CalleeEntryReady.countedDropsNatAbsIntCallRefines =>
      pure (18, true, false, ``CalleeEntryReady.absNumbers)
    | ``CalleeEntryReady.countedDropsNatCallIntArithModuleCallRefines_linked =>
      pure (14, true, false, ``CalleeEntryReady.intNumbers)
    | ``CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked =>
      pure (12, true, false, ``CalleeEntryReady.convertedNumbers)
    | ``CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked =>
      pure (12, true, true, ``CalleeEntryReady.convertedNumbers)
    | ``CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked =>
      pure (16, false, false, ``CalleeEntryReady.convertedNumbers)
    | ``CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked =>
      pure (12, false, false, ``CalleeEntryReady.convertedNumbers)
    | ``CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked =>
      pure (12, false, true, ``CalleeEntryReady.convertedNumbers)
    | ``CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked =>
      pure (14, false, false, ``CalleeEntryReady.natNumbers)
    | ``CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked =>
      pure (14, false, true, ``CalleeEntryReady.natNumbers)
    | _ => throwError "expected a counted arithmetic module"
  let big := first + (if tails then 7 else 5)
  let last := a.size - 6
  unless last > big && (!table || last == big + 4) do throwError "unexpected module shape"
  let abs := lemma == ``CalleeEntryReady.absNatNumbers || lemma == ``CalleeEntryReady.absNumbers
  let params := if abs || lemma == ``CalleeEntryReady.intNumbers then a.extract 0 first
    else if first == 12 then
      -- The closed dispatcher is implicit in these theorems.
      a.extract 0 7 ++
        #[mkApp (mkConst ``dispatcher) (mkApp (mkConst ``Closing.Input.program) a[0]!),
          mkConst ``dispatcherIds, mkApp (mkConst ``numericScalar) a[0]!] ++ a.extract 7 first
    else
      -- The base and projection identifiers precede the selection. Omit
      -- the final drops flag. The kernel verifies the counted body type.
      a.extract 0 5 ++ a.extract 8 10 ++ a.extract 5 8 ++ a.extract 10 (first-1)
  let calls := mkAppN (mkConst lemma) (params.push a[first+1]!)
  let mut value := mkAppN (mkConst ``numberReached)
    ((← inferType calls).getAppArgs ++ #[calls, toExpr table, toExpr tails, a[first]!, a[first+1]!])
  unless tails do
    for _ in [:2] do
      let .forallE _ p _ _ ← inferType value | throwError "expected a name check"
      value := mkApp value (← mkDecideProof p)
  -- Replace the big-result check by release facts from the allocation history.
  value := mkAppN value (a.extract (first+2) big)
  let .forallE _ enabled _ _ ← inferType value | throwError "expected the table requirements"
  let evidence ← forallBoundedTelescope enabled (some 1) fun xs goal => do
    let h ← if table then
        let mut outside := a[big+3]!
        if abs then outside ← mkAppM ``absOutside #[a[10]!, outside]
        mkAppM ``And.intro #[a[big+1]!, ← mkAppM ``And.intro #[a[big+2]!, outside]]
      else pure (mkApp2 (mkConst ``False.elim [0]) goal
        (mkApp (mkConst ``Bool.false_ne_true) xs[0]!))
    mkLambdaFVars xs h
  let runs := mkAppN (mkApp value evidence) (a.extract last a.size)
  numberType original runs

end CertiLean.Tactic.Certify
