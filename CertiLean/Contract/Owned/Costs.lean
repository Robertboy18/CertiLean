/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CostBounds
public import CertiLean.Contract.Counted.OwnedClaim

/-!
# The module checks of the owned-locals flow

* `OwnedFlow.costsCheck P costs fuel`: every declaration of `P` with code passes `ownedFlowCheck`
  within `fuel` nodes on its owned parameters, at the tables `OwnedFlow.flagsOf P costs`, with the
  headroom `costs` of its name.
* `OwnedFlow.costsCheck_sound`: that check gives the premise `flowsChecked` of the owned-flow module
  claim, for every module, costs and fuel.
* `OwnedFlow.moduleCallTypesCheck context P`: every declaration of `P` with code passes
  `OwnedFlow.callTypesCheck` in the context `context` at the declaration, with the parameters and
  object types of `P` by name; `OwnedFlow.moduleCallTypesCheck_sound` gives the premise
  `callsTyped` of the owned-flow module claim, for every context and module.
* `OwnedFlow.costsTable? P fuel`: costs that the check can accept, found callees first: each of
  `P.length` rounds adds the declarations whose calls all name declarations of the table so far.
  It finds none when the calls of `P` have a cycle through a `let`, whose costs add up.
* `OwnedFlow.moduleCostsCheck P fuel`: `OwnedFlow.costsTable?` finds a table whose costs
  `OwnedFlow.costsCheck` accepts; `OwnedFlow.moduleCostsCheck_sound` gives that table, for every
  module and fuel.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF

/-- The owned parameters of the declaration `d`: the parameters that it does not borrow. -/
abbrev OwnedFlow.ownedParameters (d : Decl .impure) : List FVarId :=
  CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
    (d.params.toList.map (·.fvarId))

/-- `OwnedFlow.costsCheck P costs fuel`: every declaration of `P` with code has the
`ownedFlowCheck` headroom `costs` of its name within `fuel` nodes, on its owned parameters, at the
tables `OwnedFlow.flagsOf P costs`. -/
def OwnedFlow.costsCheck (P : List (Decl .impure)) (costs : Name → Nat) (fuel : Nat) : Bool :=
  P.all fun d => match d.value with
    | .code code =>
        decide (ownedFlowCheck (OwnedFlow.flagsOf P costs) fuel (OwnedFlow.ownedParameters d) code =
          some (costs d.name))
    | _ => true

/-- **`OwnedFlow.costsCheck` is sound**: every declaration of `P` with code has an
`ownedFlowCheck` headroom of the costs of its name, for every module, costs and fuel. -/
theorem OwnedFlow.costsCheck_sound {P : List (Decl .impure)} {costs : Name → Nat} {fuel : Nat}
    (checked : OwnedFlow.costsCheck P costs fuel = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∃ fuel, ownedFlowCheck (OwnedFlow.flagsOf P costs) fuel
        (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
          (d.params.toList.map (·.fvarId)))
        code = some (costs d.name) := by
  intro d member code value
  have holds := List.all_eq_true.mp checked d member
  rw [value] at holds
  exact ⟨fuel, of_decide_eq_true holds⟩

/-- `OwnedFlow.moduleCallTypesCheck context P`: every declaration `d` of `P` with code passes
`OwnedFlow.callTypesCheck` in the context `context` at `d` (its name and parameters), with the
parameters of the declarations of `P` by name and their object types `OwnedFlow.objectsOf P`. -/
def OwnedFlow.moduleCallTypesCheck (context : EmitC.Direct.Context) (P : List (Decl .impure)) :
    Bool :=
  P.all fun d => match d.value with
    | .code code =>
        OwnedFlow.callTypesCheck
          { context with currentFunction := d.name, currentParameters := d.params }
          (fun callee => (P.find? (·.name == callee)).map (·.params.toList))
          (OwnedFlow.objectsOf P) code
    | _ => true

/-- **`OwnedFlow.moduleCallTypesCheck` is sound**: every declaration of `P` with code passes
`OwnedFlow.callTypesCheck` in the context at it, for every context and module. -/
theorem OwnedFlow.moduleCallTypesCheck_sound {context : EmitC.Direct.Context}
    {P : List (Decl .impure)} (checked : OwnedFlow.moduleCallTypesCheck context P = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      OwnedFlow.callTypesCheck
        { context with currentFunction := d.name, currentParameters := d.params }
        (fun callee => (P.find? (·.name == callee)).map (·.params.toList))
        (OwnedFlow.objectsOf P) code = true := by
  intro d member code value
  have holds := List.all_eq_true.mp checked d member
  rw [value] at holds
  exact holds

/-- The costs of the table `table`: the cost of the first entry of a name, `0` at a name that no
entry has. -/
def OwnedFlow.costsOfTable (table : List (Name × Nat)) : Name → Nat :=
  fun name => (table.lookup name).getD 0

/-- One round of `OwnedFlow.costsTable?`: every declaration of `P` with code that the table
`table` has no entry for and whose `ownedFlowCheck` passes within `fuel` nodes at the borrow flags
of `P` restricted to the names of `table`, with its headroom. -/
def OwnedFlow.costsRound (P : List (Decl .impure)) (fuel : Nat) (table : List (Name × Nat)) :
    List (Name × Nat) :=
  let flags : Name → Option (List Bool × Nat) := fun name =>
    (table.lookup name).bind fun cost =>
      (OwnedFlow.flagsOf P fun _ => cost) name
  P.filterMap fun d =>
    if (table.lookup d.name).isSome then none
    else match d.value with
      | .code code =>
          (ownedFlowCheck flags fuel (OwnedFlow.ownedParameters d) code).map (d.name, ·)
      | _ => some (d.name, 0)

/-- `OwnedFlow.costsTable? P fuel`: a table of costs of the declarations of `P`, callees first,
after at most `P.length` rounds of `OwnedFlow.costsRound`, when it gives every declaration of `P`
an entry; `none` otherwise (a cycle of calls through a `let`, or a code that the check rejects). -/
def OwnedFlow.costsTable? (P : List (Decl .impure)) (fuel : Nat) : Option (List (Name × Nat)) :=
  let table := (List.range P.length).foldl
    (fun table _ => table ++ OwnedFlow.costsRound P fuel table) []
  if P.all fun d => (table.lookup d.name).isSome then some table else none

/-- `OwnedFlow.moduleCostsCheck P fuel`: `OwnedFlow.costsTable? P fuel` finds a table and
`OwnedFlow.costsCheck` accepts its costs `OwnedFlow.costsOfTable table` within `fuel` nodes. -/
def OwnedFlow.moduleCostsCheck (P : List (Decl .impure)) (fuel : Nat) : Bool :=
  match OwnedFlow.costsTable? P fuel with
  | some table => OwnedFlow.costsCheck P (OwnedFlow.costsOfTable table) fuel
  | none => false

/-- **`OwnedFlow.moduleCostsCheck` is sound**: it gives the table that `OwnedFlow.costsTable?`
finds, whose costs pass `OwnedFlow.costsCheck`, for every module and fuel. -/
theorem OwnedFlow.moduleCostsCheck_sound {P : List (Decl .impure)} {fuel : Nat}
    (checked : OwnedFlow.moduleCostsCheck P fuel = true) :
    ∃ table, OwnedFlow.costsTable? P fuel = some table ∧
      OwnedFlow.costsCheck P (OwnedFlow.costsOfTable table) fuel = true := by
  cases found : OwnedFlow.costsTable? P fuel with
  | none => simp only [OwnedFlow.moduleCostsCheck, found, Bool.false_eq_true] at checked
  | some table =>
      exact ⟨table, rfl, by simpa only [OwnedFlow.moduleCostsCheck, found] using checked⟩

namespace OwnedFlow

/-- Recompute costs from the same declarations, including the borrow flags
of callees that have not yet been visited. Unknown calls still fail. -/
private def nextCosts? (P : List (Decl .impure)) (fuel : Nat)
    (table : List (Name × Nat)) : Option (List (Name × Nat)) :=
  let flags := flagsOf P (costsOfTable table)
  P.mapM fun d => do
    match d.value with
    | .code code =>
      let cost ← ownedFlowCheck flags fuel (ownedParameters d) code
      return (d.name, cost)
    | .extern _ => return (d.name, 0)

/-- Search from zero headroom. Each round propagates a bound one call
further. The search is bounded independently of the program's run time.
An empty table assigns zero to every name. -/
@[no_expose] def inferCosts? (P : List (Decl .impure)) (fuel : Nat) : Option (List (Name × Nat)) :=
  CostBounds.solve? (fun t => costsCheck P (costsOfTable t) fuel) (nextCosts? P fuel) [] P.length

/-- Every module whose bodies pass at zero headroom is accepted, including
arbitrary cycles of calls transferring ownership without increments. -/
theorem inferCosts?_zero {P : List (Decl .impure)} {fuel : Nat}
    (zero : costsCheck P (fun _ => 0) fuel = true) :
    inferCosts? P fuel = some [] := by
  unfold inferCosts?
  rw [CostBounds.solve?.eq_def]
  exact ite_eq_left zero

/-- The checked table is independent of the search strategy. In particular,
`costsCheck_sound` supplies the flow premise of `ownedModuleCallRefinesChecked`. -/
theorem inferCosts?_checked {P : List (Decl .impure)} {fuel : Nat}
    {table : List (Name × Nat)} (found : inferCosts? P fuel = some table) :
    costsCheck P (costsOfTable table) fuel = true := by
  exact CostBounds.solve?_checked found

/-- Every successful search supplies one consistent signature for all
members. Each proof covers the actual arguments consumed at every call. -/
theorem inferCosts?_sound {P : List (Decl .impure)} {fuel : Nat}
    {table : List (Name × Nat)} (found : inferCosts? P fuel = some table) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      OwnedFlow (flagsOf P (costsOfTable table)) (costsOfTable table d.name)
        (ownedParameters d) code := by
  intro d mem code value
  obtain ⟨_, checked⟩ := costsCheck_sound (inferCosts?_checked found) d mem code value
  exact ownedFlowCheck_sound checked

end OwnedFlow

end CertiLean.CompCert.V318.Concrete.Runtime
