/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report
import CertiLeanTest.Certify.WrapperTyped

/-!
# Tests for the wrapper claims under the assumption on the arguments

`List.all` forwards its list and its closure to the loop `List.all._redArg`, and certify proves it
on the closure wrapper route: `List.all.certified.refines_reached` states
`ClosureWrapperRootsRefines`, whose premise says that the values the wrapper forwards are spine
values (`ParametersSpines` on the forwarded arguments). Certify adds beside it
`List.all.certified.refines_reached_assumed` (`Tactic.Certify.Forward.addAssumedClaim`), the same
claim under the assumption `ArgumentsRepresent` at the table `List.all.certified.table` of `List`
and the argument types `[.any, .object 0, .any]` of the parameters, or under the old premise
(`ClosureWrapperRootsRefines.assumed`): the table covers the spines of the loop pulled back to the
parameters of the wrapper (`TypeTable.SpinesCovered`), which the kernel checks. It gives the old
claim again (`ClosureWrapperRootsRefines.of_assumed`), so no claim is weaker than before.

The report reads it (`claimTheorem`) with no premise on the arguments, and lists the assumption of
the claims it lists (`claimAssumptions`). The accumulator wrapper route (`getEntryGED`,
`AccumulatorWrapperRootsRefines.assumed`) is pinned in `AccumulatorWrapper.lean`.

A parameter has a type of the table only when the compiler passes it as `lean_object *`: the
wrappers `allIgnoring` and `allOrd` of the loop `allLoop` take a `Bool` and an `Ordering`, which
the compiler passes as unboxed `uint8_t` scalars, and their claims state the assumption at the type
`any` there and at the table of `List` alone.
-/

namespace CertiLeanTest.Certify.ForwardArguments

open Lean CertiLeanCertify CertiLean.EndToEnd CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.WrapperTypedTests (assumedText)

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean List.all

/-- The table of the claim is the layout of the two constructors of `List`: `nil` with no field,
`cons` with two object fields, the tail at spine position 1 a `List` again. -/
example : List.all.certified.table =
    [[({ tag := 0, objectFields := 0, usizeFields := 0, scalarBytes := 0 }, []),
      ({ tag := 1, objectFields := 2, usizeFields := 0, scalarBytes := 0 }, [(1, 0)])]] :=
  rfl

/-- `List.all.certified.refines_reached_assumed` gives `refines_reached` again. -/
example : type_of% @List.all.certified.refines_reached := by
  intro call code
  intros
  apply ClosureWrapperRootsRefines.of_assumed
  apply List.all.certified.refines_reached_assumed (call := call) (code := code) <;> assumption

/--
info: "List.all.certified.refines_reached_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``List.all.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms List.all.certified.refines_reached_assumed

/--
info: "List.all.certified.refines_counted_paths | (some #[]) | #[] | #[]"
-/
#guard_msgs in
#eval assumedText ``List.all.certified.refines_counted_paths

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms List.all.certified.refines_counted_paths

/-- The operational proof supplies the full claim with its original caller binders. -/
example : type_of% @List.all.certified.refines_reached_assumed := by
  intro call code
  intros
  apply CertiLean.EndToEnd.WrapperExecution.forward
  apply List.all.certified.refines_forwarded (call := call) (code := code) <;> assumption

/-- The claims of the certified function whose refinement theorem is `refines` that the report
lists beside the one it reads, `claimTheorem`, with the premises of each (`listedRoles`,
`listClaims`): of the principal claim, the claim the report reads and the claim from argument
trees (`claimTrees?`), as the report lists them. -/
def listedText (refines : Name) : MetaM (Array (String × Name × Option (Array String))) := do
  let env ← getEnv
  let selected := claimTheorem env refines
  let trees := refines.appendAfter "_trees"
  let roles := [("wrapper", refines), ("reached", selected)] ++
    ((claimTrees? refines #[trees]).toList.filter env.contains).map ("trees", ·)
  let rows ← listClaims ``List.all (← takenBy ``List.all) (listedRoles roles selected)
  return rows.map fun row => (row.role, row.claim, row.reading.premises?)

/--
info: #[("wrapper", `List.all.certified.refines, some #["ClosureEntryPre on forwarded arguments"]),
  ("trees", `List.all.certified.refines_trees,
    some
      #["ArgumentTree.Spine on the trees at the forwarded spines",
        "ParametersTyped on the arguments laid out from the trees"])]
-/
#guard_msgs in
#eval listedText ``List.all.certified.refines

/-- The argument types at which the statement of `name` states the assumption
`ArgumentsRepresent`, each `any` or `object i` at the type `i` of its table; `none` when it states
no such assumption. -/
def assumedTypes (name : Name) : CoreM (Option (List String)) := do
  let some info := (← getEnv).find? name | return none
  let some represent := info.type.find? (·.isAppOfArity ``ArgumentsRepresent 4) | return none
  let some (_, types) := (represent.getArg! 1).listLit? | return none
  return some <| types.map fun type =>
    match type.getAppFn.constName?, type.getAppArgs.toList with
    | some ``ArgumentType.object, [index] => s!"object {(index.nat?.map toString).getD "?"}"
    | some (.str _ constructor), [] => constructor
    | _, _ => "?"

/-- info: some ["any", "object 0", "any"] -/
#guard_msgs in
#eval assumedTypes ``List.all.certified.refines_reached_assumed

/-- Whether `p` holds of every element of the list. -/
def allLoop {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allLoop p xs

/-- `allLoop`, with a `Bool` parameter that it does not read. -/
def allIgnoring {α : Type} (_flag : Bool) (p : α → Bool) (xs : List α) : Bool := allLoop p xs

/-- `allLoop` at `Nat`, with an `Ordering` parameter that it does not read. -/
def allOrd (_order : Ordering) (xs : List Nat) (p : Nat → Bool) : Bool := allLoop p xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allIgnoring
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allOrd

-- The `Bool` and the `Ordering` have the type `any`, and the table has the type `List` alone.
/-- info: some ["any", "any", "any", "object 0"] -/
#guard_msgs in
#eval assumedTypes ``allIgnoring.certified.refines_reached_assumed
/-- info: some ["any", "object 0", "any"] -/
#guard_msgs in
#eval assumedTypes ``allOrd.certified.refines_reached_assumed
example : allIgnoring.certified.table = List.all.certified.table := rfl
example : allOrd.certified.table = List.all.certified.table := rfl

/--
info: "CertiLeanTest.Certify.ForwardArguments.allIgnoring.certified.refines_reached_assumed | (some #[]) | #[] | #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval assumedText ``allIgnoring.certified.refines

end CertiLeanTest.Certify.ForwardArguments
