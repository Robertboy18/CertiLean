/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Covered.Module
import CertiLean.Tactic.Certify.Covered.Route
import CertiLeanTest.Certify.CountedProjection
import CertiLeanTest.Certify.ModuleCountedHeader
import CertiLeanTest.Heap.CheckedDecRun
import CertiLeanTest.Heap.OwnedCallCovered

/-!
# The covered claim of a module of inputs

`dropOption.certified.covered_refines`, added by the command `covered_refines% dropOption 2 0`:
`Closing.Input.coveredEntryRefines` at the recorded input of `dropOption` (`Heap.CheckedDecRun`),
its inline-closure header, the profile `BodyProfile.header` of its certificate, the empty call
table and the module of that one input. The generated body, a nonpersistent `dec` of the owned
`Option` parameter followed by the return of the scalar parameter, passes `checkCoveredBody` on
its two owned parameters with fuel 2 and budget 0 (one kernel evaluation); its name is no modeled
extern and its parameters are distinct (decided). So `dropOption` has a counted signature with its
declaration, its Clight function and cost 0 at which `CoveredEntryRefines` holds. With fuel 1 the
kernel rejects the check and the command adds nothing.

`Step.value.certified.covered_refines` and `Window.start.certified.covered_refines` (two recorded
inputs of `Certify.CountedProjection`, bodies `let x := oproj[i] s; inc x; return x` on a borrowed
parameter: the increment makes `x` owned and the return consumes it), by `covered_refines% _ 4 1`:
the covered claim at cost 1, the increment of the projected field paid from the budget.

Outside the command stays a body with a call: `callFirst` of `Certify.ModuleCountedHeader` (`let r
:= firstOf p; return r`, certified by the module route) is rejected (fuel 8, budget 8), since the
empty call table has no target for `firstOf`, the first node; its covered claim needs the inputs of
both members of its C file.

`fieldOfOwned_coveredEntryRefines`: the claim of the covered route `CoveredEntryRefines` of
`fieldOfOwned` at its signature in the covered module `fieldOfOwned_coveredModule`
(`CoveredModule.coveredEntryRefines`), for every base runtime interface: an owning call followed
by a `dec`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLeanTest.Heap.CheckedDecRun
open CertiLeanTest.Heap.OwnedCall
open CertiLeanTest.Heap.OwnedCallCovered
  (basePrimitives fieldOfOwnedSignature fieldOfOwned_coveredModule signatures_fieldOfOwned)

namespace CertiLeanTest.Heap.CoveredMembers

/--
error: covered_refines%: the kernel rejects checkCoveredBody on the body of
CertiLeanTest.Heap.CheckedDecRun.dropOption with fuel 1 and budget 0
-/
#guard_msgs (whitespace := lax) in
covered_refines% dropOption 1 0

covered_refines% dropOption 2 0

covered_refines% CertiLean.Tactic.CountedProjectionTests.Step.value 4 1

covered_refines% CertiLean.Tactic.CountedProjectionTests.Window.start 4 1

/--
error: covered_refines%: the kernel rejects checkCoveredBody on the body of
CertiLean.Tactic.ModuleCountedHeaderTests.callFirst with fuel 8 and budget 8
-/
#guard_msgs (whitespace := lax) in
covered_refines% CertiLean.Tactic.ModuleCountedHeaderTests.callFirst 8 8

/-- The claim of the covered route holds for `fieldOfOwned` at its signature, over the reference
count layer of every base runtime interface (`CoveredModule.coveredEntryRefines`). -/
theorem fieldOfOwned_coveredEntryRefines (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked) :
    CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      fieldDeclarations `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
      (fieldOfOwnedSignature (RefCountRuntimeLayer.extend base)) :=
  (fieldOfOwned_coveredModule base constructorLayer setterLayer).coveredEntryRefines
    (signatures_fieldOfOwned (RefCountRuntimeLayer.extend base))

-- The fuel and budget of the check on a body (`CoveredRoute.fuel`, `CoveredRoute.budget`): an
-- increment by 2 after a call of a function of cost 3, then the return.
#guard
  let body : Code .impure :=
    .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [], value := .fap `g #[] }
      (.inc ⟨`y⟩ 2 true false (.return ⟨`y⟩))
  Tactic.Certify.CoveredRoute.fuel body == 3 &&
    Tactic.Certify.CoveredRoute.budget (fun name => if name == `g then 3 else 0) body == 5

-- The costs of a module (`CoveredRoute.costs?`): `g` increments by 2, `f` calls `g` once, so `f`
-- costs 2; a member that calls itself has no costs.
#guard
  let call (name : Name) : Code .impure :=
    .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
           value := .fap name #[.fvar ⟨`x⟩] } (.return ⟨`y⟩)
  let g : Code .impure := .inc ⟨`x⟩ 2 true false (.return ⟨`x⟩)
  (match Tactic.Certify.CoveredRoute.costs? [(`f, call `g), (`g, g)] with
    | some costs => costs `f == 2 && costs `g == 2
    | none => false) &&
    (Tactic.Certify.CoveredRoute.costs? [(`h, call `h)]).isNone

-- The candidates of the covered route (`CoveredRoute.candidate`): the module of `f` and `g` above
-- is one; `f` alone is not (`g` is no member), nor a body with `dec x 2`.
#guard
  let call : Code .impure :=
    .let { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
           value := .fap `g #[.fvar ⟨`x⟩] } (.return ⟨`y⟩)
  let g : Code .impure := .inc ⟨`x⟩ 2 true false (.return ⟨`x⟩)
  let dec2 : Code .impure := .dec ⟨`x⟩ 2 true false none (.return ⟨`z⟩)
  Tactic.Certify.CoveredRoute.candidate [(`f, call), (`g, g)] &&
    !Tactic.Certify.CoveredRoute.candidate [(`f, call)] &&
    !Tactic.Certify.CoveredRoute.candidate [(`d, dec2)]

-- A store of scalar data (`sset`) and a `USize` store (`uset`) add one step of fuel each, cost
-- nothing and are taken (`CoveredRoute.nodesTaken`); a store of a tag (`setTag`) is not.
#guard
  let body : Code .impure :=
    .sset ⟨`x⟩ 1 0 ⟨`y⟩ (.const ``UInt8 []) (.uset ⟨`x⟩ 1 ⟨`z⟩ (.return ⟨`x⟩))
  Tactic.Certify.CoveredRoute.fuel body == 3 &&
    Tactic.Certify.CoveredRoute.budget (fun _ => 0) body == 0 &&
    Tactic.Certify.CoveredRoute.nodesTaken (fun _ => false) body &&
    !Tactic.Certify.CoveredRoute.nodesTaken (fun _ => false) (.setTag ⟨`x⟩ 1 (.return ⟨`x⟩))

#print axioms dropOption.certified.covered_refines
#print axioms CertiLean.Tactic.CountedProjectionTests.Step.value.certified.covered_refines
#print axioms CertiLean.Tactic.CountedProjectionTests.Window.start.certified.covered_refines
#print axioms fieldOfOwned_coveredEntryRefines

end CertiLeanTest.Heap.CoveredMembers
