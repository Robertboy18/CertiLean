/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Report

/-!
# A source run of the initializers that is not proved

The claim after the initializers of a function has two parts: the calls and stores of the initializers
in C, and their run in the source. When certify does not prove the run, the claim for every terminating
run takes its place, or none when the initializers build closures. The report names the missing one and
the reason in both cases (`Entry.notAddedLines`).

The run goes through every object that an initializer returns, in at most 512 steps (`CellReplay.run`), and
the first list here is longer. The second is shorter, and certify proves its run. When one check of the kernel
has a smaller ceiling, one that only this run needs more than, the report names the check and its limit.
-/

namespace CertiLeanTest.Certify.InitializerRuns

open Lean Elab Command Meta CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- `n` copies of `x` before `rest`. -/
@[noinline] def copies (x : Int) : Nat → List Int → List Int
  | 0, rest => rest
  | n + 1, rest => copies x n (x :: rest)

/-- An integer that an initializer computes. -/
@[noinline] def signed : Int := 59

/-- More objects than a source run goes through. -/
@[noinline] def table : List Int := copies signed 600 []

/-- Reads the table. -/
def head (n : Int) : Int := match table with
  | [] => n
  | x :: _ => x + n

/-- `certilean f`, then the steps of its verdict that the report names as not added. -/
elab "certilean_missing " id:ident : command => do
  let certified ← certifyCommand (← `(certilean $id))
  for (step, reason) in CertiLeanCertify.notAdded certified.costs do logInfo m!"{step}: {reason}"

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: initial statics: the pointer global of the closed term CertiLeanTest.Certify.InitializerRuns.table points to no static object
---
info: initializer source runs: the kernel does not evaluate the run of the initializers in the source to its end
-/
#guard_msgs (drop warning, all) in
certilean_missing head

/-- The claim that takes the place of the missing one: `OrderedRuns` for every terminating run of the
initializers, where the claim with a proved run is `EvaluatedOrderedRuns`. -/
example := fun base runtime =>
  (head.certified.refines_initial_cells base runtime : OrderedRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## A run that a limit stops -/

/-- A list whose run in the source ends. -/
@[noinline] def short : List Int := copies signed 240 []

/-- Reads the short list. -/
def headOfShort (n : Int) : Int := match short with
  | [] => n
  | x :: _ => x + n

/-- `headOfShort` for the smaller ceiling. -/
def headOfShortLimited (n : Int) : Int := match short with
  | [] => n
  | x :: _ => x + n

/-- `certilean_missing f` where one check of the kernel has at most `n` thousand steps (`--kernel-heartbeats` of
`lake exe certify`). -/
elab "certilean_missing " id:ident " within " n:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  match ← withOptions (maxHeartbeats.set · n.getNat) (certifyDeclaration f).run with
  | .error rejection => throwError "{rejection.phase}: {rejection.reason}"
  | .ok certified =>
    for (step, reason) in CertiLeanCertify.notAdded certified.costs do logInfo m!"{step}: {reason}"

/--
info: initial statics: the pointer global of the closed term CertiLeanTest.Certify.InitializerRuns.short points to no static object
-/
#guard_msgs (drop warning, all) in
certilean_missing headOfShort within 200000

example := fun base runtime =>
  (headOfShort.certified.refines_initial_cells base runtime : EvaluatedOrderedRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/--
info: initial statics: the pointer global of the closed term CertiLeanTest.Certify.InitializerRuns.short points to no static object
---
info: initializer source runs: `CertiLeanTest.Certify.InitializerRuns.headOfShortLimited.certified.refines_initial_cells`: (kernel) deterministic timeout after 1800 thousand steps, the most for one check (the option maxHeartbeats)
-/
#guard_msgs (drop warning, all) in
certilean_missing headOfShortLimited within 1800

example := (headOfShortLimited.certified.refines_initial_cells : ∀ base, RouteRuntime headOfShortLimited.certified.program base .none
    (CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family.entries ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries) →
    OrderedRuns base _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## Claims that only a report asks for

The claims after the initializers come from a second decision, by the counted route. It proves more about the
function, and `lake exe certify` adds these claims when the claim of its report has a premise or a stated assumption. No report
follows the command `certilean`. So its verdict names them, with the theorems that hold them. -/

/-- Compares with a number of two words, which an initializer computes. -/
def describe (n : Nat) (rest : List String) : List String :=
  if 18446744073709551616 ≤ n then "more than one word" :: rest else "one word" :: rest

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: refines_reached: the counted route proves it (`again.refines_reached`), but only `lake exe certify` adds it, when the claim of its report has a premise or a stated assumption
---
info: refines_graph: the counted route proves it (`again.refines_graph`), but only `lake exe certify` adds it, when the claim of its report has a premise or a stated assumption
-/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean_missing describe

example := describe.certified.again.refines_initial_cells
example := describe.certified.again.refines_graph

end CertiLeanTest.Certify.InitializerRuns
