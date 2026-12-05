/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# A user `@[extern]` alias of a header function

A Lean definition with the attribute `@[extern "lean_uint32_add"]` is compiled to calls of the
function `lean_uint32_add` of `lean.h`, whose body the lowered C file takes from
`UIntHeaderClight.definitions`, and whose header row (`Tactic.Header.UInt32.computes_add`) is about
`UInt32.add`. `Calls.headerNodes` takes the header node of such a symbol when every Lean function
that the bodies call through it is the function of the row or an alias of it (`Calls.aliasOf`: a
definition equal to it at the default transparency), so the call route takes the call of the alias
as a call of the header function, and the theorems over the node state the Lean value of the row's
function, which the kernel checks against the alias's.

* `myAdd` is an alias of `UInt32.add` (its body is `a + b`), and `addAlias` calls it: certify
  states level (3) for `addAlias`, `addAlias.codegen.total`, through the header node of
  `lean_uint32_add`.
* `badAdd` has the same attribute and the body `a * b`, so the C function `lean_uint32_add` does not
  compute it: it is no alias (`aliasOf` is `false`), and certify refuses `addBad`, which calls it.

Claim level: one function of each kind; `aliasOf` and the header nodes cover every body certify
reads on the call route, and the routes of the validator keep the header nodes whose row's function
itself is called (`Calls.lineHeaders`), so an alias gives them no link.
-/

namespace LeanCodegenTest.Codegen.ExternAlias

/-- An alias of `UInt32.add`: the Lean body is the row's function. -/
@[extern "lean_uint32_add"] def myAdd (a b : UInt32) : UInt32 := a + b

/-- Not an alias of `UInt32.add`: the C symbol adds, the Lean body multiplies. -/
@[extern "lean_uint32_add"] def badAdd (a b : UInt32) : UInt32 := a * b

/-- A call of the alias `myAdd`. -/
def addAlias (a b : UInt32) : UInt32 := myAdd a b

/-- A call of `badAdd`. -/
def addBad (a b : UInt32) : UInt32 := badAdd a b

end LeanCodegenTest.Codegen.ExternAlias

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen LeanCodegenTest.Codegen.ExternAlias.addAlias

/--
error: certify_codegen: S (selection): no fragment accepts the body of
LeanCodegenTest.Codegen.ExternAlias.addBad:
  return: the body starts with let _x.5 := LeanCodegenTest.Codegen.ExternAlias.badAdd a.3 b.4, not
a return
  straightLine: let _x.5 := LeanCodegenTest.Codegen.ExternAlias.badAdd a.3 b.4 is not an erased
value, a small natural literal or a scalar literal
  casesLine: let _x.5 := LeanCodegenTest.Codegen.ExternAlias.badAdd a.3 b.4 is not an erased value,
a small natural literal or a scalar literal
  calls: the body of LeanCodegenTest.Codegen.ExternAlias.addBad has a call of lean_uint32_add, a
function of lean.h whose body the C file takes from `UIntHeaderClight.definitions`; its header row
LeanCodegen.Tactic.Header.UInt32.computes_add is about UInt32.add, not about
LeanCodegenTest.Codegen.ExternAlias.badAdd, which the C file implements by lean_uint32_add; an alias
needs a definition equal to UInt32.add (`Calls.aliasOf`)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 400000 in
certify_codegen LeanCodegenTest.Codegen.ExternAlias.addBad

-- `addAlias_total`: certify's theorem of `addAlias` is the level-(3) claim `TotalCorrect` for the
-- Lean function `addAlias`, and `aliasOf` takes `myAdd` and not `badAdd` as an alias of
-- `UInt32.add`.
open Lean Meta in
run_meta do
  let info ← getConstInfo `LeanCodegenTest.Codegen.ExternAlias.addAlias.codegen.total
  let claim ← forallTelescope info.type fun _ claim => pure claim
  unless claim.isAppOf ``LeanCodegen.Source.Claim.TotalCorrect do
    throwError "addAlias.codegen.total states {claim}"
  unless ← LeanCodegen.Tactic.Codegen.Calls.aliasOf ``UInt32.add
      `LeanCodegenTest.Codegen.ExternAlias.myAdd do
    throwError "myAdd is not an alias of UInt32.add"
  if ← LeanCodegen.Tactic.Codegen.Calls.aliasOf ``UInt32.add
      `LeanCodegenTest.Codegen.ExternAlias.badAdd then
    throwError "badAdd is an alias of UInt32.add"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms LeanCodegenTest.Codegen.ExternAlias.addAlias.codegen.total
