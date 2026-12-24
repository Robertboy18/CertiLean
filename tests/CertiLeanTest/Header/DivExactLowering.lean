/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Nat.DivExact
import CertiLean.Contract.Rows.Int.DivExact
import CertiLean.Tactic.Axioms

/-!
# Tests of the lowering of `lean_nat_div_exact` and `lean_int_div_exact`

Units that declare the C functions of `Nat.divExact` and `Int.divExact`. The lowering selects
their kinds (`ToClight.divExactBodies`) and adds only the callees that no earlier part of the
header definitions defines (`ToClight.divExactFlags`). `ToClight.definedFunctionNames` names
every function once, also beside `lean_nat_add` and `lean_int_add`, whose parts define some of
the same callees. The units instantiate the premises of `NatDivExact.divExactDefinitions_lp64`
and `IntDivExact.divExactDefinitions_lp64`.
-/

namespace CertiLeanTest.Header.DivExactLowering

open CertiLean
open CertiLean.EmitC

/-- A unit item: the prototype `lean_object * name(lean_object * a, lean_object * b)`. -/
def binary (name : String) : Surface.ExternalItem :=
  .functionDeclaration
    { linkage := .external, result := .leanObject, name := name,
      parameters := [{ type := .leanObject, name := some "a" },
        { type := .leanObject, name := some "b" }] }

/-- A unit that declares `lean_nat_div_exact` and defines no function. -/
def natItems : List Surface.ExternalItem := [binary "lean_nat_div_exact"]

/-- A unit that declares `lean_int_div_exact` and defines no function. -/
def intItems : List Surface.ExternalItem := [binary "lean_int_div_exact"]

/-- A unit that declares both. -/
def bothItems : List Surface.ExternalItem := natItems ++ intItems

/-- A unit that declares both beside `lean_nat_add` and `lean_int_add`. -/
def mixedItems : List Surface.ExternalItem :=
  [binary "lean_nat_add", binary "lean_int_add"] ++ bothItems

example : ToClight.divExactBodies natItems = [.nat] := by decide
example : ToClight.divExactBodies intItems = [.int] := by decide
example : ToClight.divExactBodies bothItems = [.nat, .int] := by decide
example : ToClight.divExactBodies mixedItems = [.nat, .int] := by decide

/-- Alone, the `Nat` kind adds the adapted `lean_is_scalar` and no `Int` callee. -/
example : ToClight.divExactSymbols natItems =
    ["lean_is_scalar", "lean_nat_big_div_exact", "lean_nat_div_exact"] := by
  decide

/-- Alone, the `Int` kind adds all its callees. -/
example : ToClight.divExactSymbols intItems =
    ["lean_is_scalar", "lean_big_int64_to_int", "lean_int64_to_int", "lean_scalar_to_int",
      "lean_int_big_div_exact", "lean_int_div_exact"] := by
  decide

/-- Beside the arithmetic, which defines `lean_is_scalar`, `lean_int64_to_int` and
`lean_big_int64_to_int`, the exact quotients add only `lean_scalar_to_int`: the `Int` arithmetic
of `lean_int_add` calls `lean_scalar_to_int64` instead. -/
example : ToClight.divExactSymbols mixedItems =
    ["lean_scalar_to_int", "lean_nat_big_div_exact", "lean_nat_div_exact",
      "lean_int_big_div_exact", "lean_int_div_exact"] := by
  decide

example : (ToClight.definedFunctionNames natItems).Nodup := by decide
example : (ToClight.definedFunctionNames intItems).Nodup := by decide
example : (ToClight.definedFunctionNames bothItems).Nodup := by decide
example : (ToClight.definedFunctionNames mixedItems).Nodup := by decide

/-- NON-VACUITY of `NatDivExact.divExactDefinitions_lp64`: its premise holds at `natItems`. -/
example := CertiLean.Tactic.Header.NatDivExact.divExactDefinitions_lp64 (items := natItems)
  (by decide)

/-- NON-VACUITY of `IntDivExact.divExactDefinitions_lp64`: its premise holds at `intItems`. -/
example := CertiLean.Tactic.Header.IntDivExact.divExactDefinitions_lp64 (items := intItems)
  (by decide)

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms CertiLean.Tactic.Header.NatDivExact.divExactDefinitions_lp64
  CertiLean.Tactic.Header.IntDivExact.divExactDefinitions_lp64
  CertiLean.EmitC.ToClight.divExactSymbolBytes_eq CertiLean.EmitC.ToClight.divExactBodies_eq
  CertiLean.EmitC.ToClight.exists_of_mem_divExactDefinitions
  CertiLean.EmitC.ToClight.headerDefinitions CertiLean.EmitC.ToClight.definedFunctionNames

end CertiLeanTest.Header.DivExactLowering
