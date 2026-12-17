/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Controlled
import Lean.Elab.Command

/-!
# The `@[implemented_by]` entries of a recorded call of Lean's compiler

Lean compiles `Tag.ctorElim` before installing the computed-field overrides. The first check
records the compiler calls made by the inductive command and replays them from the preceding
environment. Every impure declaration generated for `Tag` must agree with the module. Replaying
with just the `@[implemented_by]` entries fixed at their final values must instead disagree on
`Tag.ctorElim`. In both runs `Tag.ctorIdx` redirects to `Tag.ctorIdx._impl`; only the helper and
its boxed wrapper have physical declarations, not the public name.

The second check tells the entries of a computed field from entries with the same names: the type
`Spoof` has no computed field, but the module declares `Spoof._impl` and implements `Spoof.mk` and
`Spoof.f` by `Spoof.mk._override` and `Spoof.f._override` itself. `computedFieldOverride` holds for
the entries of `Tag` only, so the call's environment keeps both entries of `Spoof`.
-/

namespace CertiLeanTest.Certify.ReplayImplementedBy

open Lean Lean.Elab.Command CertiLeanCertify

elab "check_tag_replay " cmd:command : command => do
  let before ← getEnv
  let type := (← getCurrNamespace) ++ `Tag
  let calls ← IO.mkRef (#[] : Array RecordedCall)
  let depth ← IO.mkRef 0
  let compile ← compileDeclsRef.get
  compileDeclsRef.set fun names options => do
    if (← depth.get) == 0 then
      calls.modify (·.push { received := names, options, context := ← read, state := ← get })
    depth.modify (· + 1)
    try compile names options finally depth.modify (· - 1)
  try elabCommand cmd finally compileDeclsRef.set compile
  let final ← getEnv
  let recorded ← calls.get
  let safe := type ++ `ctorIdx
  let impl := safe ++ `_impl
  let elim := type ++ `ctorElim
  let names := (recorded.flatMap (·.received)).toList
  unless [type, impl, safe, elim, type ++ `_impl].isSublist names do
    throwError "missing or out-of-order compiler calls: {names}"
  let controlled ← compileControlled before final recorded
  let finalAttrs := Compiler.implementedByAttr.ext.getState final
  let withFinal := recorded.map fun call => { call with state := { call.state with
    env := Compiler.implementedByAttr.ext.modifyState call.state.env fun _ => finalAttrs } }
  let unfiltered ← compileControlled before final withFinal
  unless Compiler.implementedByAttr.getParam? final safe == some impl do
    throwError "expected {safe} to use {impl}"
  let row (env : Environment) (name : Name) := (Compiler.LCNF.impureExt.getState env).find? name
  for env in #[final, controlled.env, unfiltered.env] do
    if (row env safe).isSome then throwError "unexpected physical declaration for {safe}"
  let generated := (Compiler.LCNF.declOrderExt.getState final).1.filter type.isPrefixOf
  for name in (Compiler.LCNF.declOrderExt.getState controlled.env).1.filter type.isPrefixOf do
    unless generated.contains name do throwError "replay generated an extra declaration: {name}"
  for required in #[impl, impl ++ `_boxed, elim, elim ++ `_redArg, elim ++ `_boxed] do
    unless generated.contains required do throwError "the module did not generate {required}"
  for name in generated do
    let some declaration := row controlled.env name | throwError "replay did not generate {name}"
    if let some why := moduleDifference? final name #[declaration] then throwError "{why}"
  for name in [impl, impl ++ `_boxed] do
    unless row unfiltered.env name == row final name do throwError "final entries changed {name}"
  for name in [elim, elim ++ `_redArg, elim ++ `_boxed] do
    if row unfiltered.env name == row final name then throwError "final entries unexpectedly match {name}"
  unless Compiler.implementedByAttr.getParam? controlled.env (type ++ `casesOn) ==
      some (type ++ `casesOn._override) do throwError "replay lost the final casesOn override"

set_option Elab.async false in
check_tag_replay inductive Tag where
  | anonymous : Tag
  | str (pre : Tag) (str : String)
with
  @[computed_field, inline] hash : Tag → UInt64
    | .anonymous => 1723
    | .str p s => mixHash p.hash s.hash

/-- `1` for `true`, `3` otherwise. -/
@[noinline] def one (b : Bool) : UInt32 := if b then 1 else 3

/-- `0` for `true`, `4` otherwise. -/
def zero (b : Bool) : UInt32 := if b then 0 else 4

attribute [implemented_by zero] one

/-- A type without a computed field. -/
inductive Spoof where
  | mk (n : Nat)

/-- A type named as the layout of a computed field of `Spoof` would be. -/
inductive Spoof._impl where
  | mk (n : Nat)

/-- `Spoof.mk (n + 1)`, named as the override of the constructor `Spoof.mk` would be. -/
def Spoof.mk._override (n : Nat) : Spoof := .mk (n + 1)

/-- The number of `Spoof.mk n`. -/
@[noinline] def Spoof.f : Spoof → Nat
  | .mk n => n

/-- One more than the number of `Spoof.mk n`, named as the override of a computed field would be. -/
def Spoof.f._override : Spoof → Nat
  | .mk n => n + 1

attribute [implemented_by Spoof.mk._override] Spoof.mk
attribute [implemented_by Spoof.f._override] Spoof.f

/--
info: Spoof._impl declared: true; overrides: Tag.casesOn true, Tag.str true, Tag.hash true, Spoof.mk false, Spoof.f false
---
info: in the call: Tag.str none, Spoof.mk some (CertiLeanTest.Certify.ReplayImplementedBy.Spoof.mk._override), Spoof.f some (CertiLeanTest.Certify.ReplayImplementedBy.Spoof.f._override)
-/
#guard_msgs in
#eval show CoreM Unit from do
  let final ← getEnv
  let call := Compiler.implementedByAttr.ext.modifyState final fun _ => ([], {})
  let override (name : Name) := computedFieldOverride final name (name ++ `_override)
  logInfo m!"Spoof._impl declared: {final.contains ``Spoof._impl}; overrides: \
    Tag.casesOn {override ``Tag.casesOn}, Tag.str {override ``Tag.str}, \
    Tag.hash {override ``Tag.hash}, Spoof.mk {override ``Spoof.mk}, Spoof.f {override ``Spoof.f}"
  let env := callEnvironment call final (csimpAtCall final call).1 (reducibilityStatuses final)
  unless Compiler.implementedByAttr.getParam? env ``one == some ``zero do
    throwError "replay removed an ordinary implemented_by entry"
  logInfo m!"in the call: Tag.str {Compiler.implementedByAttr.getParam? env ``Tag.str}, \
    Spoof.mk {Compiler.implementedByAttr.getParam? env ``Spoof.mk}, \
    Spoof.f {Compiler.implementedByAttr.getParam? env ``Spoof.f}"

#eval show CoreM Unit from do
  let base := reducibilityExtraExt.pushScope (← getEnv).markRecordingStart
  let call := reducibilityExtraExt.addLocalEntry base (``one, .implicitReducible)
  let call := reducibilityExtraExt.addLocalEntry call (``zero, .irreducible)
  let final := reducibilityExtraExt.addLocalEntry base (``zero, .reducible)
  let masked := callEnvironment call final (csimpAtCall final call).1 (reducibilityStatuses final)
  unless getReducibilityStatusCore masked ``one == .implicitReducible &&
      getReducibilityStatusCore masked ``zero == .irreducible do throwError "wrong call-time statuses"
  let restored := afterCall final masked
  unless !(reducibilityExtraExt.getState restored).map₂.contains ``one &&
      getReducibilityStatusCore restored ``zero == .reducible do throwError "replay leaked a local override"
  for (earlier, later) in [(final, masked), (masked, restored)] do
    let changes := later.declChangeLog.entries.take (later.declChangeLog.size - earlier.declChangeLog.size)
    unless changes.length == 2 && changes.contains ``one && changes.contains ``zero &&
        !later.checkDeclChangeLog earlier.declChangeLog.size earlier.constGen do
      throwError "expected both status changes in the invalidation log, got {changes}"
  let popped := reducibilityExtraExt.popScope masked
  unless getReducibilityStatusCore popped ``one == getReducibilityStatusCore base ``one &&
      !popped.checkDeclChangeLog masked.declChangeLog.size masked.constGen do
    throwError "popping the replay scope did not invalidate local changes"

end CertiLeanTest.Certify.ReplayImplementedBy
