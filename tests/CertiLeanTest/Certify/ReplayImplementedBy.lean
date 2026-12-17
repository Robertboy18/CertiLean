/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Controlled

/-!
# The `@[implemented_by]` entries of a recorded call of Lean's compiler

Certify compiles a module again from its final definitions, each recorded call of Lean's compiler
from the environment of the compilation so far with the data of the call's own environment
(`callEnvironment`). Among those data are the `@[implemented_by]` entries of a computed field: its
setup implements the `casesOn` and the constructors of its type by `_override` definitions only
after Lean compiled the type's `ctorIdx`, so the module's code of `ctorIdx` is a `case` on the type
itself. Every other `@[implemented_by]` entry stays in force, as `one`'s below.

The check below replays the calls of the type `Tag` and of `Tag.ctorIdx` from the compiler data of
`Init` alone, with the environment of the `ctorIdx` call taken as the final one without the
module's `@[implemented_by]` entries (as it was when Lean compiled `ctorIdx`):

* under the final entries, Lean's compiler reaches `Tag.casesOn._override` and fails, since the
  call that compiles `Tag._impl` comes later;
* under the call's entries, it compiles `Tag.ctorIdx` to the module's impure LCNF declaration
  (`moduleDifference?` finds none), and `afterCall` gives the final entries back;
* the call's environment still implements `one` by `zero`.

The second check tells the entries of a computed field from entries with the same names: the type
`Spoof` has no computed field, but the module declares `Spoof._impl` and implements `Spoof.mk` and
`Spoof.f` by `Spoof.mk._override` and `Spoof.f._override` itself. `computedFieldOverride` holds for
the entries of `Tag` only, so the call's environment keeps both entries of `Spoof`.
-/

namespace CertiLeanTest.Certify.ReplayImplementedBy

open Lean CertiLeanCertify

/-- A type with a computed field, as `Lean.Name`. -/
inductive Tag where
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

/--
info: Tag: compiled
---
info: final entries: `CertiLeanTest.Certify.ReplayImplementedBy.Tag._impl` was not compiled; `compileDecls` must run on inductive types first
---
info: entries of the call: compiled, the module's declaration: true, final entries back: true
---
info: in the call: Tag.casesOn none, one some (CertiLeanTest.Certify.ReplayImplementedBy.zero)
-/
#guard_msgs in
#eval show CoreM Unit from do
  let final ← getEnv
  initSearchPath (← findSysroot)
  let imports ← importModules #[{ module := `Init }] {}
  let call := Compiler.implementedByAttr.ext.modifyState final fun _ => ([], {})
  let context ← read
  let state ← get
  let options ← getOptions
  let compile (env : Environment) (names : Array Name) :=
    builtinCompile context { state with env, cache := {}, messages := {} } names options
  let callEnv (env : Environment) :=
    callEnvironment call env (csimpAtCall final call).1 (reducibilityStatuses final)
  let base := withImportedCompilerData imports final
  let base ← match ← compile (callEnv base) #[``Tag] with
    | .ok (after, _) => logInfo "Tag: compiled"; pure (afterCall base after)
    | .error error => throwError "Tag: {error}"
  match ← compile base #[``Tag.ctorIdx] with
  | .ok _ => logInfo "final entries: compiled"
  | .error error => logInfo m!"final entries: {error}"
  match ← compile (callEnv base) #[``Tag.ctorIdx] with
  | .ok (after, _) =>
    let after := afterCall base after
    let same : Bool := match (Compiler.LCNF.impureExt.getState after).find? ``Tag.ctorIdx with
      | some declaration => (moduleDifference? final ``Tag.ctorIdx #[declaration]).isNone
      | none => false
    let back : Bool := Compiler.implementedByAttr.getParam? after ``Tag.casesOn ==
      some ``Tag.casesOn._override
    logInfo m!"entries of the call: compiled, the module's declaration: {same}, \
      final entries back: {back}"
  | .error error => logInfo m!"entries of the call: {error}"
  let env := callEnv base
  logInfo m!"in the call: Tag.casesOn {Compiler.implementedByAttr.getParam? env ``Tag.casesOn}, \
    one {Compiler.implementedByAttr.getParam? env ``one}"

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
  logInfo m!"in the call: Tag.str {Compiler.implementedByAttr.getParam? env ``Tag.str}, \
    Spoof.mk {Compiler.implementedByAttr.getParam? env ``Spoof.mk}, \
    Spoof.f {Compiler.implementedByAttr.getParam? env ``Spoof.f}"

end CertiLeanTest.Certify.ReplayImplementedBy
