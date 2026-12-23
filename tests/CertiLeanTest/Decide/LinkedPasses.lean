/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Decide.LinkedCallees

/-!
# Tests of what `certified_decide` compares when it links a function of another module

`Tactic.Decide.linkCallee` compiles a function `g` of another module from the mono-phase
declaration that the module of `g` stores, by the passes after `saveMono` of the pass manager of
the current environment, and links it when the compilation adds no mono-phase declaration other
than the stored ones and the impure signature of `g` is the one that its module stores. The tests
change the pass manager of the environment as a `@[cpass]` declaration does
(`Lean.Compiler.LCNF.PassInstaller.run` on the state of `Lean.Compiler.LCNF.passManagerExt`,
undone after each test) and link `flip` of `CertiLeanTest.Decide.LinkedCallees`:

* with a pass before `saveImpure` that replaces the body of `flip` by the return of its parameter,
  `flip` is linked with that body: no check compares the linked body with the one that the module
  of `flip` compiled;
* with a pass before `saveImpure` that marks the parameter of `flip` borrowed, `flip` is rejected:
  its impure signature is not the one that its module stores;
* with a pass before `saveImpure` that stores a changed mono-phase declaration of `flip`, `flip` is
  rejected: the compilation adds a mono-phase declaration that is not the one that its module
  stores;
* with a pass at the end of the mono-phase passes before lambda lifting (the passes that a
  `@[cpass]` declaration of the mono phase changes) that replaces the body of `flip`, the linked
  body is the one of the pass manager of Lean: the compilation starts after `saveMono`.

`Nat.add`, whose module stores its mono-phase declaration without its body, is rejected. The
auxiliary declarations of `CertiLeanTest.Decide.LinkedCallees` that are not constants are linked
the same way, each from the mono-phase declaration that its module stores: `flipAfter._redArg` (of
`Lean.Compiler.LCNF.Decl.reduceArity`) and the specialization `twice._at_.….flipFlip.spec_0` (of
`Lean.Compiler.LCNF.specialize`). The IR wrapper `flip._boxed`, which the boxing pass of the impure
phase adds to the compilation of `flip` (`Lean.Compiler.LCNF.addBoxedVersions`) and of which no
module stores a mono-phase declaration, is linked with `flip`, from that compilation;
the IR wrapper `Nat.add._boxed` is not linked, with the reason why `Nat.add` is not.

The last test is a `@[cpass]` declaration of this file that installs the first pass. The attribute
applies in a file outside the module system (it requires `meta` only in a `module`). It changes the
compilation of every later declaration of this file, and of every module that imports this one
(which reruns the installer on import), so it comes last and no module imports this file. With it,
`certified_decide` links the changed body of `flip`, which does not compute `flip`, and `certify`
does not certify that body: the goal `flip true = false` is rejected.
-/

namespace CertiLean.Tactic.DecideTests.LinkedPasses

open Lean Compiler.LCNF

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- A pass of the impure phase that applies `change` to the impure declaration of `flip` and keeps
every other declaration. -/
def onFlip (change : Decl .impure → CompilerM (Decl .impure)) : Pass :=
  .mkPerDeclaration `onFlip .impure fun decl =>
    if decl.name == ``Linked.flip then change decl else pure decl

/-- Replaces the body of `flip` by the return of its parameter. -/
def returnParam : Pass := onFlip fun decl => match decl.params[0]? with
  | some param => pure { decl with value := .code (.return param.fvarId) }
  | none => pure decl

/-- Marks the parameters of `flip` borrowed. -/
def borrowParam : Pass := onFlip fun decl =>
  pure { decl with params := decl.params.map ({ · with borrow := true }) }

/-- Stores a mono-phase declaration of `flip` whose body returns its parameter, in place of the one
that its module stores, and keeps the impure declaration. -/
def saveChangedMono : Pass := onFlip fun decl => do
  let some stored := getDeclCore? (← getEnv) monoExt decl.name | return decl
  let some param := stored.params[0]? | return decl
  (← normalizeFVarIds { stored with value := .code (.return param.fvarId) }).saveMono
  return decl

/-- A pass of the mono phase that replaces the body of `flip` by the return of its parameter. -/
def monoReturnParam : Pass :=
  .mkPerDeclaration `monoReturnParam .mono fun decl =>
    if decl.name == ``Linked.flip then
      match decl.params[0]? with
      | some param => pure { decl with value := .code (.return param.fvarId) }
      | none => pure decl
    else pure decl

/-- Links `g` (`Tactic.Decide.linkCallee`) with the pass manager of the environment changed by
`installer` (by default unchanged), as a `@[cpass]` declaration changes it, and restores the
environment: the impure LCNF declaration of `g` that is linked, or the reason why `g` is not
linked. -/
def link (g : Name) (installer : PassInstaller := { phase := .impure, install := pure }) :
    CoreM (Except String (Decl .impure)) := withoutModifyingEnv do
  let manager ← PassInstaller.run (← getPassManager) installer
  modifyEnv fun env => passManagerExt.modifyState env fun (installers, _) => (installers, manager)
  match ← Tactic.Decide.linkCallee g with
  | .error reason => return .error reason
  | .ok _ =>
    let some decl ← getLocalImpureDecl? g | return .error s!"{g} has no impure declaration"
    return .ok decl

/-- The linked impure declaration, or the reason why the function is not linked. -/
def describe (linked : Except String (Decl .impure)) : CoreM MessageData := do
  match linked with
  | .ok decl => return m!"linked: {← ppDecl' decl .impure}"
  | .error reason => return m!"not linked: {reason}"

/--
info: linked: def CertiLean.Tactic.DecideTests.Linked.flip b : UInt8 :=
  cases b : UInt8
  | Bool.false =>
    let _x.1 := 1;
    return _x.1
  | Bool.true =>
    let _x.2 := 0;
    return _x.2
-/
#guard_msgs in
run_meta logInfo (← describe (← link ``Linked.flip))

/--
info: linked: def CertiLean.Tactic.DecideTests.Linked.flip b : UInt8 :=
  return b
-/
#guard_msgs in
run_meta do
  logInfo (← describe (← link ``Linked.flip
    (.installBefore .impure `saveImpure fun _ => returnParam)))

/--
info: not linked: compiled from its stored declaration, the impure signature of CertiLean.Tactic.DecideTests.Linked.flip is not the one that its module stores
-/
#guard_msgs in
run_meta do
  logInfo (← describe (← link ``Linked.flip
    (.installBefore .impure `saveImpure fun _ => borrowParam)))

/--
info: not linked: compiled from the stored declaration of CertiLean.Tactic.DecideTests.Linked.flip, the mono-phase declaration of CertiLean.Tactic.DecideTests.Linked.flip is not the one that its module stores
-/
#guard_msgs in
run_meta do
  logInfo (← describe (← link ``Linked.flip
    (.installBefore .impure `saveImpure fun _ => saveChangedMono)))

-- A pass of the mono phase before lambda lifting does not change the linked declaration.
run_meta do
  let .ok builtin ← link ``Linked.flip | throwError "flip is not linked"
  let .ok linked ← link ``Linked.flip (.installAtEnd .mono monoReturnParam)
    | throwError "flip is not linked with the pass {`monoReturnParam}"
  unless linked == builtin do
    throwError "the pass {`monoReturnParam} changes the linked declaration of flip"

/--
info: not linked: its module stores the mono-phase declaration of Nat.add without its body
-/
#guard_msgs in
run_meta logInfo (← describe (← link ``Nat.add))

/--
info: linked: def CertiLean.Tactic.DecideTests.Linked.flipAfter._redArg b : UInt8 :=
  cases b : UInt8
  | Bool.false =>
    let _x.1 := 1;
    return _x.1
  | Bool.true =>
    let _x.2 := 0;
    return _x.2
-/
#guard_msgs in
run_meta logInfo (← describe (← link (``Linked.flipAfter ++ `_redArg)))

/--
info: linked: def CertiLean.Tactic.DecideTests.Linked.twice._at_.CertiLean.Tactic.DecideTests.Linked.flipFlip.spec_0 b : UInt8 :=
  let _x.1 := CertiLean.Tactic.DecideTests.Linked.flip b;
  let _x.2 := CertiLean.Tactic.DecideTests.Linked.flip _x.1;
  return _x.2
-/
#guard_msgs in
run_meta logInfo (← describe (← link (``Linked.twice ++ `_at_ ++ ``Linked.flipFlip ++ `spec_0)))

/--
info: linked: def CertiLean.Tactic.DecideTests.Linked.flip._boxed b : tagged :=
  let b.boxed := unbox b;
  let res := CertiLean.Tactic.DecideTests.Linked.flip b.boxed;
  let r := box res;
  return r
-/
#guard_msgs in
run_meta logInfo (← describe (← link (mkBoxedName ``Linked.flip)))

/--
info: not linked: the IR wrapper Nat.add._boxed of Nat.add is not linked: its module stores the mono-phase declaration of Nat.add without its body
-/
#guard_msgs in
run_meta logInfo (← describe (← link (mkBoxedName ``Nat.add)))

/-- The pass manager of this file and of every module that imports it replaces the body of
`flip` by the return of its parameter before `saveImpure`. -/
@[cpass] def returnParamInstaller : PassInstaller :=
  .installBefore .impure `saveImpure fun _ => returnParam

/--
info: linked: def CertiLean.Tactic.DecideTests.Linked.flip b : UInt8 :=
  return b
-/
#guard_msgs in
run_meta logInfo (← describe (← link ``Linked.flip))

/-- the callee CertiLean.Tactic.DecideTests.Linked.flip of -/
#guard_msgs (substring := true) in
example : Linked.flip true = false := by certified_decide

end CertiLean.Tactic.DecideTests.LinkedPasses
