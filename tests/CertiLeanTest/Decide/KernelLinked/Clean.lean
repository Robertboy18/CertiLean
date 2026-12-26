/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLeanTest.Decide.LinkedCallees

/-!
# What the tests with linked functions must not leave behind

`CertiLeanTest.Decide.KernelLinked` and its part `Closures` run these checks after their goals.
-/

namespace CertiLean.Tactic.DecideTests.Linked

open Lean

/-- No linked declaration is left: the functions of `CertiLeanTest.Decide.LinkedCallees` are no
local LCNF or IR declarations of this module. -/
def checkUnlinked : CoreM Unit := do
  let env ← getEnv
  for callee in [``isListedCode, ``flip, ``flipTwice, ``Light.pass, ``isEven, ``logTwo, ``mixTwo,
      ``externalOf, ``applyTo,
      ``flipAfter ++ `_redArg, ``twice ++ `_at_ ++ ``flipFlip ++ `spec_0] do
    for boxed in [callee, Compiler.LCNF.mkBoxedName callee] do
      if (Compiler.LCNF.impureExt.getState env).contains boxed ||
          (Compiler.LCNF.monoExt.getState env).contains boxed ||
          (Compiler.LCNF.baseExt.getState env).contains boxed ||
          (Compiler.LCNF.impureSigExt.getState env).contains boxed ||
          (IR.declMapExt.getState env).contains boxed ||
          (Compiler.LCNF.declOrderExt.getState env).2.contains boxed then
        throwError "the linked declaration {boxed} is left in the environment"

/-- No constant of this file's environment outside the imports is an axiom. -/
def checkNoAxioms : CoreM Unit := do
  let axioms := (← getEnv).constants.map₂.foldl (init := #[]) fun found name info =>
    if info matches .axiomInfo _ then found.push name else found
  unless axioms.isEmpty do
    throwError "the tests of certified_decide add the axioms {axioms}"

end CertiLean.Tactic.DecideTests.Linked
