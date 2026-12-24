/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.WrapperChain
import CertiLeanTest.Certify.TreeMembers

/-!
# A claim of the wrapper route at a module with one more declaration

`Tree.iterNat` binds a constructor without fields and calls `NatPath.prependMap`, which calls
itself; its claim is at the module of `NatPath.prependMap`. Neither body calls `Tree.iterNat` or
partially applies a function, so the claim holds at the module of `Tree.iterNat` and
`NatPath.prependMap` too (`CountedShapedModuleCallRefines.cons_of_letsAll`, with both checks
decided by the kernel). This is the step from the claim of `f._redArg` at the module of its
callee to its claim at the module of `f._redArg` and its callee, which the wrapper `f` of
`f._redArg` needs (`CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons`).
-/

namespace CertiLeanTest.Certify.WrapperChain

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLeanTest.Certify.TreeMembers

/-- The claim of `Tree.iterNat` at the module of `Tree.iterNat` and `NatPath.prependMap`. -/
example :=
  CountedShapedModuleCallRefines.cons_of_letsAll
    (CertiLean.EndToEnd.Closing.Input.declaration Tree.iterNat.certified.input)
    (Tree.iterNat.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)
    (by decide +kernel) (by decide +kernel)

/-- The check of the calls rejects the body of `Tree.iterNat` at the name of its callee. -/
example :
    CertiLean.letsAll (letCallsBesides ``NatPath.prependMap)
        (CertiLean.EndToEnd.Closing.Input.code Tree.iterNat.certified.input) = false := by
  decide +kernel

end CertiLeanTest.Certify.WrapperChain
