/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
public import CertiLean.Tactic.Certify.Certify

/-!
# A one-declaration module: `getOr0` on a borrowed `Option UInt32`

`getOr0` is an ordinary Lean definition. Lean 4.37's code generator compiles
it while this module is elaborated. The impure LCNF it stores takes the
argument as a borrowed `tobj`, cases on it, and in the `some` arm projects
the field and unboxes it:

```
def getOr0 @&o : UInt32 :=
  cases o : UInt32
  | Option.none => let _x.1 := 0; return _x.1
  | Option.some => let val.2 := oproj[0] o; let _x.3 := unbox val.2;
    return _x.3
```

The emitter's internalization renames the binders (`o.1`, `_x.2`, `val.3`,
`_x.4`) and keeps the free variables; `internalDeclaration` transcribes the
result, with the body `code`. The emitter turns the cases into
`if (lean_obj_tag(v_o_1_) == 0)`, the projection into
`lean_ctor_get(v_o_1_, 0)` and the unbox into `lean_unbox_uint32(v_val_3_)`.
It introduces no join point.

`certilean getOr0` at the end of the file records the real compiler's
and emitter's run on `getOr0` in this module's environment, evaluates the
pipeline on it under `Config.lp64InlineClosure` and adds the certificates
`getOr0.certified.refines` (`EndToEnd.ObjectRefines` with the contract
`ObjectFieldContract`) and `getOr0.certified.returns` (`EndToEnd.ObjectReturns`
on `none` with `Scalar.uint32 0` and on every `some n` with
`Scalar.uint32 n`), whose program, function, parameter and body are
`getOr0.certified.program`, `getOr0.certified.function`,
`getOr0.certified.parameter` and `getOr0.certified.code`. `EndToEnd.GetOr0`
checks that the transcribed body and parameter are the generated ones.
-/

@[expose] public section

namespace CertiLean.EndToEnd.GetOr0

open Lean
open Lean.Compiler.LCNF

/-- The definition whose generated C the end-to-end theorem is about. -/
def getOr0 (o : @& Option UInt32) : UInt32 :=
  match o with
  | some x => x
  | none => 0

/-- The borrowed `tobj` parameter `o.1`. -/
def parameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `o 1
  type := tobj
  borrow := true

/-- The impure LCNF body after the emitter's internalization: the literal
`_x.2 := 0` in the `none` arm, and in the `some` arm the projection
`val.3 := oproj[0] o.1` and its `UInt32` unbox `_x.4`. -/
abbrev code : Code .impure :=
  .cases (.mk `tobj uint32 parameter.fvarId #[
    .ctorAlt noneInfo
      (.let { fvarId := uniqFVarId 2, binderName := .num `_x 2, type := uint32,
              value := .lit (.uint32 0) }
        (.return (uniqFVarId 2))),
    .ctorAlt someInfo
      (.let { fvarId := uniqFVarId 3, binderName := .num `val 3, type := tobj,
              value := .oproj 0 parameter.fvarId }
        (.let { fvarId := uniqFVarId 4, binderName := .num `_x 4, type := uint32,
                value := .unbox (uniqFVarId 3) }
          (.return (uniqFVarId 4))))])

/--
The declaration after the emitter's internalization, which keeps the free
variables and gives each binder a unique name.
-/
def internalDeclaration : Decl .impure where
  name := ``getOr0
  levelParams := []
  type := uint32
  params := #[parameter]
  value := .code code
  inlineAttr? := none

certilean getOr0

end CertiLean.EndToEnd.GetOr0
