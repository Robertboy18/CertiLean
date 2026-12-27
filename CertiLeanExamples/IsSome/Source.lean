/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
public import CertiLean.Tactic.Certify.Certify

/-!
# A one-declaration module: `isSome'` on `Option UInt32`

`isSome'` is an ordinary Lean definition. Lean 4.37's code generator compiles
it while this module is elaborated. The impure LCNF it stores takes the
argument as a borrowed `tobj` and cases on it:

```
def isSome' @&x.1 : UInt32 :=
  cases x.1 : UInt32
  | Option.none => let _x.2 := 0; return _x.2
  | Option.some => let _x.3 := 1; return _x.3
```

The emitter turns the cases into `if (lean_obj_tag(v_x_1_) == 0)`.

`declaration` transcribes that impure declaration; internalization leaves it
unchanged (`internalDeclaration`). `certilean isSome'` at the end of the
file records the real compiler's and emitter's run on `isSome'` in this
module's environment, evaluates the pipeline on it under
`Config.lp64InlineClosure` and adds the certificates under `isSome'.certified`:
`isSome'.certified.refines` (`EndToEnd.ObjectRefines`) and
`isSome'.certified.returns` (`EndToEnd.ObjectReturns`), whose program,
function, parameter and body are `isSome'.certified.program`,
`isSome'.certified.function`, `isSome'.certified.parameter` and
`isSome'.certified.code`. `EndToEnd.IsSome` checks that the transcribed body and
parameter are the generated ones.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IsSome

open Lean
open Lean.Compiler.LCNF

/-- The definition whose generated C the end-to-end theorem is about. -/
def isSome' : Option UInt32 → UInt32
  | some _ => 1
  | none => 0

/-- The borrowed `tobj` parameter of the impure declaration. -/
def parameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `x 1
  type := tobj
  borrow := true

/-- The literal `0 : UInt32` bound in the `none` arm. -/
def noneResult : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := uint32
  value := .lit (.uint32 0)

/-- The literal `1 : UInt32` bound in the `some` arm. -/
def someResult : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 3
  type := uint32
  value := .lit (.uint32 1)

/-- The impure LCNF body of `isSome'`. -/
abbrev code : Code .impure :=
  .cases (.mk `tobj uint32 parameter.fvarId #[
    .ctorAlt noneInfo (.let noneResult (.return noneResult.fvarId)),
    .ctorAlt someInfo (.let someResult (.return someResult.fvarId))])

/-- The impure LCNF declaration Lean's compiler produces for `isSome'`. -/
def declaration : Decl .impure where
  name := ``isSome'
  levelParams := []
  type := uint32
  params := #[parameter]
  value := .code code
  inlineAttr? := none

/-- The declaration after the emitter's internalization, which keeps it. -/
abbrev internalDeclaration : Decl .impure := declaration

certilean isSome'

end CertiLean.EndToEnd.IsSome
