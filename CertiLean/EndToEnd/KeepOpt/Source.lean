/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Unit
import CertiLean.Tactic.Kernel

/-!
# A one-declaration module: `keepOpt` on a borrowed `Option UInt32`

`keepOpt p` returns its borrowed argument `p : Option UInt32`. Lean 4.35's code
generator compiles it while this module is elaborated. The impure LCNF it
stores takes the argument as a borrowed `tobj`; since the result is owned, the
body increments the reference count of `p` before returning it:

```
def keepOpt @&p : tobj :=
  inc p;
  return p
```

The emitter turns the `inc` into `lean_inc(v_p_1_);`.

This module records, as plain data, what the compiler and the C emitter
compute for the one-declaration call `emitCForDecls Source #[keepOpt]`:

* `declaration`, the impure declaration the compiler stores for `keepOpt`, and
  `internalDeclaration`, the declaration after the emitter's internalization,
  which gives the binder a unique name;
* `environment` (from `EndToEnd.Recording`), the emitter's view of this
  module's environment;
* `recording`, these data with the declaration names and the closure-arity
  limit `16` (`Lean.closureMaxArgs`, which the runtime returns through an
  opaque function).

`check_bridge recording` at the end of the file runs the real compiler,
preparation and emitter in this module's environment and fails the build unless
they compute the recorded declarations, environment answers, closure-arity limit
and C text. The certificate module defines `output`, the C text of the
transparent emitter on these data, and checks with `#guard` that the transparent
emitter on the recording returns it. It ties the recorded data to Lean; no proof
depends on it.
-/

namespace CertiLean.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- The definition whose generated C the end-to-end theorem is about. -/
def keepOpt (p : @& Option UInt32) : Option UInt32 := p

/-- The module containing `keepOpt`, as passed to the emitter. -/
def moduleName : Name := `CertiLean.EndToEnd.KeepOpt.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``keepOpt]

/-- The borrowed `tobj` parameter `p`, with binder name `binderName`. -/
def parameter (binderName : Name) : Param .impure where
  fvarId := uniqFVarId 1
  binderName := binderName
  type := tobj
  borrow := true

/--
The impure LCNF body of `keepOpt`: one checked, non-persistent increment of
`p`, then `return p`.
-/
abbrev code : Code .impure :=
  .inc (uniqFVarId 1) 1 true false (.return (uniqFVarId 1))

/-- The impure LCNF declaration Lean's compiler produces for `keepOpt`. -/
def declaration : Decl .impure where
  name := ``keepOpt
  levelParams := []
  type := tobj
  params := #[parameter `p]
  value := .code code
  inlineAttr? := none

/--
The declaration after the emitter's internalization, which keeps the free
variable and renames the binder `p` to `p.1`.
-/
def internalDeclaration : Decl .impure where
  name := ``keepOpt
  levelParams := []
  type := tobj
  params := #[parameter (.num `p 1)]
  value := .code code
  inlineAttr? := none

/-- The C names and modes the emitter resolves for `keepOpt`. -/
def information : Direct.FunctionInfo where
  signature := internalDeclaration.toSignature
  cName := environment.symbolStem ``keepOpt
  declarationCName := environment.symbolStem ``keepOpt
  initName := "_init_" ++ environment.symbolStem ``keepOpt
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/-- The impure binders of the internalized local context. -/
def locals : Resolve.LocalTable where
  letDecls := []
  params := [(uniqFVarId 1, parameter (.num `p 1))]

/--
This run as a `Recording`: the transcribed declarations, the internalized data,
and the answers of `environment` at `keepOpt`, `main`, the imports and the `Lean`
prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``keepOpt]
  localDeclarations := #[declaration]
  internalized := {
    declarations := #[internalDeclaration]
    locals := locals }
  otherModuleDeclarations := #[]
  closureMaxArgs := 16

check_bridge recording

end CertiLean.EndToEnd.KeepOpt
