/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Unit
import LeanCodegen.Tactic.Kernel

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
* `resolved`, the function section that the emitter's preparation run
  `Resolve.prepareFunctionSection` computes from it, with `environment` as its
  environment view;
* `output`, the C text of the transparent emitter on that data.

`check_bridge recording` at the end of the file runs the real compiler,
preparation and emitter in this module's environment and fails the build unless
they compute the recorded declarations, environment answers, closure-arity
limit and C text; `#guard` then checks that the transparent emitter on the
recording returns `output`. It ties the recorded data to Lean; no proof depends
on it.
-/

namespace LeanCodegen.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

/-- The definition whose generated C the end-to-end theorem is about. -/
def keepOpt (p : @& Option UInt32) : Option UInt32 := p

/-- The module containing `keepOpt`, as passed to the emitter. -/
def moduleName : Name := `LeanCodegen.EndToEnd.KeepOpt.Source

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

/-- The function section prepared by the emitter for `declarationNames`. -/
def resolved : Resolve.FunctionSection where
  environment := environment
  localDeclarations := #[declaration]
  internalized := {
    declarations := #[internalDeclaration]
    locals := locals }
  otherModuleDeclarations := #[]
  functions := { entries := [information] }
  functions_eq := by kernel_rfl

/--
The pinned LP64 target and Lean's closure-arity limit. `Lean.closureMaxArgs`
is read from the runtime through an opaque function, so the limit is recorded
as a number and compared with the runtime by the bridge check.
-/
def runtime : Resolve.RuntimeBoundary where
  closureMaxArgs := 16
  target := .lp64
  targetValid := by
    simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
      Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  inlineExpansion _ _ _ := none

/-- The function section emitted by the transparent emitter. -/
def functionSection : Surface.TranslationUnit :=
  match resolved.emit runtime with
  | .ok unit => unit
  | .error _ => { items := [] }

/-- The initialization text rendered by the transparent emitter. -/
def initializationText : String :=
  match
      Initialization.initializationAndMainText moduleName environment
        resolved.localDeclarations with
  | .ok text => text
  | .error _ => ""

/-- The complete C file of the transparent emitter. -/
def output : String :=
  Envelope.fileHeaderText moduleName environment.imports ++
    functionSection.render ++
    initializationText ++
    Envelope.fileFooterText

/--
This run as a `Recording`: the transcribed declarations, the internalized data,
and the answers of `environment` at `keepOpt`, `main`, the imports and the `Lean`
prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``keepOpt]
  localDeclarations := resolved.localDeclarations
  internalized := resolved.internalized
  otherModuleDeclarations := resolved.otherModuleDeclarations
  closureMaxArgs := runtime.closureMaxArgs

check_bridge recording

#guard recording.output.toOption == some output

end LeanCodegen.EndToEnd.KeepOpt
