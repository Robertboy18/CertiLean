/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Unit
import LeanCodegen.Tactic.Kernel

/-!
# A one-declaration module: `dropExport` drops an owned pair

`dropExport p` ignores its argument `p : Option UInt32 × Nat` and returns the
`UInt32` literal `7`. The definition is exported under the C name
`t3_drop_export`, so Lean 4.35's code generator keeps its parameter owned. A
pair is always a heap object, so the parameter has the impure type `obj`, and
the body releases it with an unchecked decrement before returning the literal:

```
def dropExport p : UInt32 :=
  dec[ref] p;
  let _x.1 := 7;
  return _x.1
```

The emitter turns the decrement into `lean_dec_ref(v_p_1_);` and names the C
function `t3_drop_export`.

This module records, as plain data, what the compiler and the C emitter
compute for the one-declaration call `emitCForDecls Source #[dropExport]`:

* `declaration`, the impure declaration the compiler stores for `dropExport`,
  and `internalDeclaration`, the declaration after the emitter's
  internalization, which gives the binders unique names;
* `environment`, the emitter's view of this module's environment, including
  the export name;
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

namespace LeanCodegen.EndToEnd.DropExport

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

set_option linter.unusedVariables false in
/-- The definition whose generated C the end-to-end theorem is about. -/
@[export t3_drop_export]
def dropExport (p : Option UInt32 × Nat) : UInt32 := 7

/-- The module containing `dropExport`, as passed to the emitter. -/
def moduleName : Name := `LeanCodegen.EndToEnd.DropExport.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``dropExport]

/-- The C name under which `dropExport` is exported. -/
def exportedName : Name := `t3_drop_export

/-- The `let` binding the literal `7`, with binder name `binderName`. -/
def letDeclaration (binderName : Name) : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := binderName
  type := uint32
  value := .lit (.uint32 7)

/--
The impure LCNF body of `dropExport`, with `let` binder name `binderName`: one
unchecked, non-persistent decrement of `p`, then the literal `7`, returned.
-/
abbrev code (binderName : Name) : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none
    (.let (letDeclaration binderName)
      (.return (letDeclaration binderName).fvarId))

/--
The impure LCNF declaration Lean's compiler produces for `dropExport`. Arity
reduction marks it for inlining, as its argument is unused in the pure body.
-/
def declaration : Decl .impure where
  name := ``dropExport
  levelParams := []
  type := uint32
  params := #[parameter 1 `p obj]
  value := .code (code (.num `_x 1))
  inlineAttr? := some .inline

/--
The declaration after the emitter's internalization, which keeps the free
variables and renames the binders `p` to `p.1` and `_x.1` to `_x.2`.
-/
def internalDeclaration : Decl .impure where
  name := ``dropExport
  levelParams := []
  type := uint32
  params := #[parameter 1 (.num `p 1) obj]
  value := .code (code (.num `_x 2))
  inlineAttr? := some .inline

/--
The emitter's view of this module's environment. It answers every query the
emitter makes for this module as the real environment does; the bridge check
compares each answer.
-/
def environment : Resolve.EmitEnvironment where
  imports := #[
    { module := `Init },
    { module := `Init, isMeta := true },
    { module := `LeanCodegen.Program.Unit },
    { module := `LeanCodegen.Tactic.Kernel }]
  isModule := false
  package? := some package
  importPackage? moduleName :=
    if moduleName == `Init then
      some none
    else if moduleName == `LeanCodegen.Program.Unit ||
        moduleName == `LeanCodegen.Tactic.Kernel then
      some (some package)
    else
      none
  usesModuleFrom modulePrefix := modulePrefix == `Lean
  constantType? _ := none
  exportName? name := if name == ``dropExport then some exportedName else none
  symbolStem name := Mangle.name name ("lp_" ++ Mangle.string package ++ "_")
  isSimpleGroundDecl _ := false
  isClosedTermName _ := false
  externAttrData? _ := none
  externNameFor? _ _ := none
  isExternC _ := false
  hasInitAttr _ := false
  isIOUnitInitFn _ := false
  isIOUnitBuiltinInitFn _ := false
  initFnName? _ := none
  builtinInitFnName? _ := none
  isMarkedMeta _ := false

/-- The C names and modes the emitter resolves for `dropExport`. -/
def information : Direct.FunctionInfo where
  signature := internalDeclaration.toSignature
  cName := "t3_drop_export"
  declarationCName := "t3_drop_export"
  initName := "_init_t3_drop_export"
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/-- The impure binders of the internalized local context. -/
def locals : Resolve.LocalTable where
  letDecls := [((letDeclaration (.num `_x 2)).fvarId, letDeclaration (.num `_x 2))]
  params := [(uniqFVarId 1, parameter 1 (.num `p 1) obj)]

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
and the answers of `environment` at `dropExport`, `main`, the imports and the `Lean`
prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``dropExport]
  localDeclarations := resolved.localDeclarations
  internalized := resolved.internalized
  otherModuleDeclarations := resolved.otherModuleDeclarations
  closureMaxArgs := runtime.closureMaxArgs

check_bridge recording

#guard recording.output.toOption == some output

end LeanCodegen.EndToEnd.DropExport
