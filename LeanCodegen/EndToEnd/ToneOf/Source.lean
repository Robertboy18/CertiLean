/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Unit
import LeanCodegen.Tactic.Kernel

/-!
# A two-declaration module: a call between generated functions

`tone : Color → UInt32` maps the three constructors of the enumeration `Color`
to `10`, `20` and `30`, and `toneOf c := tone c` calls it. `tone` is marked
`@[noinline]`, so Lean 4.35's code generator keeps the call: it represents
`Color` by its constructor index as a `UInt8` and stores the impure LCNF

```
def tone c : UInt32 :=
  cases c : UInt32
  | Color.red => let _x.1 := 10; return _x.1
  | Color.green => let _x.2 := 20; return _x.2
  | Color.blue => let _x.3 := 30; return _x.3

def toneOf c : UInt32 :=
  let _x.1 := tone c;
  return _x.1
```

in which the body of `toneOf` is a full application (`.fap`) of `tone`. Lean's
C emitter turns `tone` into a `switch` on its `uint8_t` parameter and the body
of `toneOf` into the call of `tone`'s C function on `toneOf`'s parameter.

This module records, as plain data, what the compiler and the C emitter
compute for the two-declaration call `emitCForDecls Source #[tone, toneOf]`:

* `toneDeclaration` and `toneOfDeclaration`, the impure declarations the
  compiler stores, and `internalToneDeclaration` and
  `internalToneOfDeclaration`, the declarations after the emitter's
  internalization, which gives the two declarations distinct free variables
  and their binders unique names;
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
recording returns `output`. The kernel-checked certificates in
`EndToEnd.ToneOf.Certificate` are stated over the recorded data.
-/

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

/-- An enumeration with three constructors. -/
inductive Color where
  | red
  | green
  | blue

/-- The callee: a `noinline` function of the enumeration. -/
@[noinline] def tone (c : Color) : UInt32 :=
  match c with
  | .red => 10
  | .green => 20
  | .blue => 30

/-- The caller, whose generated C calls the C function of `tone`. -/
def toneOf (c : Color) : UInt32 := tone c

/-- The module containing `tone` and `toneOf`, as passed to the emitter. -/
def moduleName : Name := `LeanCodegen.EndToEnd.ToneOf.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``tone, ``toneOf]

/-! ## The declarations the compiler stores -/

/--
The parameter `c` of both stored declarations: the compiler numbers the free
variables of each declaration from `_uniq.1`.
-/
def parameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := `c
  type := uint8
  borrow := false

/-- The `let` binding the literal `10` in the `red` alternative of `tone`. -/
def redLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 1
  type := uint32
  value := .lit (.uint32 10)

/-- The `let` binding the literal `20` in the `green` alternative of `tone`. -/
def greenLet : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 2
  type := uint32
  value := .lit (.uint32 20)

/-- The `let` binding the literal `30` in the `blue` alternative of `tone`. -/
def blueLet : LetDecl .impure where
  fvarId := uniqFVarId 4
  binderName := .num `_x 3
  type := uint32
  value := .lit (.uint32 30)

/-- The alternatives of the `cases` in `tone`, in constructor order. -/
def alternatives : List (Alt .impure) := [
  .ctorAlt (constructor ``Color.red 0) (.let redLet (.return redLet.fvarId)),
  .ctorAlt (constructor ``Color.green 1)
    (.let greenLet (.return greenLet.fvarId)),
  .ctorAlt (constructor ``Color.blue 2)
    (.let blueLet (.return blueLet.fvarId))]

/-- The `cases` on the parameter that forms the body of `tone`. -/
def caseInfo : Cases .impure :=
  .mk ``UInt8 uint32 parameter.fvarId ⟨alternatives⟩

/--
The impure LCNF declaration Lean's compiler produces for `tone`. It keeps the
`noinline` attribute of the source.
-/
def toneDeclaration : Decl .impure where
  name := ``tone
  levelParams := []
  type := uint32
  params := #[parameter]
  value := .code (.cases caseInfo)
  inlineAttr? := some .noinline

/-- The `let` binding the result of the full application `tone c` in `toneOf`. -/
def callLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 1
  type := uint32
  value := .fap ``tone #[.fvar parameter.fvarId]

/-- The impure LCNF declaration Lean's compiler produces for `toneOf`. -/
def toneOfDeclaration : Decl .impure where
  name := ``toneOf
  levelParams := []
  type := uint32
  params := #[parameter]
  value := .code (.let callLet (.return callLet.fvarId))
  inlineAttr? := none

/-! ## The declarations after the emitter's internalization -/

/--
The parameter of `tone` after the emitter's internalization, which keeps the
free variable and gives the binder a unique name.
-/
def internalToneParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `c 1
  type := uint8
  borrow := false

/-- The alternatives of `tone` after the emitter's internalization. -/
def internalAlternatives : List (Alt .impure) := [
  .ctorAlt (constructor ``Color.red 0)
    (.let EndToEnd.redLet (.return EndToEnd.redLet.fvarId)),
  .ctorAlt (constructor ``Color.green 1)
    (.let EndToEnd.greenLet (.return EndToEnd.greenLet.fvarId)),
  .ctorAlt (constructor ``Color.blue 2)
    (.let EndToEnd.blueLet (.return EndToEnd.blueLet.fvarId))]

/-- The `cases` of `tone` after the emitter's internalization. -/
def internalCaseInfo : Cases .impure :=
  .mk ``UInt8 uint32 internalToneParameter.fvarId ⟨internalAlternatives⟩

/-- The declaration of `tone` after the emitter's internalization. -/
def internalToneDeclaration : Decl .impure where
  name := ``tone
  levelParams := []
  type := uint32
  params := #[internalToneParameter]
  value := .code (.cases internalCaseInfo)
  inlineAttr? := some .noinline

/--
The parameter of `toneOf` after the emitter's internalization, which gives it
a free variable distinct from those of `tone`.
-/
def internalToneOfParameter : Param .impure where
  fvarId := uniqFVarId 5
  binderName := .num `c 5
  type := uint8
  borrow := false

/-- The call `let` of `toneOf` after the emitter's internalization. -/
def internalCallLet : LetDecl .impure where
  fvarId := uniqFVarId 6
  binderName := .num `_x 6
  type := uint32
  value := .fap ``tone #[.fvar internalToneOfParameter.fvarId]

/-- The declaration of `toneOf` after the emitter's internalization. -/
def internalToneOfDeclaration : Decl .impure where
  name := ``toneOf
  levelParams := []
  type := uint32
  params := #[internalToneOfParameter]
  value := .code (.let internalCallLet (.return internalCallLet.fvarId))
  inlineAttr? := none

/-! ## The prepared function section and the emitted C -/

/-- The C names and modes the emitter resolves for `tone`. -/
def toneInformation : Direct.FunctionInfo where
  signature := internalToneDeclaration.toSignature
  cName := environment.symbolStem ``tone
  declarationCName := environment.symbolStem ``tone
  initName := "_init_" ++ environment.symbolStem ``tone
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/-- The C names and modes the emitter resolves for `toneOf`. -/
def toneOfInformation : Direct.FunctionInfo where
  signature := internalToneOfDeclaration.toSignature
  cName := environment.symbolStem ``toneOf
  declarationCName := environment.symbolStem ``toneOf
  initName := "_init_" ++ environment.symbolStem ``toneOf
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/--
The impure binders of the internalized local context of both declarations, in
the order of the emitter's local table.
-/
def locals : Resolve.LocalTable where
  letDecls := [
    (EndToEnd.redLet.fvarId, EndToEnd.redLet),
    (internalCallLet.fvarId, internalCallLet),
    (EndToEnd.blueLet.fvarId, EndToEnd.blueLet),
    (EndToEnd.greenLet.fvarId, EndToEnd.greenLet)]
  params := [
    (internalToneOfParameter.fvarId, internalToneOfParameter),
    (internalToneParameter.fvarId, internalToneParameter)]

/-- The function section prepared by the emitter for `declarationNames`. -/
def resolved : Resolve.FunctionSection where
  environment := environment
  localDeclarations := #[toneDeclaration, toneOfDeclaration]
  internalized := {
    declarations := #[internalToneDeclaration, internalToneOfDeclaration]
    locals := locals }
  otherModuleDeclarations := #[]
  functions := { entries := [toneInformation, toneOfInformation] }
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
and the answers of `environment` at `tone`, `toneOf`, `main`, the imports and
the `Lean` prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``tone, ``toneOf]
  localDeclarations := resolved.localDeclarations
  internalized := resolved.internalized
  otherModuleDeclarations := resolved.otherModuleDeclarations
  closureMaxArgs := runtime.closureMaxArgs

check_bridge recording

#guard recording.output.toOption == some output

end LeanCodegen.EndToEnd.ToneOf
