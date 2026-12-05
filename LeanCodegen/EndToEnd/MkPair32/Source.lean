/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Unit
import LeanCodegen.Tactic.Kernel

/-!
# A one-declaration module: `mkPair32`, a constructor with a scalar field

`mkPair32 x y z` is the structure `⟨x, y, z⟩ : Pair32` with two `Nat` fields
and one `UInt32` field. Lean 4.35's code generator compiles it while this
module is elaborated. The impure LCNF it stores allocates the constructor with
two object fields and four scalar bytes, and stores the `UInt32` into the
scalar area with `sset`:

```
def mkPair32 x y z : obj :=
  let _x.1 := ctor_0.0.4[Pair32.mk] x y;
  sset _x.1[2, 0] := z;
  return _x.1
```

The emitter's preparation run renames the binders to `x.1`, `y.2`, `z.3` and
`_x.4` and turns the body into `v___x_4_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_4_, 0, v_x_1_); lean_ctor_set(v___x_4_, 1, v_y_2_);
lean_ctor_set_uint32(v___x_4_, sizeof(void*)*2, v_z_3_); return v___x_4_;`.

This module records, as plain data, what the compiler and the C emitter
compute for the one-declaration call `emitCForDecls Source #[mkPair32]`:

* `declaration`, the impure declaration the compiler stores for `mkPair32`,
  and `internalDeclaration`, the declaration after the emitter's
  internalization, which renames the binders and keeps the free variables;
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

namespace LeanCodegen.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

/-- A structure with two object fields and one `UInt32` field. -/
structure Pair32 where
  first : Nat
  second : Nat
  third : UInt32

/-- The definition whose generated C the end-to-end theorem is about. -/
def mkPair32 (x y : Nat) (z : UInt32) : Pair32 := ⟨x, y, z⟩

/-- The module containing `mkPair32`, as passed to the emitter. -/
def moduleName : Name := `LeanCodegen.EndToEnd.MkPair32.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``mkPair32]

/-- A `Nat` parameter, of impure type `tobj`, with binder name `binderName`. -/
def objectParameter (fvarId : FVarId) (binderName : Name) : Param .impure where
  fvarId := fvarId
  binderName := binderName
  type := tobj
  borrow := false

/-- The `UInt32` parameter with binder name `binderName`. -/
def scalarParameter (binderName : Name) : Param .impure where
  fvarId := uniqFVarId 3
  binderName := binderName
  type := uint32
  borrow := false

/--
The constructor information of `Pair32.mk`: tag 0, two object fields, no
`size_t` fields and four scalar bytes.
-/
def pairInfo : CtorInfo where
  name := ``Pair32.mk
  cidx := 0
  size := 2
  usize := 0
  ssize := 4

/-- The `let` that allocates `Pair32.mk`, with binder name `binderName`. -/
def ctorDecl (binderName : Name) : LetDecl .impure where
  fvarId := uniqFVarId 4
  binderName := binderName
  type := obj
  value := .ctor pairInfo #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 2)]

/--
The impure LCNF body with the constructor binder name `ctorName`: the
allocation, the store of `z` at scalar offset 0 after the two object fields,
and the return.
-/
def namedBody (ctorName : Name) : Code .impure :=
  .let (ctorDecl ctorName) (.sset (uniqFVarId 4) 2 0 (uniqFVarId 3) uint32 (.return (uniqFVarId 4)))

/-- The parameters with the binder names `xName`, `yName` and `zName`. -/
def namedParameters (xName yName zName : Name) : Array (Param .impure) :=
  #[objectParameter (uniqFVarId 1) xName, objectParameter (uniqFVarId 2) yName,
    scalarParameter zName]

/-- The impure LCNF declaration Lean's compiler produces for `mkPair32`. -/
def declaration : Decl .impure where
  name := ``mkPair32
  levelParams := []
  type := obj
  params := namedParameters `x `y `z
  value := .code (namedBody (.num `_x 1))
  inlineAttr? := none

/--
The declaration after the emitter's internalization, which keeps the free
variables and gives each binder a unique name.
-/
def internalDeclaration : Decl .impure where
  name := ``mkPair32
  levelParams := []
  type := obj
  params := namedParameters (.num `x 1) (.num `y 2) (.num `z 3)
  value := .code (namedBody (.num `_x 4))
  inlineAttr? := none

/-- The C names and modes the emitter resolves for `mkPair32`. -/
def information : Direct.FunctionInfo where
  signature := internalDeclaration.toSignature
  cName := environment.symbolStem ``mkPair32
  declarationCName := environment.symbolStem ``mkPair32
  initName := "_init_" ++ environment.symbolStem ``mkPair32
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/-- The impure binders of the internalized local context. -/
def locals : Resolve.LocalTable where
  letDecls := [(uniqFVarId 4, ctorDecl (.num `_x 4))]
  params := [
    (uniqFVarId 2, objectParameter (uniqFVarId 2) (.num `y 2)),
    (uniqFVarId 1, objectParameter (uniqFVarId 1) (.num `x 1)),
    (uniqFVarId 3, scalarParameter (.num `z 3))]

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
and the answers of `environment` at `mkPair32`, `main`, the imports and the `Lean`
prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``mkPair32]
  localDeclarations := resolved.localDeclarations
  internalized := resolved.internalized
  otherModuleDeclarations := resolved.otherModuleDeclarations
  closureMaxArgs := runtime.closureMaxArgs

check_bridge recording

#guard recording.output.toOption == some output

end LeanCodegen.EndToEnd.MkPair32
