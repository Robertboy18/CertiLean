/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Unit
import LeanCodegen.Tactic.Kernel

/-!
# A three-declaration module: a partial application and a closure application

`pair x y := (x, y)` builds a pair of natural numbers, `applyTo f y := f y`
applies a closure, and `pairWith x y := applyTo (pair x) y` passes the partial
application `pair x` to `applyTo`. `pair` and `applyTo` are marked
`@[noinline]` and `applyTo` is not specialized, so Lean 4.35's code generator
keeps both the partial application and the closure application. It stores the
impure LCNF

```
def pair x y : obj :=
  let _x.1 := ctor_0[Prod.mk] x y;
  return _x.1

def applyTo f y : obj :=
  let _x.1 := f y;
  return _x.1

def pairWith x y : obj :=
  let _x.1 := pap pair x;
  let _x.2 := applyTo _x.1 y;
  return _x.2
```

in which the body of `applyTo` is a closure application (`.fvar f #[y]`, the
`ap` of the IR) and the first `let` of `pairWith` is a partial application
(`.pap`). Lean's C emitter turns the closure application into
`lean_apply_1(f, y)` and the partial application into
`lean_alloc_closure((void*)(pair), 2, 1)` followed by
`lean_closure_set(_x, 0, x)`.

This module records, as plain data, what the compiler and the C emitter
compute for the call `emitCForDecls Source #[pair, applyTo, pairWith]`:

* `pairDeclaration`, `applyToDeclaration` and `pairWithDeclaration`, the impure
  declarations the compiler stores, and their internalized forms, in which the
  three declarations have distinct free variables and their binders unique
  names;
* `environment` (from `EndToEnd.Recording`), the emitter's view of this
  module's environment;
* `resolved`, the function section that the emitter's preparation run
  `Resolve.prepareFunctionSection` computes from it;
* `output`, the C text of the transparent emitter on that data.

`check_bridge recording` at the end of the file runs the real compiler,
preparation and emitter in this module's environment and fails the build unless
they compute the recorded declarations, environment answers, closure-arity
limit and C text; `#guard` then checks that the transparent emitter on the
recording returns `output`. The kernel-checked certificates in
`EndToEnd.PairWith.Certificate` are stated over the recorded data.
-/

namespace LeanCodegen.EndToEnd.PairWith

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

/-- The function whose partial application is passed as a closure. -/
@[noinline] def pair (x y : Nat) : Nat × Nat := (x, y)

/-- A higher-order function whose generated C applies its closure argument. -/
@[noinline] def applyTo (f : Nat → Nat × Nat) (y : Nat) : Nat × Nat := f y

/-- The caller, whose generated C allocates the closure of `pair x`. -/
def pairWith (x y : Nat) : Nat × Nat := applyTo (pair x) y

/-- The module containing the three declarations, as passed to the emitter. -/
def moduleName : Name := `LeanCodegen.EndToEnd.PairWith.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``pair, ``applyTo, ``pairWith]

/--
The constructor information of `Prod.mk`: tag 0, two object fields, no
`size_t` fields and no scalar bytes.
-/
def prodInfo : CtorInfo where
  name := ``Prod.mk
  cidx := 0
  size := 2
  usize := 0
  ssize := 0

/-! ## The declarations, with their free variables numbered from `first` -/

/-- The `let` of `pair` that allocates `Prod.mk`, with free variables from `first`. -/
def pairLet (first : Nat) (name : Name) : LetDecl .impure where
  fvarId := uniqFVarId (first + 2)
  binderName := name
  type := obj
  value := .ctor prodInfo #[.fvar (uniqFVarId first), .fvar (uniqFVarId (first + 1))]

/-- A declaration of `pair` whose free variables are numbered from `first`. -/
def pairWithBinders (first : Nat) (x y result : Name) : Decl .impure where
  name := ``pair
  levelParams := []
  type := obj
  params := #[parameter first x tobj, parameter (first + 1) y tobj]
  value := .code (.let (pairLet first result) (.return (uniqFVarId (first + 2))))
  inlineAttr? := some .noinline

/-- The closure application of `applyTo`, with free variables from `first`. -/
def applyLet (first : Nat) (name : Name) : LetDecl .impure where
  fvarId := uniqFVarId (first + 2)
  binderName := name
  type := obj
  value := .fvar (uniqFVarId first) #[.fvar (uniqFVarId (first + 1))]

/-- A declaration of `applyTo` whose free variables are numbered from `first`. -/
def applyToWithBinders (first : Nat) (f y result : Name) : Decl .impure where
  name := ``applyTo
  levelParams := []
  type := obj
  params := #[parameter first f obj, parameter (first + 1) y tobj]
  value := .code (.let (applyLet first result) (.return (uniqFVarId (first + 2))))
  inlineAttr? := some .noinline

/-- The partial application `pap pair x` of `pairWith`, with free variables from `first`. -/
def papLet (first : Nat) (name : Name) : LetDecl .impure where
  fvarId := uniqFVarId (first + 2)
  binderName := name
  type := obj
  value := .pap ``pair #[.fvar (uniqFVarId first)]

/-- The full application of `applyTo` in `pairWith`, with free variables from `first`. -/
def callLet (first : Nat) (name : Name) : LetDecl .impure where
  fvarId := uniqFVarId (first + 3)
  binderName := name
  type := obj
  value := .fap ``applyTo #[.fvar (uniqFVarId (first + 2)), .fvar (uniqFVarId (first + 1))]

/-- A declaration of `pairWith` whose free variables are numbered from `first`. -/
def pairWithWithBinders (first : Nat) (x y closure result : Name) : Decl .impure where
  name := ``pairWith
  levelParams := []
  type := obj
  params := #[parameter first x tobj, parameter (first + 1) y tobj]
  value := .code
    (.let (papLet first closure)
      (.let (callLet first result) (.return (uniqFVarId (first + 3)))))
  inlineAttr? := none

/-! ## The declarations the compiler stores -/

/-- The impure LCNF declaration Lean's compiler produces for `pair`. -/
def pairDeclaration : Decl .impure := pairWithBinders 1 `x `y (.num `_x 1)

/-- The impure LCNF declaration Lean's compiler produces for `applyTo`. -/
def applyToDeclaration : Decl .impure := applyToWithBinders 1 `f `y (.num `_x 1)

/-- The impure LCNF declaration Lean's compiler produces for `pairWith`. -/
def pairWithDeclaration : Decl .impure :=
  pairWithWithBinders 1 `x `y (.num `_x 1) (.num `_x 2)

/-! ## The declarations after the emitter's internalization -/

/-- The declaration of `pair` after the emitter's internalization. -/
def internalPairDeclaration : Decl .impure :=
  pairWithBinders 1 (.num `x 1) (.num `y 2) (.num `_x 3)

/-- The declaration of `applyTo` after the emitter's internalization. -/
def internalApplyToDeclaration : Decl .impure :=
  applyToWithBinders 4 (.num `f 4) (.num `y 5) (.num `_x 6)

/-- The declaration of `pairWith` after the emitter's internalization. -/
def internalPairWithDeclaration : Decl .impure :=
  pairWithWithBinders 7 (.num `x 7) (.num `y 8) (.num `_x 9) (.num `_x 10)

/-! ## The prepared function section and the emitted C -/

/-- The C names and modes the emitter resolves for the local declaration `declaration`. -/
def information (declaration : Decl .impure) : Direct.FunctionInfo where
  signature := declaration.toSignature
  cName := environment.symbolStem declaration.name
  declarationCName := environment.symbolStem declaration.name
  initName := "_init_" ++ environment.symbolStem declaration.name
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/--
The impure binders of the internalized local context of the three
declarations, in the order of the emitter's local table.
-/
def locals : Resolve.LocalTable where
  letDecls := [
    (uniqFVarId 9, papLet 7 (.num `_x 9)),
    (uniqFVarId 6, applyLet 4 (.num `_x 6)),
    (uniqFVarId 3, pairLet 1 (.num `_x 3)),
    (uniqFVarId 10, callLet 7 (.num `_x 10))]
  params := [
    (uniqFVarId 2, parameter 2 (.num `y 2) tobj),
    (uniqFVarId 5, parameter 5 (.num `y 5) tobj),
    (uniqFVarId 1, parameter 1 (.num `x 1) tobj),
    (uniqFVarId 7, parameter 7 (.num `x 7) tobj),
    (uniqFVarId 4, parameter 4 (.num `f 4) obj),
    (uniqFVarId 8, parameter 8 (.num `y 8) tobj)]

/-- The function section prepared by the emitter for `declarationNames`. -/
def resolved : Resolve.FunctionSection where
  environment := environment
  localDeclarations := #[pairDeclaration, applyToDeclaration, pairWithDeclaration]
  internalized := {
    declarations := #[internalPairDeclaration, internalApplyToDeclaration,
      internalPairWithDeclaration]
    locals := locals }
  otherModuleDeclarations := #[]
  functions := { entries := [information internalPairDeclaration,
    information internalApplyToDeclaration, information internalPairWithDeclaration] }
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
and the answers of `environment` at `pair`, `applyTo`, `pairWith`, `main`, the
imports and the `Lean` prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``pair, ``applyTo, ``pairWith]
  localDeclarations := resolved.localDeclarations
  internalized := resolved.internalized
  otherModuleDeclarations := resolved.otherModuleDeclarations
  closureMaxArgs := runtime.closureMaxArgs

check_bridge recording

#guard recording.output.toOption == some output

end LeanCodegen.EndToEnd.PairWith
