/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Unit
import CertiLean.Tactic.Kernel

/-!
# A one-declaration module: `firstExport` keeps the first field of an owned pair

`firstExport p` returns the first component of its argument
`p : Option UInt32 × UInt32`. The definition is exported under the C name
`t3_first_export`, so Lean 4.35's code generator keeps its parameter owned. A
pair is always a heap object, so the parameter has the impure type `obj`. The
body projects the first field, increments it, releases the pair with an
unchecked decrement and returns the field:

```
def firstExport p : tobj :=
  let fst := oproj[0] p;
  inc fst;
  dec[ref] p;
  return fst
```

The emitter turns the projection into `lean_ctor_get(v_p_1_, 0)`, the increment
into `lean_inc(v_fst_2_);`, the decrement into `lean_dec_ref(v_p_1_);` and names
the C function `t3_first_export`. When the pair's count is one, the decrement
frees the pair and decrements the first field, whose count the increment raised
to at least two; the second field is a boxed `UInt32`.

This module records, as plain data, what the compiler and the C emitter
compute for the one-declaration call `emitCForDecls Source #[firstExport]`:

* `declaration`, the impure declaration the compiler stores for `firstExport`,
  and `internalDeclaration`, the declaration after the emitter's
  internalization, which gives the binders unique names;
* `environment`, the emitter's view of this module's environment, including
  the export name;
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

namespace CertiLean.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- The definition whose generated C the end-to-end theorem is about. -/
@[export t3_first_export]
def firstExport (p : Option UInt32 × UInt32) : Option UInt32 := p.1

/-- The module containing `firstExport`, as passed to the emitter. -/
def moduleName : Name := `CertiLean.EndToEnd.FirstExport.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``firstExport]

/-- The C name under which `firstExport` is exported. -/
def exportedName : Name := `t3_first_export

/-- The projection of field 0 of `p`, with binder name `binderName`. -/
def projectionDecl (binderName : Name) : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := binderName
  type := tobj
  value := .oproj 0 (uniqFVarId 1)

/--
The impure LCNF body of `firstExport`, with `let` binder name `binderName`: the
projection of field 0 of `p`, one checked, non-persistent increment of the
field, one unchecked, non-persistent decrement of `p`, then `return` of the
field.
-/
abbrev code (binderName : Name) : Code .impure :=
  .let (projectionDecl binderName)
    (.inc (uniqFVarId 2) 1 true false
      (.dec (uniqFVarId 1) 1 false false none
        (.return (uniqFVarId 2))))

/-- The impure LCNF declaration Lean's compiler produces for `firstExport`. -/
def declaration : Decl .impure where
  name := ``firstExport
  levelParams := []
  type := tobj
  params := #[parameter 1 `p obj]
  value := .code (code `fst)
  inlineAttr? := none

/--
The declaration after the emitter's internalization, which keeps the free
variables and renames the binders `p` to `p.1` and `fst` to `fst.2`.
-/
def internalDeclaration : Decl .impure where
  name := ``firstExport
  levelParams := []
  type := tobj
  params := #[parameter 1 (.num `p 1) obj]
  value := .code (code (.num `fst 2))
  inlineAttr? := none

/--
The emitter's view of this module's environment. It answers every query the
emitter makes for this module as the real environment does; the bridge check
compares each answer.
-/
def environment : Resolve.EmitEnvironment where
  imports := #[
    { module := `Init },
    { module := `Init, isMeta := true },
    { module := `CertiLean.Program.Unit },
    { module := `CertiLean.Tactic.Kernel }]
  isModule := false
  package? := some package
  importPackage? moduleName :=
    if moduleName == `Init then
      some none
    else if moduleName == `CertiLean.Program.Unit ||
        moduleName == `CertiLean.Tactic.Kernel then
      some (some package)
    else
      none
  usesModuleFrom modulePrefix := modulePrefix == `Lean
  constantType? _ := none
  exportName? name := if name == ``firstExport then some exportedName else none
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

/-- The C names and modes the emitter resolves for `firstExport`. -/
def information : Direct.FunctionInfo where
  signature := internalDeclaration.toSignature
  cName := "t3_first_export"
  declarationCName := "t3_first_export"
  initName := "_init_t3_first_export"
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/-- The impure binders of the internalized local context. -/
def locals : Resolve.LocalTable where
  letDecls := [(uniqFVarId 2, projectionDecl (.num `fst 2))]
  params := [(uniqFVarId 1, parameter 1 (.num `p 1) obj)]

/--
This run as a `Recording`: the transcribed declarations, the internalized data,
and the answers of `environment` at `firstExport`, `main`, the imports and the
`Lean` prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``firstExport]
  localDeclarations := #[declaration]
  internalized := {
    declarations := #[internalDeclaration]
    locals := locals }
  otherModuleDeclarations := #[]
  closureMaxArgs := 16

check_bridge recording

end CertiLean.EndToEnd.FirstExport
