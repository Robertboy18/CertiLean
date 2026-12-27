/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Unit
public import CertiLean.Base.Kernel
import all CertiLean.Tactic.Certify.Reduction

/-!
# A one-declaration module with a join point

`joinLit` binds `y` by a `match` on a `Bool` parameter and then tests `y`.
Lean 4.37's code generator compiles it while this module is elaborated, and the
impure LCNF it stores keeps the test as a join point:

```
def joinLit b x : UInt8 :=
  jp _jp.1 _y.2 : UInt8 :=
    let _x.3 := 0;
    let _x.4 := UInt8.decEq _y.2 _x.3;
    cases _x.4 : UInt8
    | Bool.false => return _y.2
    | Bool.true => let _x.5 := 1; return _x.5;
  cases b : UInt8
  | Bool.false => goto _jp.1 x
  | Bool.true => let _x.6 := 3; goto _jp.1 _x.6
```

The join body calls `UInt8.decEq`, which is `@[extern "lean_uint8_dec_eq"]`.

This module records, as plain data, what the compiler and the C emitter
compute for the one-declaration call `emitCForDecls Source #[joinLit]`:

* `declaration`, the impure declaration the compiler stores for `joinLit`, and
  `internalDeclaration`, the declaration after the emitter's internalization;
* `decEqSignature`, the signature of `UInt8.decEq` from the imported modules;
* `environment`, the emitter's view of this module's environment: the shared
  example view of `EndToEnd.Recording`, with the answers of the real
  environment at `UInt8.decEq`;
* `resolved`, the function section that the emitter's preparation run
  `Resolve.prepareFunctionSection` computes from it;
* `recording`, these data with the declaration names and the closure-arity
  limit `16` (`Lean.closureMaxArgs`, which the runtime returns through an
  opaque function).

`check_bridge recording` at the end of the file runs the real compiler,
preparation and emitter in this module's environment and fails the build unless
they compute the recorded declarations, environment answers, closure-arity limit
and C text. The certificate module adds `output`, the C text of these data, by
`certilean_certificate`, and the kernel checks that the transparent emitter on
the recording produces its function section and initialization text (`emit_eq`,
`initializationText_eq`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- The definition whose generated C the end-to-end theorem is about. -/
def joinLit (b : Bool) (x : UInt8) : UInt8 :=
  let y : UInt8 := match b with | true => 3 | false => x
  if y == 0 then 1 else y

/-- The module containing `joinLit`, as passed to the emitter. -/
def moduleName : Name := `CertiLeanExamples.JoinLit.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``joinLit]

/-! ## The impure declaration -/

/--
The `let` with free variable `_uniq.index` and binder name `binderName` that
binds the `UInt8` literal `value`.
-/
def literalLet (index : Nat) (binderName : Name) (value : UInt8) :
    LetDecl .impure where
  fvarId := uniqFVarId index
  binderName := binderName
  type := uint8
  value := .lit (.uint8 value)

/--
The `let` with binder name `binderName` that binds `UInt8.decEq _y _x` in the
join body, where `_x` is the literal `0` bound before it.
-/
def testLet (binderName : Name) : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := binderName
  type := uint8
  value := .fap ``UInt8.decEq #[.fvar (uniqFVarId 3), .fvar (uniqFVarId 4)]

/--
The join body with the given binder names for the literal `0`, the test and
the literal `1`: it compares `_y` with `0` by `UInt8.decEq` and returns `1` in
the `true` alternative and `_y` in the `false` one.
-/
def joinBody (zeroName testName oneName : Name) : Code .impure :=
  .let (literalLet 4 zeroName 0)
    (.let (testLet testName)
      (.cases (.mk ``UInt8 uint8 (uniqFVarId 5) #[
        .ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 3)),
        .ctorAlt (constructor ``Bool.true 1)
          (.let (literalLet 6 oneName 1) (.return (uniqFVarId 6)))])))

/-- The join point declaration with the given binder names. -/
def joinDeclaration (joinName yName zeroName testName oneName : Name) :
    FunDecl .impure :=
  .mk (uniqFVarId 7) joinName #[parameter 3 yName uint8] uint8
    (joinBody zeroName testName oneName)

/--
The body with the given binder names: the join point, then a `cases` on `b`
whose `false` alternative jumps with `x` and whose `true` alternative binds the
literal `3` and jumps with it.
-/
def body (joinName yName zeroName testName oneName threeName : Name) :
    Code .impure :=
  .jp (joinDeclaration joinName yName zeroName testName oneName)
    (.cases (.mk ``UInt8 uint8 (uniqFVarId 1) #[
      .ctorAlt (constructor ``Bool.false 0) (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 2)]),
      .ctorAlt (constructor ``Bool.true 1)
        (.let (literalLet 8 threeName 3) (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 8)]))]))

/-- The impure LCNF declaration Lean's compiler produces for `joinLit`. -/
def declaration : Decl .impure where
  name := ``joinLit
  levelParams := []
  type := uint8
  params := #[parameter 1 `b uint8, parameter 2 `x uint8]
  value := .code
    (body (.num `_jp 1) (.num `_y 2) (.num `_x 3) (.num `_x 4) (.num `_x 5)
      (.num `_x 6))
  inlineAttr? := none

/-- The parameters after the emitter's internalization. -/
def internalParameters : Array (Param .impure) := #[
  parameter 1 (.num `b 1) uint8,
  parameter 2 (.num `x 2) uint8]

/-- The join parameter after the emitter's internalization. -/
def internalJoinParameter : Param .impure :=
  parameter 3 (.num `_y 4) uint8

/--
The declaration after the emitter's internalization, which keeps the free
variables and gives each binder a unique name.
-/
def internalDeclaration : Decl .impure where
  name := ``joinLit
  levelParams := []
  type := uint8
  params := internalParameters
  value := .code
    (body (.num `_jp 3) (.num `_y 4) (.num `_x 5) (.num `_x 6) (.num `_x 7)
      (.num `_x 8))
  inlineAttr? := none

/-- The signature of `UInt8.decEq` that the emitter reads from the imports. -/
def decEqSignature : Signature .impure where
  name := ``UInt8.decEq
  levelParams := []
  type := uint8
  params := #[parameter 1 `a uint8, parameter 2 `b uint8]

/-! ## The environment and the prepared function section -/

/--
The module also imports the definitions used to reduce the resolver. The shared example
view has one exception at `UInt8.decEq`, which has no package, is `@[extern "lean_uint8_dec_eq"]`
for every backend and is an external C function.
-/
def environment : Resolve.EmitEnvironment :=
  { EndToEnd.environment with
    isModule := true
    imports := EndToEnd.environment.imports.push {
      module := `CertiLean.Tactic.Certify.Reduction, importAll := true, isExported := false }
    importPackage? := fun mod =>
      if mod == `CertiLean.Tactic.Certify.Reduction then some (some EndToEnd.package)
      else EndToEnd.environment.importPackage? mod
    symbolStem := fun name =>
      if name == ``UInt8.decEq then "l_UInt8_decEq"
      else EndToEnd.environment.symbolStem name
    externAttrData? := fun name =>
      if name == ``UInt8.decEq then
        some { entries := [.standard `all "lean_uint8_dec_eq"] }
      else none
    externNameFor? := fun backend name =>
      if backend == `c && name == ``UInt8.decEq then some "lean_uint8_dec_eq"
      else none
    isExternC := fun name => name == ``UInt8.decEq }

/-- The C names and modes the emitter resolves for `joinLit`. -/
def information : Direct.FunctionInfo :=
  ordinaryInfo internalDeclaration.toSignature (environment.symbolStem ``joinLit)

/--
The C names and modes the emitter resolves for `UInt8.decEq`: the C
declaration and every call use the extern name `lean_uint8_dec_eq`, and the C
declaration is external and omits erased parameters.
-/
def decEqInformation : Direct.FunctionInfo where
  signature := decEqSignature
  cName := environment.symbolStem ``UInt8.decEq
  declarationCName := "lean_uint8_dec_eq"
  initName := "_init_" ++ environment.symbolStem ``UInt8.decEq
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .standardExtern "lean_uint8_dec_eq"
  declarationIsExternal := true
  declarationOmitsErased := true

/--
The impure binders of the internalized local context, in the order of the
emitter's local table.
-/
def locals : Resolve.LocalTable where
  letDecls := [
    (uniqFVarId 5, testLet (.num `_x 6)),
    (uniqFVarId 6, literalLet 6 (.num `_x 7) 1),
    (uniqFVarId 4, literalLet 4 (.num `_x 5) 0),
    (uniqFVarId 8, literalLet 8 (.num `_x 8) 3)]
  params := [
    (uniqFVarId 2, internalParameters[1]),
    (uniqFVarId 1, internalParameters[0]),
    (uniqFVarId 3, internalJoinParameter)]
  funDecls := [
    (uniqFVarId 7,
      joinDeclaration (.num `_jp 3) (.num `_y 4) (.num `_x 5) (.num `_x 6)
        (.num `_x 7))]

/-- The function section prepared by the emitter for `declarationNames`. -/
def resolved : Resolve.FunctionSection where
  environment := environment
  localDeclarations := #[declaration]
  internalized := {
    declarations := #[internalDeclaration]
    locals := locals }
  otherModuleDeclarations := #[decEqSignature]
  functions := { entries := [information, decEqInformation] }
  functions_eq := by kernel_rfl

/--
This run as a `Recording`: the transcribed declarations, the internalized data,
the signature of `UInt8.decEq`, and the answers of `environment` at `joinLit`,
`UInt8.decEq`, `main`, the imports and the `Lean` prefix.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``joinLit, ``UInt8.decEq]
  localDeclarations := resolved.localDeclarations
  internalized := resolved.internalized
  otherModuleDeclarations := resolved.otherModuleDeclarations
  closureMaxArgs := 16

check_bridge recording

end CertiLean.EndToEnd.JoinLit
