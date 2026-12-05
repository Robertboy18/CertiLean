/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Unit
import LeanCodegen.Tactic.Kernel

/-!
# A one-declaration module: a function out of `Empty`

`emptyByte` is an ordinary Lean definition with an uninhabited parameter.
Lean 4.35's code generator compiles it while this module is elaborated, and
the impure LCNF it stores is `def emptyByte e : UInt8 := ⊥`: the whole body is
`unreach`, and the parameter, which no value inhabits, is a `UInt8` scalar.

This module records, as plain data, what the compiler and the C emitter
compute for the one-declaration call `emitCForDecls Source #[emptyByte]`:

* `declaration`, the impure declaration the compiler stores for `emptyByte`,
  and `internalDeclaration`, the declaration after the emitter's
  internalization;
* `environment` (from `EndToEnd.Recording`), the emitter's view of this
  module's environment;
* `recording`, these data as a `Recording`, with the environment's answers as
  tables.

`check_bridge recording` at the end of the file runs the real compiler,
preparation and emitter in this module's environment and fails the build unless
they compute the recorded declarations, environment answers, closure-arity
limit and C text. This is the emitter bridge for this module: the
kernel-checked certificates in `EndToEnd.EmptyByte` are stated over the
recorded data.
-/

namespace LeanCodegen.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC

/-- The definition whose generated C the end-to-end theorem is about. -/
def emptyByte (e : Empty) : UInt8 := nomatch e

/-- The module containing `emptyByte`, as passed to the emitter. -/
def moduleName : Name := `LeanCodegen.EndToEnd.EmptyByte.Source

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := #[``emptyByte]

/-- The parameter of the impure declaration the compiler stores. -/
def parameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := `e
  type := uint8
  borrow := false

/--
The impure LCNF declaration Lean's compiler produces for `emptyByte`: its body
is `unreach` at the result type `UInt8`. Arity reduction marks it for
inlining, as its argument is unused.
-/
def declaration : Decl .impure where
  name := ``emptyByte
  levelParams := []
  type := uint8
  params := #[parameter]
  value := .code (.unreach uint8)
  inlineAttr? := some .inline

/--
The parameter after the emitter's internalization, which refreshes the free
variable and gives the binder a unique name.
-/
def internalParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `e 1
  type := uint8
  borrow := false

/-- The declaration after the emitter's internalization. -/
def internalDeclaration : Decl .impure where
  name := ``emptyByte
  levelParams := []
  type := uint8
  params := #[internalParameter]
  value := .code (.unreach uint8)
  inlineAttr? := some .inline

/-- The C names and modes the emitter resolves for `emptyByte`. -/
def information : Direct.FunctionInfo where
  signature := internalDeclaration.toSignature
  cName := environment.symbolStem ``emptyByte
  declarationCName := environment.symbolStem ``emptyByte
  initName := "_init_" ++ environment.symbolStem ``emptyByte
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

/-- The impure binders of the internalized local context. -/
def locals : Resolve.LocalTable where
  params := [(internalParameter.fvarId, internalParameter)]

/--
The run of `emitCForDecls Source #[emptyByte]` as a `Recording`: the
transcribed declarations, the internalized data, the answers of `environment`
at `emptyByte`, `main`, the imports and the `Lean` prefix, and Lean's
closure-arity limit. `Lean.closureMaxArgs` is read from the runtime through an
opaque function, so the limit is recorded as a number and compared with the
runtime by the bridge check.
-/
def recording : Recording where
  moduleName
  declarationNames
  environment := .ofView environment [``emptyByte]
  localDeclarations := #[declaration]
  internalized := {
    declarations := #[internalDeclaration]
    locals := locals }
  otherModuleDeclarations := #[]
  closureMaxArgs := 16

check_bridge recording

end LeanCodegen.EndToEnd.EmptyByte
