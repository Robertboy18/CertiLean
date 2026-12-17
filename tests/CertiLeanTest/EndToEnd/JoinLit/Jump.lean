/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.HeaderHelpers
import CertiLeanTest.EndToEnd.JoinLit.Placement
import CertiLean.Simulation.Concrete.Cases.If
import CertiLean.Simulation.Concrete.Jump.Recursive

/-!
# The lexical root and the program environment of `joinLit`

`joinLit`'s body declares one join point `_jp.3`, and both alternatives of the
`cases` that follows jump to it. `lexicalRoot` is the parameters and body of
`joinLit`, the root of its lexical entries (`lexicalRoot_body`), and
`programEnvironment` is `joinLit`'s instance of the complete-program
environment, from the emitted names `functionNames` of its generated function.
-/

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The lexical root -/

/-- The parameters and body of `joinLit` after internalization. -/
def lexicalRoot : LexicalRoot where
  parameters := internalParameters.toList
  body := code

/--
The continuation of the join declaration that heads `code`: a `cases` on `b`
that jumps with `x` or with the literal `3`.
-/
abbrev continuation : Code .impure :=
  .cases (.mk ``UInt8 uint8 (uniqFVarId 1) #[
    .ctorAlt (constructor ``Bool.false 0) (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 2)]),
    .ctorAlt (constructor ``Bool.true 1)
      (.let (literalLet 8 (.num `_x 8) 3)
        (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 8)]))])

/-- The body of `lexicalRoot` is the join declaration `joinTarget` before
`continuation`. -/
theorem lexicalRoot_body :
    lexicalRoot.body = .jp joinTarget continuation :=
  rfl

/-! ## The complete-program premises of the jump law -/

/--
The emitted names of `joinLit`'s generated function: its start placement in
`lowered`, emitted from `internalDeclaration` in the context of `resolved`.
-/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := code
  lowered := lowered
  continuation := continuation
  placement := placement continuation
  function_eq := rfl
  baseContext := resolved.context JoinLit.runtime
  declaration := internalDeclaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := by kernel_rfl
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/--
The complete-program environment of `joinLit`'s generated function: `checked`
is the program of `programCertificate`, the emitter context is the one of
`internalDeclaration`, and `functionNames`.
-/
certilean_certificate programEnvironment

end

end CertiLean.EndToEnd.JoinLit
