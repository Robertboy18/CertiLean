/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.MkPair32.Exclusive
import CertiLean.EndToEnd.Body.Search

/-!
# Tests of the `isShared` node of the body validator

The node `BodyWitness.isShared` takes `let c : UInt8 := isShared x` in a counted body, when the
profile has the exclusivity chain (`BodyProfile.exclusive`). On the program of `mkPair32`, whose
header has the Clight1 bodies of `lean_is_st` and `lean_is_exclusive`, the profile
`exclusiveProfile` has it:

* `isShared_ready`: the check accepts the let, and `CalleeBodyReadyWith` of the counted body
  follows from that of the rest;
* rejections: the check is `false` in an uncounted body, under the empty profile, and for a
  result type other than `UInt8`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.MkPair32

namespace CertiLeanTest.Body.IsShared

/-- `let c : UInt8 := isShared x`. -/
def isSharedLet : LetDecl .impure :=
  { fvarId := ⟨`c⟩, binderName := `c, type := ImpureType.uint8, value := .isShared ⟨`x⟩ }

/-- The counted check of `exclusiveProfile` accepts the let, before a hole for the rest. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee checked runtime} (next : Code .impure) :
    BodyModule.checkAt (exclusiveProfile runtime primitives) ({} : BodyModule checked functions) P
      callee true (.isShared .hole) (.let isSharedLet next) = true := by
  validate_rfl

/-- The step of the node: `CalleeBodyReadyWith` of the counted body from that of the rest. -/
theorem isShared_ready {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee checked runtime}
    {pointers : List (Name × Clight.Ident)} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool} {next : Code .impure}
    (rest : CalleeBodyReadyWith programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions callee true
      pointers cells tails false next) :
    CalleeBodyReadyWith programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions callee true
      pointers cells tails false (.let isSharedLet next) :=
  BodyProfile.checkIsShared_sound (profile := exclusiveProfile runtime primitives) rfl
    (exclusiveProfile_checkIsShared runtime primitives _ _ _) rest

/-- An `isShared` let in an uncounted body stays rejected. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee checked runtime} (next : Code .impure) :
    BodyModule.checkAt (exclusiveProfile runtime primitives) ({} : BodyModule checked functions) P
      callee false (.isShared .hole) (.let isSharedLet next) = false := by
  validate_rfl

/-- Without the exclusivity chain the let stays rejected. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee checked runtime} (next : Code .impure) :
    BodyModule.checkAt
      ({} : BodyProfile checked runtime Program.GeneratedMainInlineHeader.identifiers.projection
        header primitives)
      ({} : BodyModule checked functions) P callee true (.isShared .hole)
      (.let isSharedLet next) = false := by
  validate_rfl

/-- A result type other than `UInt8` stays rejected. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives} :
    (exclusiveProfile runtime primitives).checkIsShared
      { isSharedLet with type := ImpureType.uint32 } = false := by
  validate_rfl

end CertiLeanTest.Body.IsShared
