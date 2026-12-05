/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Ground

/-!
# Tests for the ground route

`certify_ground` on the four shapes of `LeanCodegenTest.Program.Ground` (a structure constant, a
list of enumeration values, a string and a nested constructor) adds `x.codegen.ground` for each,
from one kernel evaluation of their common recording, after the bridge check of `certify` on the
recording; the tests check the statements. `Point` has a `GroundLayout` instance and `String`
and `Option (Nat × String)` have those of the library, so for `origin`, `greeting` and `nested`
the kernel checks that the value read from the C is the layout of the value of the definition
(`x.codegen.groundLayout`) and `x.codegen.ground` states it for `GroundLayout.layout x`; `Color`
has none, so `colors` has no `groundLayout` and its `ground` states the value read.
`LeanCodegenTest.Program.GroundClosure` has the negative for a closure-valued instance and
`LeanCodegenTest.Program.GroundBridge` the ones for a tampered recording.
-/

namespace LeanCodegenTest.Program.GroundRoute

open LeanCodegen.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)
open LeanCodegen.EmitC.ToClight (GroundLayout GroundValue layout)

/-- A point with two natural-number coordinates. -/
structure Point where
  x : Nat
  y : Nat

/-- An enumeration. -/
inductive Color where
  | red
  | green
  | blue

/-- The layout of a point: a constructor with its two coordinates as object fields. -/
instance : GroundLayout Point := ⟨fun p => .constructor 0 [layout p.x, layout p.y] []⟩

/-- A structure constant. -/
def origin : Point := ⟨3, 4⟩

/-- A list of enumeration values. -/
def colors : List Color := [.red, .green, .blue]

/-- A string constant. -/
def greeting : String := "hello"

/-- A nested constructor: an option of a pair of a number and a string. -/
def nested : Option (Nat × String) := some (5, "five")

certify_ground origin colors greeting nested

/-- The statement of `origin.codegen.ground`. -/
example : ∃ memory,
    initialMemory origin.codegen.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.codegen.groundCertificate.program).findSymbol
            (LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier
              "lp_leanCodegen_LeanCodegenTest_Program_GroundRoute_origin") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory word (layout origin) :=
  origin.codegen.ground

/-- The value read for `origin` is the layout of `origin`, checked by the kernel. -/
example : layout origin = .constructor 0 [.boxed 3, .boxed 4] [] := origin.codegen.groundLayout

example : layout greeting = .string "hello" := greeting.codegen.groundLayout

example : layout nested = .constructor 1 [.constructor 0 [.boxed 5, .string "five"] []] [] :=
  nested.codegen.groundLayout

/-- `Color` has no `GroundLayout` instance: no `colors.codegen.groundLayout`. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains (``colors ++ `codegen ++ `groundLayout) then
      throwError "colors.codegen.groundLayout exists"
  trivial

/-- The statement of `colors.codegen.ground`. -/
example : ∃ memory,
    initialMemory origin.codegen.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.codegen.groundCertificate.program).findSymbol
            (LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier
              "lp_leanCodegen_LeanCodegenTest_Program_GroundRoute_colors") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory word
          (.constructor 1 [.boxed 0, .constructor 1 [.boxed 1,
            .constructor 1 [.boxed 2, .boxed 0] []] []] []) :=
  colors.codegen.ground

/-- The statement of `greeting.codegen.ground`. -/
example : ∃ memory,
    initialMemory origin.codegen.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.codegen.groundCertificate.program).findSymbol
            (LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier
              "lp_leanCodegen_LeanCodegenTest_Program_GroundRoute_greeting") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory word (layout greeting) :=
  greeting.codegen.ground

/-- The statement of `nested.codegen.ground`. -/
example : ∃ memory,
    initialMemory origin.codegen.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.codegen.groundCertificate.program).findSymbol
            (LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier
              "lp_leanCodegen_LeanCodegenTest_Program_GroundRoute_nested") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory word (layout nested) :=
  nested.codegen.ground

end LeanCodegenTest.Program.GroundRoute
