/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground

/-!
# Tests for the ground route

`certify_ground` on the four shapes of `CertiLeanTest.Program.Ground` (a structure constant, a
list of enumeration values, a string and a nested constructor) adds `x.certified.ground` for each,
from one kernel evaluation of their common recording, after the bridge check of `certify` on the
recording; the tests check the statements. `Point` has a `GroundLayout` instance and `String`
and `Option (Nat × String)` have those of the library, so for `origin`, `greeting` and `nested`
the kernel checks that the value read from the C is the layout of the value of the definition
(`x.certified.groundLayout`) and `x.certified.ground` states it for `GroundLayout.layout x`; `Color`
has none, so `colors` has no `groundLayout` and its `ground` states the value read. For all four,
`x.certified.groundSource` states that every run of the body of `x` in the closed source semantics
of the declarations of the recording returns the value read from the C, `colors` included, and
`x.certified.groundRefines` that the pointer global of `x` refines that body.
`CertiLeanTest.Program.GroundClosure` has the negative for a closure-valued instance and
`CertiLeanTest.Program.GroundBridge` the ones for a tampered recording.
-/

namespace CertiLeanTest.Program.GroundRoute

open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)
open CertiLean.EmitC.ToClight (GroundLayout GroundRefines GroundSource GroundValue layout)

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

/-- The statement of `origin.certified.ground`. -/
example : ∃ memory,
    initialMemory origin.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundRoute_origin") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram origin.certified.groundCertificate.program)
          word (layout origin) :=
  origin.certified.ground

/-- The value read for `origin` is the layout of `origin`, checked by the kernel. -/
example : layout origin = .constructor 0 [.boxed 3, .boxed 4] [] := origin.certified.groundLayout

example : layout greeting = .string "hello" := greeting.certified.groundLayout

example : layout nested = .constructor 1 [.constructor 0 [.boxed 5, .string "five"] []] [] :=
  nested.certified.groundLayout

/-- The four reads walk one table of their statics, decoded by the kernel once (`groundShapes`). -/
example : True := (fun _ => trivial) origin.certified.groundShapes

/-- `Color` has no `GroundLayout` instance: no `colors.certified.groundLayout`. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains (``colors ++ `certified ++ `groundLayout) then
      throwError "colors.certified.groundLayout exists"
  trivial

/-- The statement of `colors.certified.ground`. -/
example : ∃ memory,
    initialMemory origin.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundRoute_colors") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram origin.certified.groundCertificate.program) word
          (.constructor 1 [.boxed 0, .constructor 1 [.boxed 1,
            .constructor 1 [.boxed 2, .boxed 0] []] []] []) :=
  colors.certified.ground

/-- The statement of `greeting.certified.ground`. -/
example : ∃ memory,
    initialMemory origin.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundRoute_greeting") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram origin.certified.groundCertificate.program)
          word (layout greeting) :=
  greeting.certified.ground

/-- The statement of `nested.certified.ground`. -/
example : ∃ memory,
    initialMemory origin.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram origin.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundRoute_nested") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram origin.certified.groundCertificate.program)
          word (layout nested) :=
  nested.certified.ground

/-- The statement of `colors.certified.groundSource`: the value read from the C is the value of
every run of the body of `colors` in the closed source semantics, with no `GroundLayout`. -/
example (globals : CertiLean.GlobalInfo) :
    GroundSource globals origin.certified.record.localDeclarations.toList ``colors
      (.constructor 1 [.boxed 0, .constructor 1 [.boxed 1,
        .constructor 1 [.boxed 2, .boxed 0] []] []] []) :=
  colors.certified.groundSource globals

example (globals : CertiLean.GlobalInfo) :
    GroundSource globals origin.certified.record.localDeclarations.toList ``origin
      (.constructor 0 [.boxed 3, .boxed 4] []) :=
  origin.certified.groundSource globals

example (globals : CertiLean.GlobalInfo) :
    GroundSource globals origin.certified.record.localDeclarations.toList ``greeting
      (.string "hello") :=
  greeting.certified.groundSource globals

example (globals : CertiLean.GlobalInfo) :
    GroundSource globals origin.certified.record.localDeclarations.toList ``nested
      (.constructor 1 [.constructor 0 [.boxed 5, .string "five"] []] []) :=
  nested.certified.groundSource globals

/-- The statement of `colors.certified.groundRefines`: the pointer global of `colors` refines its
body, with no `GroundLayout`. -/
example (globals : CertiLean.GlobalInfo) :
    GroundRefines origin.certified.groundCertificate.program
      "lp_certiLean_CertiLeanTest_Program_GroundRoute_colors" globals
      origin.certified.record.localDeclarations.toList ``colors :=
  colors.certified.groundRefines globals

end CertiLeanTest.Program.GroundRoute
