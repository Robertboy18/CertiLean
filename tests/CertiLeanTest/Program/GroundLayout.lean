/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground
import CertiLeanTest.Program.GroundLayoutColor

/-!
# The value of a ground constant

For a ground constant `x` whose type has a `GroundLayout` instance, `certify_ground x` checks in
the kernel that the value read from the C of the recording is `GroundLayout.layout x`, the layout
of the value of the Lean definition (`x.certified.groundLayout`, by `rfl`), and `x.certified.ground`
states that the global of `x` represents `GroundLayout.layout x`. This file and two others check
the shapes the instances cover: here structures of scalars (`UInt8`, `UInt16`, `UInt32`, `UInt64`,
`Bool` and an enumeration as fields, with the scalar area of `ToClight.scalarArea`), boxed
`UInt64` fields and a list of `Bool`; `CertiLeanTest.Program.GroundLayoutObjects` a list of
`UInt16`, an option of a `UInt8`, a pair with `Unit` and an enumeration in object positions;
`CertiLeanTest.Program.GroundLayoutChar` a `Char` field and a `Fin 5` in an object position.
They are modules of their own so that they build in parallel; the enumeration `Color` is in
`CertiLeanTest.Program.GroundLayoutColor`. The value is read from the C that the bridge check
compares with Lean's `EmitC` output, so these checks pin the instances against the data that the
real compiler emits for these constants; `swapped` has a wrong instance and `certify_ground`
rejects it. `CertiLeanTest.Program.GroundBridge` has the other negative, a recorded value that
differs from the layout of the value.
-/

namespace CertiLeanTest.Program.GroundLayout

open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)
open CertiLean.EmitC.ToClight
  (GroundLayout GroundScalar GroundValue layout scalarArea scalarField)

/-- A structure of three bytes. -/
structure RGB where
  r : UInt8
  g : UInt8
  b : UInt8

/-- No object field; the three bytes in one scalar word. -/
instance : GroundLayout RGB :=
  ⟨fun c => .constructor 0 [] (scalarArea [scalarField c.r, scalarField c.g, scalarField c.b])⟩

/-- A structure with object fields and scalar fields of every size. -/
structure Mixed where
  n : Nat
  a : UInt8
  w : UInt32
  q : UInt64
  flag : Bool
  c : Color
  s : String
  h : UInt16

/-- The object fields `n` and `s`, then the scalar area of the other fields. -/
instance : GroundLayout Mixed :=
  ⟨fun m => .constructor 0 [layout m.n, layout m.s]
    (scalarArea [scalarField m.a, scalarField m.w, scalarField m.q, scalarField m.flag,
      scalarField m.c, scalarField m.h])⟩

/-- A structure of three bytes. -/
def rgb : RGB := ⟨1, 2, 3⟩

/-- A structure with every kind of field. -/
def mixed : Mixed := ⟨7, 1, 0x01020304, 0x0102030405060708, true, .blue, "s", 0x0a0b⟩

/-- A pair of `UInt64`, which are boxed in object positions. -/
def wide : UInt64 × UInt64 := (5, 6)

/-- A list of booleans. -/
def bools : List Bool := [true, false]

certify_ground rgb mixed wide bools

/-- The three bytes of `rgb` in one little-endian word. -/
example : layout rgb = .constructor 0 [] [0x030201] := rgb.certified.groundLayout

/-- The scalar area of `mixed`: `q`; then `w`, `h`, `a`, `flag` and `c`; padded. -/
example : layout mixed =
    .constructor 0 [.boxed 7, .string "s"]
      [0x0102030405060708, 0x01010a0b01020304, 2] :=
  mixed.certified.groundLayout

example : layout wide = .constructor 0 [.constructor 0 [] [5], .constructor 0 [] [6]] [] :=
  wide.certified.groundLayout

example : layout bools = .constructor 1 [.boxed 1, .constructor 1 [.boxed 0, .boxed 0] []] [] :=
  bools.certified.groundLayout

/-- The statement of `mixed.certified.ground`: the global of `mixed` represents the layout of the
value of `mixed`. -/
example : ∃ memory,
    initialMemory rgb.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram rgb.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundLayout_mixed") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram rgb.certified.groundCertificate.program)
          word (layout mixed) :=
  mixed.certified.ground

/-- Two bytes, with a wrong instance: the bytes in the wrong order. -/
structure Swapped where
  lo : UInt8
  hi : UInt8

/-- Wrong on purpose: Lean 4.35 stores `lo` in the first byte. -/
instance : GroundLayout Swapped :=
  ⟨fun s => .constructor 0 [] (scalarArea [scalarField s.hi, scalarField s.lo])⟩

/-- Two bytes. -/
def swapped : Swapped := ⟨1, 2⟩

-- The value read from the C that Lean's `EmitC` prints for `swapped` (`lo` in the first byte,
-- `0x0201`) is not the layout of the wrong instance (`0x0102`): `certify_ground` fails.
/--
error: certify_ground: the value CertiLean.EmitC.ToClight.GroundValue.constructor
  0
  []
  [513] that the reader reads from the C of the recording for CertiLeanTest.Program.GroundLayout.swapped is not GroundLayout.layout CertiLeanTest.Program.GroundLayout.swapped, the layout of the value of the definition: the kernel does not check their equation by rfl
-/
#guard_msgs (whitespace := lax) in
certify_ground swapped

-- The failed call adds no theorem.
run_meta do
  for last in [`groundEvaluation, `groundLayout, `groundRead, `ground] do
    let name := ``swapped ++ `certified ++ last
    if (← Lean.getEnv).contains name then
      throwError "certify_ground swapped added {name}"

end CertiLeanTest.Program.GroundLayout
