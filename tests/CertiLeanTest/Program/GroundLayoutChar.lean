/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground
/-!
# The value of a ground constant: `Char` and `Fin`

`certify_ground` on a structure with a `Char` field and a byte, a pair of a `Fin 5` and a `Nat`,
and a list of such structures with a code point above 127, with `x.certified.groundLayout` (the
value read from the C of the recording is `GroundLayout.layout x`, by `rfl`) for each.
`CertiLeanTest.Program.GroundLayout` has the other shapes and the negative.
-/

namespace CertiLeanTest.Program.GroundLayout

open CertiLean.EmitC.ToClight (GroundLayout layout scalarArea scalarField)

/-- A structure with a `Char` field (4 bytes, the code point) and a byte. -/
structure Glyph where
  c : Char
  w : UInt8

/-- No object field; the code point, then the byte, in one scalar word. -/
instance : GroundLayout Glyph :=
  ⟨fun g => .constructor 0 [] (scalarArea [scalarField g.c, scalarField g.w])⟩

/-- A `Char` and a byte. -/
def glyph : Glyph := ⟨'a', 2⟩

/-- A `Fin 5` (the natural number of its value) and a `Nat`. `⟨3, h⟩` is simple ground, and so is a
numeral `(3 : Fin 5)`, whose `3 % 5` Lean 4.37's constant folder folds. -/
def slot : Fin 5 × Nat := (⟨3, by decide⟩, 1)

/-- A list of glyphs, one with a code point above 127. -/
def glyphs : List Glyph := [⟨'x', 1⟩, ⟨'é', 0⟩]

certify_ground glyph slot glyphs

example : layout glyph = .constructor 0 [] [97 + 2 * 2 ^ 32] := glyph.certified.groundLayout

example : layout slot = .constructor 0 [.boxed 3, .boxed 1] [] := slot.certified.groundLayout

example : layout glyphs =
    .constructor 1 [.constructor 0 [] [120 + 2 ^ 32],
      .constructor 1 [.constructor 0 [] [233], .boxed 0] []] [] :=
  glyphs.certified.groundLayout

end CertiLeanTest.Program.GroundLayout
