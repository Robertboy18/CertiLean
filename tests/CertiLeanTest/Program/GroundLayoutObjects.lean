/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground
import CertiLeanTest.Program.GroundLayoutColor

/-!
# The value of a ground constant: constructors with object fields

`certify_ground` on a list of `UInt16`, an option of a `UInt8`, a pair with `Unit` and a list of
enumeration values, with `x.certified.groundLayout` (the value read from the C of the recording is
`GroundLayout.layout x`, by `rfl`) for each. `CertiLeanTest.Program.GroundLayout` has the other
shapes and the negative.
-/

namespace CertiLeanTest.Program.GroundLayout

open CertiLean.EmitC.ToClight (layout)

/-- A list of `UInt16`. -/
def shorts : List UInt16 := [1, 2]

/-- An option of a byte. -/
def byte : Option UInt8 := some 4

/-- A pair with a `Unit`. -/
def unitPair : Unit × Nat := ((), 1)

/-- A list of enumeration values. -/
def palette : List Color := [.red, .green, .blue]

certify_ground shorts byte unitPair palette

example : layout shorts = .constructor 1 [.boxed 1, .constructor 1 [.boxed 2, .boxed 0] []] [] :=
  shorts.certified.groundLayout

example : layout byte = .constructor 1 [.boxed 4] [] := byte.certified.groundLayout

example : layout unitPair = .constructor 0 [.boxed 0, .boxed 1] [] := unitPair.certified.groundLayout

example : layout palette =
    .constructor 1 [.boxed 0, .constructor 1 [.boxed 1, .constructor 1 [.boxed 2, .boxed 0] []] []]
      [] :=
  palette.certified.groundLayout

end CertiLeanTest.Program.GroundLayout
