/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Ground.Layout

/-!
# An enumeration for the tests of the ground layout

`Color`, with its `GroundScalar` and `GroundLayout` instances: a field of the structure `Mixed` of
`LeanCodegenTest.Program.GroundLayout` and the elements of the list `palette` of
`LeanCodegenTest.Program.GroundLayoutObjects`. It is a module of its own so that the two build in
parallel.
-/

namespace LeanCodegenTest.Program.GroundLayout

open LeanCodegen.EmitC.ToClight (GroundLayout GroundScalar)

/-- An enumeration. -/
inductive Color where
  | red
  | green
  | blue

/-- The index of the constructor of `c`. -/
def Color.index : Color → Nat
  | .red => 0
  | .green => 1
  | .blue => 2

/-- An enumeration is a scalar of one byte in a field of a structure. -/
instance : GroundScalar Color := ⟨1, Color.index⟩

/-- An enumeration in an object position is boxed. -/
instance : GroundLayout Color := ⟨fun c => .boxed c.index⟩

end LeanCodegenTest.Program.GroundLayout
