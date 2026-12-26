/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# A nested structure update that stores a string literal

`Flagged.setS` below sets the string of the inner structure of its parameter to a literal:
`{ p with named := { p.named with s := "x" } }`. Lean 4.35 compiles it to a reset block of `p`
whose body reads the fields of `p.named` and declares the reset block of `p.named`. Its outer
structure has a `Bool` field, so it takes the scalar join check, which stops at the scalar field
read of the holder. The routes before the last passes reject it; the message that
`certilean_before_passes` pins below is the reason of the first route that certify tries. The
counted route, one of the last passes, certifies it. The updates of this shape over object fields
only, which bind a `Nat` literal before the inner reuse join point, are certified in
`CertiLeanTest.Heap.ResetNestedHeld`.
-/

namespace CertiLeanTest.Heap.ResetNestedLiteral

/-- A list and a string. -/
structure Named where
  /-- The list. -/
  a : List Nat
  /-- The string. -/
  s : String

/-- A named value and a flag. -/
structure Flagged where
  /-- The named value. -/
  named : Named
  /-- The flag. -/
  flag : Bool

/-- `p` with the string `"x"` in its named value. -/
def Flagged.setS (p : Flagged) : Flagged := { p with named := { p.named with s := "x" } }

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: let flag.4 := sproj[1, 0] p.2 is not an erased value, a small natural literal or a scalar literal
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes Flagged.setS

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Flagged.setS
example := (Flagged.setS.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ (asked := []))

end CertiLeanTest.Heap.ResetNestedLiteral
